import Verso
import VersoManual
import VersoBlueprint
import SpqrBlueprint.Diagram
import SpqrBlueprint.LeanSource
import Spqr.Specs.Braid.StateMachine.Refinement
import Spqr.Specs.Braid.StateMachine.SeededRun
import Spqr.Specs.Braid.StateMachine.ShapeInvariant
import Spqr.Specs.Braid.StateMachine.StepTotality
import Spqr.Specs.Braid.StateMachine.PbRoundtrip
import Spqr.Specs.Braid.IncrementalKem.KemRoundTrip

open Verso.Genre
open Verso.Genre.Manual
open Informal
open SpqrBlueprint

#doc (Manual) "Every step of the code is a step of the spec" =>

{bpref "recv_of_eq_refines"}[] compares `States::recv` with §2.5 only on the name of the next
state, the presence of a key, and failure. This chapter compares `States::send` and `States::recv` with §2.5 and §2.6 on the
whole party state. For a {bpref "primitives"}[primitive set] $`P`, $`\mathit{BraidModel}_P`
is a Lean model of the state machine of §2.5 and §2.6 ({bpref "abstract_braid"}[]). The chapter
has two main results. {bpref "main_theorem"}[] states that if $`P`
{bpref "code_agrees"}[agrees with the code], then every finite sequence of successful calls of
the code from `init_a` or `init_b`, with any random number generators, is a run of
$`\mathit{BraidModel}_P` that emits the same keys. The theorem does not fix the inputs of that
run: each `Send` uses some randomness and each `Receive` some message.
{bpref "seeded_theorem"}[] fixes them, for seeded runs and under a stronger assumption on
$`P`. In a seeded run, each send of the code gets a buffer $`b` of the length that it asks
for, empty if it asks for none, through a constant generator. The run of
$`\mathit{BraidModel}_P` then uses the bytes of $`b` as the randomness of `Send`, receives the code's messages under $`\mathit{absMsg}`, and emits the same
keys. {figRef "refinement"}[] shows a seeded run.

:::svgDiagram "refinement.svg" (wide := true) (label := "refinement") (caption := "A seeded run of the code from init_a or init_b (top) and the run of BraidModel_P that the proof of the seeded theorem builds (bottom). A dashed line is the refinement relation Refines. absMsg and absKey map the code's messages and keys to those of BraidModel_P.")
:::

:::defTitle "primitives" "Primitive set"
:::

:::definition "primitives" (lean := "BraidModel.Prims")
Adapted from ML-KEM Braid §1.2 and §2.2.

A *primitive set* $`P` consists of

* the interface of an erasure code: `Encode`, `next_chunk`, `Decoder.new`, `add_chunk`, and
  the decoded message of a decoder, if it has one. Nothing requires that a decoder
  reconstructs the encoded message;
* an incremental KEM, with `KeyGen`, `Encaps1`, `Encaps2`, `Decaps`, a check of `ek_vector`
  against the header, and the sizes of the header, `ek_vector`, `ct1` and `ct2`;
* the functions `MAC`, `ToBytes`, `KDF_AUTH` and `KDF_OK`, the byte string `PROTOCOL_INFO`,
  and the size `MAC_SIZE`.

The authenticator of §2.4 is built from these.
:::

:::defTitle "code_agrees" "Agreement with the code"
:::

:::definition "code_agrees" (lean := "spqr.v1.chunked.states.CodePrims, spqr.v1.chunked.states.CodeAgrees") (uses := "primitives, states")
A primitive set $`P` *agrees with the code* if

* each primitive returns what the code's function returns, wherever that function succeeds;
* the encoders, decoders and chunks are those of the code;
* for every epoch $`e < 2^{64}`, $`\mathit{ToBytes}(e)` is the 8-byte big-endian encoding of $`e`, and
  `KDF_AUTH` and `KDF_OK` at $`e` are the code's HKDF calls with a salt of 32 zero bytes,
  where the input key material of `KDF_AUTH` is `root_key ‖ update_key`. The agreement says
  nothing about epochs $`e \ge 2^{64}`;
* `Encaps2`, which also takes the header, returns what the code's `encaps2` returns, for every
  header;
* `PROTOCOL_INFO` is `Signal_PQCKA_V1_MLKEM768`, and the check of `ek_vector` is
  `ek_matches_header`;
* if the code's `generate` returns the keys $`(\mathit{dk}, \mathit{hdr}, \mathit{ek})`, then
  $`\mathit{KeyGen}(r) = (\mathit{bytes}(\mathit{dk}), \mathit{bytes}(\mathit{hdr}), \mathit{bytes}(\mathit{ek}))`
  for some randomness $`r`;
* if the code's `encaps1` on a header $`h` returns $`(\mathit{ct}_1, \mathit{es}, \mathit{ss})`,
  then
  $`\mathit{Encaps1}(\mathit{bytes}(h), r) = (\mathit{bytes}(\mathit{es}), \mathit{bytes}(\mathit{ct}_1), \mathit{bytes}(\mathit{ss}))`
  for some randomness $`r`.
:::

:::defTitle "abstract_braid" "The abstract machine BraidModel"
:::

:::definition "abstract_braid" (lean := "BraidModel.State, BraidModel.initAlice, BraidModel.initBob, BraidModel.send, BraidModel.receiveEq, BraidModel.receive, BraidModel.Step, BraidModel.Run") (uses := "primitives")
Adapted from ML-KEM Braid §2.3, §2.5 and §2.6.

Let $`P` be a primitive set. The *abstract machine* $`\mathit{BraidModel}_P` is the state
machine of §2.5 and §2.6 over $`P`, changed to follow the code at three
{ref "departures"}[departures]: `future-epoch-error`, `ct1ack-accepted` and `late-ek-chunk`. In
Lean, its parts are the definitions of the namespace `BraidModel`, each with $`P` as an argument.

*States.* A state $`\sigma` has one of the eleven control states of {uses "states"}[], an epoch
in $`\mathbb{N}`, and the other values that §2.5 stores in it. Where §2.5 stores `ek_seed` and `hek`, or only `ek_seed` as in
`EkReceivedCt1Sampled`, $`\sigma` stores the header `ek_seed ‖ hek`. `Encaps2` takes the header,
as in §1.2. For a component $`x` that $`\sigma` stores, such as its epoch or its authenticator, $`\sigma.x`
denotes that component.

*Messages.* A message has the payload types of {uses "messages"}[], with the chunks of $`P`,
but its epoch is in $`\mathbb{N}` and `Ct1Ack` carries no flag.

*Initial states.* $`\mathit{InitAlice}_P(k)` is `KeysUnsampled` and $`\mathit{InitBob}_P(k)` is
`NoHeaderReceived`, both at epoch 1, with the authenticator initialized from the shared key $`k`.
$`\mathit{InitBob}_P(k)` also holds the decoder `Decoder.new` of the size of the header plus
`MAC_SIZE`.

*Steps.* A step is one call of $`\mathit{Send}_P` or $`\mathit{Receive}_P` by one party. The
call takes the current state $`\sigma` and one input, and gives the next state $`\sigma'` and an
optional key $`k`. $`\mathit{Step}_P(\sigma, \sigma', k)` denotes that such a call exists. This
is true in two cases:

* Send. For some randomness $`r` and some message $`m`, the call $`\mathit{Send}_P(\sigma, r)` returns the triple
  $`(\sigma', m, k)`. The party sends the message $`m` to the other party. The step does not
  record $`m`.
* Receive. For some message $`m`, the call $`\mathit{Receive}_P(\sigma, m)` returns
  $`\mathit{some}(\sigma', k)`. If the call returns $`\mathit{none}`, then $`m` gives no step.

The next step of the party starts from $`\sigma'`.

The pseudocode of §2.5 samples randomness inside `KEM.KeyGen()` and `KEM.Encaps1`.
$`\mathit{Send}_P` instead takes the randomness $`r` as an input, as `KeyGen` and `Encaps1` do in
the KEM interface of §1.2. It uses $`r` for `KeyGen` in transition (1) and for `Encaps1` in
transition (7) of {figRef "state-machine"}[]. Where §2.5, with the functions and sizes of $`P` in
place of its own, stops with an error, $`\mathit{Receive}_P` returns $`\mathit{none}`. For
example, $`\mathit{Receive}_P` checks `ek_vector` against the header with the check of $`P`, and
splits the header from its MAC at the header size of $`P`.

*Runs.* $`\sigma \Rightarrow^{*}_{ks} \sigma'` denotes that there are states
$`\sigma_0, \ldots, \sigma_n` with $`\sigma_0 = \sigma` and $`\sigma_n = \sigma'`, and optional
keys $`k_1, \ldots, k_n`, such that $`\mathit{Step}_P(\sigma_{i-1}, \sigma_i, k_i)` for each
$`i`. The list $`ks` contains, in order, each key $`k` with $`k_i = \mathit{some}(k)` for some
$`i`. For $`n = 0` the run has no steps, $`\sigma' = \sigma` and $`ks` is empty. A run records
the keys, not the messages. For runs of the code, $`s \to^{*}_{ks} s'` denotes $`\mathit{Run}(s, s', ks)` ({uses "run"}[]).
:::

:::defTitle "abs_maps" "Abstraction of messages, keys and authenticators"
:::

:::definition "abs_maps" (lean := "spqr.v1.chunked.states.absMsg, spqr.v1.chunked.states.absKey, spqr.v1.chunked.states.absAuth") (uses := "states, messages, abstract_braid")
For a code epoch $`e`, a 64-bit unsigned integer, $`\mathit{val}(e) \in \mathbb{N}` is its
value. The map $`\mathit{bytes}` is that of {uses "states"}[]. Here and below, $`P` is a primitive set whose encoders, decoders and
chunks are those of the code (`CodePrims`). A
code message is a pair $`(e, p)` of an epoch and a payload, and a code key (`EpochSecret`) is a
pair $`(e, x)` of an epoch and a secret byte vector. We define
$$`\mathit{absMsg}(e, p) = \begin{cases} (\mathit{val}(e), \mathtt{Ct1Ack}) & \text{if } p = \mathtt{Ct1Ack}(\mathit{true}), \\ (\mathit{val}(e), \mathtt{None}) & \text{if } p = \mathtt{Ct1Ack}(\mathit{false}), \\ (\mathit{val}(e), p') & \text{otherwise,} \end{cases}`
where $`p'` is the payload of $`\mathit{BraidModel}_P` with the same name and chunk as $`p`.
On the right, $`\mathtt{Ct1Ack}` is the payload of $`\mathit{BraidModel}_P`, which carries no
flag. For a code key, we define
$$`\mathit{absKey}(e, x) = (\mathit{val}(e), \mathit{bytes}(x)).`
The map $`\mathit{absKey}` keeps the epoch number and the bytes of the secret, but changes their
types: the epoch goes from a 64-bit integer to $`\mathbb{N}`, and the secret from a vector to a
list. A send or receive returns an optional key. For an optional code key $`k`, we define
$$`\mathit{absKey}(k) = \begin{cases} \mathit{none} & \text{if } k = \mathit{none}, \\ \mathit{some}(\mathit{val}(e), \mathit{bytes}(x)) & \text{if } k = \mathit{some}(e, x). \end{cases}`
In Lean, the second map is `Option.map absKey`.
For a list $`ks = [k_1, \dots, k_n]` of code keys, $`\overline{ks}` denotes
$`[\mathit{absKey}(k_1), \dots, \mathit{absKey}(k_n)]`.
For an authenticator $`a` of the code, we define
$$`\mathit{absAuth}(a) = (\mathit{bytes}(a.\mathtt{root\_key}), \mathit{bytes}(a.\mathtt{mac\_key})).`
:::

:::defTitle "refines" "Refinement relation"
:::

:::definition "refines" (lean := "spqr.v1.chunked.states.Refines") (uses := "states, abs_maps, abstract_braid")
A code state $`s` ({uses "states"}[]) *refines* a state $`\sigma` of
$`\mathit{BraidModel}_P`, written $`\mathit{Refines}(s, \sigma)`, if
$`\mathit{name}(s) = \mathit{name}(\sigma)`, where $`\mathit{name}(\sigma)` is the control state
of $`\sigma`, and the following hold, with $`\mathit{val}`,
$`\mathit{bytes}` and $`\mathit{absAuth}` as in {uses "abs_maps"}[]:

* $`\sigma.\mathit{epoch} = \mathit{val}(s.\mathtt{uc}.\mathtt{epoch})` and
  $`\sigma.\mathit{auth} = \mathit{absAuth}(s.\mathtt{uc}.\mathtt{auth})`.
* $`\sigma.x = \mathit{bytes}(s.\mathtt{uc}.x)` for each byte value $`x` among `dk`, `ek`,
  `hdr`, `es` and `ct1` that $`\sigma` stores. The exception is `hdr` in `KeysSampled` and
  `EkReceivedCt1Sampled`, which is arbitrary, because the code does not store it there.
* For each value $`v` among `hdr`, `ek`, `ct1` and `ct2`, the encoder of $`v` in $`\sigma`, if
  there is one, is $`s.\mathtt{sending\_}v`, and the decoder of $`v` in $`\sigma`, if there is
  one, is $`s.\mathtt{receiving\_}v`.
* The sizes of $`s` are:
  $`\mathit{pts}(s.\mathtt{receiving\_ct1}) = 480` in `HeaderSent`;
  $`|s.\mathtt{uc}.\mathtt{ct1}| = 960` in `Ct1Received` and `EkSentCt1Received`;
  $`\mathit{pts}(s.\mathtt{receiving\_ct2}) = 80` in `EkSentCt1Received`; and
  $`\mathit{pts}(s.\mathtt{receiving\_hdr}) = 48` and
  $`|s.\mathtt{uc}.\mathtt{auth}.\mathtt{mac\_key}| = 32` in `NoHeaderReceived`.
:::

The size conditions of {bpref "refines"}[] are the sizes that the code builds
([`send_ek.rs`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/send_ek.rs#L87),
[`send_ek.rs`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/send_ek.rs#L171-L173),
[`send_ct.rs`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/send_ct.rs#L72-L74),
[`Authenticator::update`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/authenticator.rs#L44-L54)). Because
[`util::compare`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/util.rs#L25-L33) compares only
as many bytes as the received MAC has, the decoder sizes are needed so that a MAC that the code
accepts also passes the check of $`\mathit{BraidModel}_P`. The HMAC contract of libcrux gives a
32-byte tag only for a key and data of at most $`\mathit{U32.max} = 2^{32} - 1` bytes. The size of `ct1` bounds the
data of the MAC of `ct2`, and the size of the MAC key in `NoHeaderReceived` bounds the key of
the MAC of the header.

:::defTitle "main_theorem" "Refinement of runs"
:::

:::theorem "main_theorem" (lean := "spqr.v1.chunked.states.init_refines, spqr.v1.chunked.states.run_refines") (uses := "code_agrees, abs_maps, refines, abstract_braid, run")
Let $`P` be a primitive set that agrees with the code.

* If $`\mathit{Refines}(s, \sigma)` and $`s \to^{*}_{ks} s'`, then
  $`\sigma \Rightarrow^{*}_{\overline{ks}} \sigma'` for some $`\sigma'` with
  $`\mathit{Refines}(s', \sigma')`.
* For a byte string $`k`, the state of `init_a` on $`k` refines
  $`\mathit{InitAlice}_P(\mathit{bytes}(k))`, and the state of `init_b` on $`k` refines
  $`\mathit{InitBob}_P(\mathit{bytes}(k))`.

Hence, let $`s_0` be the state of `init_a` or `init_b` on $`k`, and let $`\sigma_0` be
$`\mathit{InitAlice}_P(\mathit{bytes}(k))` or $`\mathit{InitBob}_P(\mathit{bytes}(k))`,
respectively. If $`s_0 \to^{*}_{ks} s`, then
$`\sigma_0 \Rightarrow^{*}_{\overline{ks}} \sigma` for some $`\sigma` with
$`\mathit{Refines}(s, \sigma)`.
:::

In the run $`\sigma_0 \Rightarrow^{*}_{\overline{ks}} \sigma` of {bpref "main_theorem"}[], each
`Send` step uses some randomness $`r`, and each `Receive` step some message. The theorem relates
neither to the code's. For a seeded run, {bpref "seeded_theorem"}[] takes $`r` to be the buffer
of the constant generator and the message to be the code's under $`\mathit{absMsg}`.

:::defTitle "seeded_agrees" "Agreement with the code on the buffer"
:::

:::definition "seeded_agrees" (lean := "spqr.v1.chunked.states.SeededAgrees") (uses := "code_agrees")
A primitive set $`P` *agrees with the code on the buffer* if it agrees with the code and

* if `generate` succeeds and its `fill_bytes` call returned 64 bytes, then `KeyGen` on these
  bytes gives the keys of `generate`;
* if `encaps1` succeeds on a header and its `fill_bytes` call returned 32 bytes, then `Encaps1`
  on the header and these bytes gives the outputs `es`, `ct1` and `ss` of `encaps1`.
:::

:::defTitle "seeded_exists" "A primitive set that agrees on the buffer"
:::

:::theorem "seeded_exists" (lean := "spqr.v1.chunked.states.codeAgrees_exists, spqr.v1.chunked.states.seededPrims, spqr.v1.chunked.states.seededAgrees") (uses := "code_agrees, seeded_agrees")
By `codeAgrees_exists`, some primitive set $`P_0` agrees with the code. For a byte string $`r`, let
$`\mathit{first}_n(r)` be the first $`n` bytes of $`r`, with zeros past the end of $`r`. Let
`seededPrims` be $`P_0` with

* $`\mathit{KeyGen}(r) = (\mathit{dk}, \mathit{hdr}, \mathit{ek})`, where $`\mathit{dk}` is the
  decapsulation key and $`\mathit{hdr}` and $`\mathit{ek}` are the two parts of the
  encapsulation key of the key pair that `from_seed` makes from the seed
  $`\mathit{first}_{64}(r)`;
* $`\mathit{Encaps1}(h, r) = (\mathit{es}, \mathit{ct}_1, \mathit{ss})` if $`|h| \ge 64`, where
  $`\mathit{es}`, $`\mathit{ct}_1` and $`\mathit{ss}` are the encapsulation secret, the first
  ciphertext and the shared secret that `encapsulate1` computes from $`h` and the message
  $`\mathit{first}_{32}(r)`, and $`(\varepsilon, \varepsilon, \varepsilon)` otherwise,

where `from_seed` and `encapsulate1` are the libcrux functions, through their FIPS 203 models,
and $`\varepsilon` is the empty string. Then `seededPrims` agrees with the code on the buffer.
:::

:::defTitle "seeded_run" "Seeded runs"
:::

:::definition "seeded_run" (lean := "spqr.v1.chunked.states.constRng, spqr.v1.chunked.states.StepInput, BraidModel.Input, spqr.v1.chunked.states.SeededRun, spqr.v1.chunked.states.absInput, BraidModel.RunOn") (uses := "calls, run, abs_maps, abstract_braid")
In {uses "calls"}[], $`\mathit{send}(s, \rho)` takes a random number generator $`\rho`. If
$`\mathit{sendLen}(s) > 0`, it asks $`\rho`, with `fill_bytes`, for $`\mathit{sendLen}(s)` bytes.
Otherwise it does not call `fill_bytes`. For a byte slice $`b`, the *constant
generator* $`\rho_b` is the generator whose `fill_bytes` returns $`b` on every call. Then
$`\mathit{send}(s, \rho_b)` is the call of `States::send` on $`s` that gets the bytes $`b` as its
randomness.

A *step input* of the code is $`\mathtt{send}(b)` for a byte slice $`b`, the input of a call
$`\mathit{send}(s, \rho_b)`, or $`\mathtt{recv}(m)` for a message $`m`, the input of a call
$`\mathit{recv}(s, m)`. A step input of $`\mathit{BraidModel}_P` is $`\mathtt{Send}(r)` for a
byte string $`r`, the input of $`\mathit{Send}_P(\sigma, r)`, or $`\mathtt{Receive}(m)` for a
message $`m`, the input of $`\mathit{Receive}_P(\sigma, m)`. Let $`ins = [i_1, \ldots, i_n]` be a
list of step inputs.

* A *seeded run* $`s \to^{*}_{ins, ks} s'` of the code is a sequence of states
  $`s_0 = s, s_1, \ldots, s_n = s'` and optional keys $`k_1, \ldots, k_n` such that, for each
  $`j`:
  * if $`i_j = \mathtt{send}(b)`, then $`|b| = \mathit{sendLen}(s_{j-1})` and
    $`\mathit{send}(s_{j-1}, \rho_b) = (\mathit{Ok}(m_j, s_j, k_j), \rho')` for some message $`m_j`
    and generator $`\rho'`;
  * if $`i_j = \mathtt{recv}(m)`, then $`\mathit{recv}(s_{j-1}, m) = \mathit{Ok}(s_j, k_j)`.
* A *run on inputs* $`\sigma \Rightarrow^{*}_{ins, ks} \sigma'` of $`\mathit{BraidModel}_P` is
  a sequence $`\sigma_0 = \sigma, \ldots, \sigma_n = \sigma'` with optional keys
  $`k_1, \ldots, k_n` such that, for each $`j`:
  * if $`i_j = \mathtt{Send}(r)`, then $`\mathit{Send}_P(\sigma_{j-1}, r) = (\sigma_j, m_j, k_j)`
    for some message $`m_j`;
  * if $`i_j = \mathtt{Receive}(m)`, then
    $`\mathit{Receive}_P(\sigma_{j-1}, m) = \mathit{some}(\sigma_j, k_j)`.
* In both, $`ks` contains, in order, each key $`k` with $`k_j = \mathit{some}(k)`.
* For step inputs $`ins` of the code, $`\overline{ins}` replaces each $`\mathtt{send}(b)` with
  $`\mathtt{Send}(\mathit{bytes}(b))` and each $`\mathtt{recv}(m)` with
  $`\mathtt{Receive}(\mathit{absMsg}(m))`.
:::

:::defTitle "seeded_theorem" "Refinement of seeded runs"
:::

:::theorem "seeded_theorem" (lean := "spqr.v1.chunked.states.run_refines_seeded") (uses := "seeded_agrees, seeded_run, refines, main_theorem")
Let $`P` {bpref "seeded_agrees"}[agree with the code on the buffer], and let
$`\mathit{Refines}(s, \sigma)`. If $`s \to^{*}_{ins, ks} s'` is a {bpref "seeded_run"}[seeded run], then $`\sigma \Rightarrow^{*}_{\overline{ins}, \overline{ks}} \sigma'`
for some $`\sigma'` with $`\mathit{Refines}(s', \sigma')`.
:::

:::defTitle "shape_inv" "Expected shape"
:::

:::definition "shape_inv" (lean := "spqr.v1.chunked.states.AuthInv, spqr.v1.chunked.states.EncoderInv, spqr.v1.chunked.states.DecoderInv, spqr.v1.chunked.states.ShapeInv") (uses := "states")
A code state $`s` has the *expected shape*, written $`\mathit{ShapeInv}(s)`, if

* the root key and the MAC key of the authenticator have 32 bytes;
* each stored byte vector has its ML-KEM 768 length: `dk` 2400 bytes, `ek` 1152, `hdr` 64,
  `ct1` 960 and `es` 2080;
* each slot of an encoder holds 3 (header and MAC), 36 (`ek`), 30 (`ct1`) or 5 (`ct2` and MAC)
  points, or as many coefficients in the polynomial phase;
* each decoder needs 48 (header and MAC), 576 (`ek`), 480 (`ct1`) or 80 (`ct2` and MAC) points,
  is not marked complete, and has strictly increasing abscissae in each slot.

The values of keys, secrets, epochs and chunks are not constrained.
:::

:::defTitle "reachable_shape" "Reachable states have the expected shape"
:::

:::theorem "reachable_shape" (lean := "spqr.v1.chunked.states.reachable_shapeInv") (uses := "shape_inv, run")
Let $`k` be a byte string with $`|k| + 32 \le \mathit{Usize.max}`, where
$`\mathit{Usize.max} = 2^{w} - 1` is the largest value of `usize` on a $`w`-bit platform. Then
`init_a` and `init_b` succeed on $`k`. Moreover, if $`s_0` is the state of `init_a` or `init_b`
on $`k` and $`s_0 \to^{*}_{ks} s`, then $`\mathit{ShapeInv}(s)`.
:::

:::defTitle "step_totality" "Totality of steps"
:::

:::theorem "step_totality" (lean := "spqr.v1.chunked.states.send_ok, spqr.v1.chunked.states.recv_ok, spqr.v1.chunked.states.recv_err") (uses := "shape_inv, calls, abs_maps, refines, abstract_braid, code_agrees, seeded_agrees, seeded_run")
Let $`s` be a code state and $`\sigma` a state of $`\mathit{BraidModel}_P` with
$`\mathit{ShapeInv}(s)` and $`\mathit{Refines}(s, \sigma)`. Then the following hold.

1. If $`P` agrees with the code on the buffer, $`|b| = \mathit{sendLen}(s)` and
   $`\mathit{Send}_P(\sigma, \mathit{bytes}(b)) = (\sigma', m, k)`, then
   $`\mathit{send}(s, \rho_b) = (\mathit{Ok}(m', s', k'), \rho')` for some $`m'`, $`s'`, $`k'`
   and $`\rho'` with $`\mathit{Refines}(s', \sigma')`, $`\mathit{absMsg}(m') = m` and
   $`\mathit{absKey}(k') = k`.
2. If $`P` agrees with the code, $`\sigma.\mathit{epoch} + 1 < 2^{64}` and
   $`\mathit{Receive}_P(\sigma, \mathit{absMsg}(m)) = \mathit{some}(\sigma', k)`, then
   $`\mathit{recv}(s, m) = \mathit{Ok}(s', k')` for some $`s'` and $`k'` with
   $`\mathit{Refines}(s', \sigma')` and $`\mathit{absKey}(k') = k`.
3. If $`P` agrees with the code and
   $`\mathit{Receive}_P(\sigma, \mathit{absMsg}(m)) = \mathit{none}`, then
   $`\mathit{recv}(s, m) = \mathit{Err}(e)` for some error $`e`.
:::

:::defTitle "pb_roundtrip" "Protobuf round trip of states"
:::

:::theorem "pb_roundtrip" (lean := "spqr.v1.chunked.states.run_from_init_into_pb_from_pb") (uses := "run, reachable_shape")
Let $`k`, $`s_0` and $`s` be as in {bpref "reachable_shape"}[]. Then `States::into_pb` succeeds on
$`s` with some protobuf message `V1State` $`pb`, and `States::from_pb` on $`pb` returns $`s`.
:::

:::defTitle "kem_roundtrip" "Round trip of the incremental ML-KEM"
:::

:::theorem "kem_roundtrip" (lean := "spqr.incremental_mlkem768.decaps_encaps_roundTrip")
Let $`A` and $`B` be two parties with random number generators $`\rho_A` and $`\rho_B`. For a
byte slice $`b`, let $`\mathit{arr}_n(b)` be $`b` as an array of $`n` bytes if $`|b| = n`, and
the zero array of $`n` bytes otherwise. Assume that

* $`A` runs `generate` on $`\rho_A`, which returns the keys $`\mathit{keys}`, and its
  `fill_bytes` call returns $`d`;
* $`B` runs `encaps1` on $`\mathit{keys}.\mathtt{hdr}` and $`\rho_B`, which returns
  $`(\mathit{ct}_1, \mathit{es}, \mathit{ss})`, and its `fill_bytes` call returns $`m`;
* $`B` runs `encaps2` on $`\mathit{keys}.\mathtt{ek}` and $`\mathit{es}`, which returns
  $`\mathit{ct}_2`;
* the K-PKE noise bound of FIPS 203 holds at the K-PKE seed, the first 32 bytes of
  $`\mathit{arr}_{64}(d)`, and the message $`\mathit{arr}_{32}(m)`: every coefficient of the
  decryption noise has centred absolute value less than $`\lfloor q/4 \rfloor = 832`, where
  $`q = 3329` is the ML-KEM modulus.

Then `decaps` on $`\mathit{keys}.\mathtt{dk}`, $`\mathit{ct}_1` and $`\mathit{ct}_2` returns
$`\mathit{ss}`.
:::

*Limitations.*

* {bpref "main_theorem"}[] and {bpref "seeded_theorem"}[] cover successful calls only.
  {bpref "step_totality"}[] covers failures of `States::recv`, only on states with the expected
  shape. No theorem covers what the caller does after an error, so `mac-failure-no-abort`
  remains a departure.
* The state-machine theorems of this chapter are about one party. They do not show that the two parties derive the same keys,
  and $`P` is not assumed to be a correct KEM. {bpref "kem_roundtrip"}[] is about the FIPS 203
  models of the libcrux functions, assumes the noise bound without bounding its probability, and
  is not connected to $`P` or to {bpref "main_theorem"}[].
* The encoders and decoders are those of the code. The theorems of this chapter do not show
  that they compute the erasure code of §2.2. SPQR proves separately that a new decoder returns the
  message $`m` after honest chunks with at least $`|m| / 32` distinct indices, if $`m` has one of the
  four message lengths of SPQR (`decoded_message_of_enough_indices`). No theorem on these pages uses
  this result.
* `codeAgrees_exists` shows that some primitive set agrees with the code. No theorem shows that
  it, or `seededPrims`, is a correct KEM.
* The sizes of `ct1` (960 bytes) and `ct2` (128 bytes) come from `Ciphertext1::len` and
  `Ciphertext2::len` in the Lean translation. These definitions are written by hand from
  libcrux-ml-kem 0.0.10, and no tool checks them against libcrux.
* The proofs assume an axiom for the HKDF of the code and a contract for the HMAC of libcrux.
* Seeded runs use a constant generator for each send. No theorem relates a run with another
  generator to a seeded run. If `fill_bytes` returns a slice of another length, the Lean
  translation of `Array.from_slice` gives the zero array. In Rust, `fill_bytes` writes into a
  fixed-size array.
* {bpref "step_totality"}[] takes a parsed message, not the bytes that `spqr::recv` reads.
* {bpref "pb_roundtrip"}[] does not cover the encoding of the state with prost and
  `decode_state`, nor a `V1State` that does not come from such a state $`s`.

:::leanSources
:::
