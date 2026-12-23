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
whole party state. For a {bpref "primitives"}[primitive set] $`P`, $`\mathit{AbstractBraid}_P`
is a Lean model of the state machine of §2.5 and §2.6 ({bpref "abstract_braid"}[]). The main
result, {bpref "main_theorem"}[], states that if $`P` {bpref "code_agrees"}[agrees with the code],
then every finite sequence of successful calls of the code from `init_a` or `init_b` is a run
of $`\mathit{AbstractBraid}_P` that emits the same keys. The theorem does not fix the inputs of that run: each `Send` uses some
randomness and each `Receive` some message. {bpref "seeded_theorem"}[] fixes them, under a
stronger assumption on $`P`. In a seeded run, each send of the code gets a buffer $`b` from a
constant generator. The run of $`\mathit{AbstractBraid}_P` then uses the same $`b` as the
randomness of `Send`, receives the code's messages under $`\mathit{absMsg}`, and emits the same
keys. {figRef "refinement"}[] shows a seeded run.

:::svgDiagram "refinement.svg" (wide := true) (label := "refinement") (caption := "A seeded run of the code from init_a or init_b (top) and the run of AbstractBraid_P that the proof of the seeded theorem builds (bottom). A dashed line is the refinement relation Refines. absMsg and absKey map the code's messages and keys to those of AbstractBraid_P.")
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

:::defTitle "abstract_braid" "Abstract Braid machine"
:::

:::definition "abstract_braid" (lean := "BraidModel.State, BraidModel.initAlice, BraidModel.initBob, BraidModel.send, BraidModel.receiveEq, BraidModel.receive, BraidModel.Step, BraidModel.Run") (uses := "primitives")
Adapted from ML-KEM Braid §2.3, §2.5 and §2.6.

Let $`P` be a primitive set. The *abstract Braid machine* $`\mathit{AbstractBraid}_P` is the
state machine of §2.5 and §2.6 over $`P`, changed to follow the code at three
{ref "departures"}[departures]: `future-epoch-error`, `ct1ack-accepted` and `late-ek-chunk`.

*States.* A state $`\sigma` has one of the eleven control states of {uses "states"}[], an epoch
in $`\mathbb{N}`, and the other values that §2.5 stores in it. Where §2.5 stores `ek_seed` and `hek`, or only `ek_seed` as in
`EkReceivedCt1Sampled`, $`\sigma` stores the header `ek_seed ‖ hek`. `Encaps2` takes the header,
as in §1.2.

*Messages.* A message has the payload types of {uses "messages"}[], with the chunks of $`P`,
but its epoch is in $`\mathbb{N}` and `Ct1Ack` carries no flag.

*Initial states.* $`\mathit{InitAlice}_P(k)` is `KeysUnsampled` and $`\mathit{InitBob}_P(k)` is
`NoHeaderReceived`, both at epoch 1, with the authenticator initialized from the shared key $`k`.
$`\mathit{InitBob}_P(k)` also holds the decoder `Decoder.new` of the size of the header plus
`MAC_SIZE`.

*Steps.* A step from $`\sigma` to $`\sigma'` with an optional key $`k` is either
$`\mathit{Send}_P(\sigma, r) = (\sigma', m, k)` for some randomness $`r` and message $`m`, or
$`\mathit{Receive}_P(\sigma, m) = \mathit{some}(\sigma', k)` for some message $`m`. `KeyGen`
uses $`r` in transition (1) and `Encaps1` in transition (7). $`\mathit{Receive}_P` returns
$`\mathit{none}` on a failed `VfyHdr` or `VfyCt`, a failed check of `ek_vector`, or a message
from a later epoch other than the next epoch in `Ct2Sampled`. Neither function returns
`sending_epoch` or `receiving_epoch`.

*Runs.* $`\sigma \Rightarrow^{*}_{ks} \sigma'` denotes a finite sequence of steps from $`\sigma`
to $`\sigma'` whose keys, in order, are $`ks`. A run records the keys, not the messages. For
runs of the code, $`s \to^{*}_{ks} s'` denotes $`\mathit{Run}(s, s', ks)` ({uses "run"}[]).
:::

:::defTitle "code_agrees" "Agreement with the code"
:::

:::definition "code_agrees" (lean := "spqr.v1.chunked.states.CodePrims, spqr.v1.chunked.states.CodeAgrees") (uses := "primitives")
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
  $`\mathit{KeyGen}(r) = (\mathit{dk}, \mathit{hdr}, \mathit{ek})` for some randomness $`r`;
* if the code's `encaps1` on a header $`h` returns $`(\mathit{ct}_1, \mathit{es}, \mathit{ss})`,
  then $`\mathit{Encaps1}(h, r) = (\mathit{es}, \mathit{ct}_1, \mathit{ss})` for some randomness
  $`r`.
:::

:::defTitle "abs_maps" "Abstraction of messages and keys"
:::

:::definition "abs_maps" (lean := "spqr.v1.chunked.states.absMsg, spqr.v1.chunked.states.absKey") (uses := "messages, abstract_braid")
A code epoch, a 64-bit unsigned integer, is read as its value in $`\mathbb{N}`. A code message is a
pair $`(e, p)` of an epoch and a payload, and a code key is a pair $`(e, x)` of an epoch and a
secret. We define
$$`\mathit{absMsg}(e, p) = \begin{cases} (e, \mathtt{Ct1Ack}) & \text{if } p = \mathtt{Ct1Ack}(\mathit{true}), \\ (e, \mathtt{None}) & \text{if } p = \mathtt{Ct1Ack}(\mathit{false}), \\ (e, p') & \text{otherwise,} \end{cases}`
where $`p'` is the payload of $`\mathit{AbstractBraid}_P` with the same name and chunk as $`p`.
On the right, $`\mathtt{Ct1Ack}` is the payload of $`\mathit{AbstractBraid}_P`, which carries no
flag. We also define
$$`\mathit{absKey}(e, x) = (e, x).`
For an optional code key $`k`, $`\mathit{absKey}(k)` denotes $`\mathit{none}` if $`k = \mathit{none}`
and $`\mathit{some}(\mathit{absKey}(k'))` if $`k = \mathit{some}(k')`. In Lean, this is
`Option.map absKey`.
For a list $`ks = [k_1, \dots, k_n]` of code keys, $`\overline{ks}` denotes
$`[\mathit{absKey}(k_1), \dots, \mathit{absKey}(k_n)]`.
:::

:::defTitle "refines" "Refinement relation"
:::

:::definition "refines" (lean := "spqr.v1.chunked.states.Refines") (uses := "states, abstract_braid")
For a code state $`s`, $`s.f` denotes the field $`f` of its data, including the fields of its
unchunked state and its authenticator. $`\mathit{pts}(D)` is the number of points that a decoder
$`D` needs, and $`|x|` is the length of a byte string $`x`. A code state $`s` *refines* a state
$`\sigma` of $`\mathit{AbstractBraid}_P`, written $`\mathit{Refines}(s, \sigma)`, if

* $`\mathit{name}(s) = \mathit{name}(\sigma)`, $`\mathit{epochOf}(s) = \sigma.\mathit{epoch}`
  ({uses "epoch_of"}[]) and $`\sigma.\mathit{auth} = (s.\mathtt{root\_key}, s.\mathtt{mac\_key})`;
* $`\sigma.x = s.x` for each byte value $`x` among `dk`, `ek`, `hdr`, `ct1` and `es` that
  $`\sigma` stores, except $`\sigma.\mathtt{hdr}` in `KeysSampled` and `EkReceivedCt1Sampled`,
  which is arbitrary because the code does not store it there;
* each encoder and decoder of $`\sigma` is the field of $`s` for the same data: `sending_hdr`,
  `sending_ek`, `sending_ct1`, `sending_ct2`, `receiving_hdr`, `receiving_ek`, `receiving_ct1` or
  `receiving_ct2`;
* $`\mathit{pts}(s.\mathtt{receiving\_ct1}) = 480` in `HeaderSent`,
  $`\mathit{pts}(s.\mathtt{receiving\_ct2}) = 80` in `EkSentCt1Received`,
  $`|s.\mathtt{ct1}| = 960` in `Ct1Received` and `EkSentCt1Received`, and
  $`\mathit{pts}(s.\mathtt{receiving\_hdr}) = 48` and $`|s.\mathtt{mac\_key}| = 32` in
  `NoHeaderReceived`.

The sizes are those that the code builds
([`send_ek.rs`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/send_ek.rs#L87),
[`send_ek.rs`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/send_ek.rs#L171-L173),
[`send_ct.rs`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/send_ct.rs#L72-L74),
[`Authenticator::update`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/authenticator.rs#L44-L54)). Because
[`util::compare`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/util.rs#L25-L33) compares only
as many bytes as the received MAC has, the decoder sizes are needed so that a MAC that the code
accepts also passes the check of $`\mathit{AbstractBraid}_P`. The HMAC contract of libcrux gives a
32-byte tag only for a key and data of at most $`\mathit{U32.max} = 2^{32} - 1` bytes. The size of `ct1` bounds the
data of the MAC of `ct2`, and the size of the MAC key in `NoHeaderReceived` bounds the key of
the MAC of the header.
:::

:::defTitle "main_theorem" "Refinement of runs"
:::

:::theorem "main_theorem" (lean := "spqr.v1.chunked.states.init_refines, spqr.v1.chunked.states.run_refines") (uses := "code_agrees, abs_maps, refines, abstract_braid")
Let $`P` be a primitive set that agrees with the code, and let $`k` be a byte string. Let
$`(s_0, \sigma_0)` be either the state of `init_a` on $`k` and $`\mathit{InitAlice}_P(k)`, or the
state of `init_b` on $`k` and $`\mathit{InitBob}_P(k)`. If $`s_0 \to^{*}_{ks} s`, then
$`\sigma_0 \Rightarrow^{*}_{\overline{ks}} \sigma` for some $`\sigma` with
$`\mathit{Refines}(s, \sigma)`.

Each `Send` step of this run uses some randomness $`r`, and each `Receive` step some message. The
theorem relates neither to the code's. For a seeded run, {bpref "seeded_theorem"}[] takes $`r` to
be the buffer of the constant generator and the message to be the code's under $`\mathit{absMsg}`.
:::

In Lean, `init_refines` relates the initial states, and `run_refines` extends
$`\mathit{Refines}` along a run from any related pair.

:::defTitle "seeded_theorem" "Refinement of seeded runs"
:::

:::theorem "seeded_theorem" (lean := "spqr.v1.chunked.states.SeededAgrees, spqr.v1.chunked.states.sendLen, spqr.v1.chunked.states.constRng, spqr.v1.chunked.states.StepInput, spqr.v1.chunked.states.send_eq_fill, spqr.v1.chunked.states.SeededRun, spqr.v1.chunked.states.absInput, BraidModel.RunOn, spqr.v1.chunked.states.run_refines_seeded, spqr.v1.chunked.states.codeAgrees_exists, spqr.v1.chunked.states.seededPrims, spqr.v1.chunked.states.seededAgrees") (uses := "code_agrees, abs_maps, refines, abstract_braid, main_theorem")
A primitive set $`P` *agrees with the code on the buffer* if it agrees with the code and

* if `generate` succeeds and its `fill_bytes` call returned 64 bytes, then `KeyGen` on these
  bytes gives the keys of `generate`;
* if `encaps1` succeeds on a header and its `fill_bytes` call returned 32 bytes, then `Encaps1`
  on the header and these bytes gives the outputs `es`, `ct1` and `ss` of `encaps1`.

`States::send` asks `fill_bytes` for 64 bytes in `KeysUnsampled`, 32 bytes in `HeaderReceived`,
and no bytes otherwise. The *constant generator* for a buffer returns the buffer on every call of
`fill_bytes`. A *seeded run* $`s \to^{*}_{ins, ks} s'` of the code is a run in which each
`States::send` uses the constant generator for a buffer of the length that it asks for. Its
inputs $`ins` are the buffers of the sends and the messages of the receives, in order. A run
$`\sigma \Rightarrow^{*}_{ins, ks} \sigma'` of $`\mathit{AbstractBraid}_P` on inputs $`ins` uses
the randomness of each input in `Send` and its message in `Receive`. For code inputs $`ins`,
$`\overline{ins}` maps each buffer to its bytes and each message by $`\mathit{absMsg}`.

Let $`P` agree with the code on the buffer, and let $`\mathit{Refines}(s, \sigma)`. If
$`s \to^{*}_{ins, ks} s'`, then $`\sigma \Rightarrow^{*}_{\overline{ins}, \overline{ks}} \sigma'`
for some $`\sigma'` with $`\mathit{Refines}(s', \sigma')`.

Some primitive set agrees with the code on the buffer: let `seededPrims` be the primitive set of
`codeAgrees_exists` with `KeyGen` replaced by libcrux `from_seed` and `Encaps1` by libcrux
`encapsulate1`, both through the FIPS 203 models. `KeyGen` reads the first 64 bytes of its
randomness and `Encaps1` the first 32, padded with zeros, and `Encaps1` gives three empty strings
on a header of fewer than 64 bytes. Then `seededPrims` agrees with the code on the buffer.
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

:::defTitle "step_totality" "Totality of steps"
:::

:::theorem "step_totality" (lean := "spqr.v1.chunked.states.init_a_ok, spqr.v1.chunked.states.init_b_ok, spqr.v1.chunked.states.shapeInv_step, spqr.v1.chunked.states.reachable_shapeInv, spqr.v1.chunked.states.send_ok, spqr.v1.chunked.states.recv_ok, spqr.v1.chunked.states.recv_err") (uses := "shape_inv, abs_maps, refines, abstract_braid, code_agrees, seeded_theorem")
*Shape.* Let $`k` be a byte string with $`|k| + 32 \le \mathit{Usize.max}`, where
$`\mathit{Usize.max} = 2^{w} - 1` is the largest value of `usize` on a $`w`-bit platform. Then
`init_a` and `init_b` succeed on $`k`, and their states have the expected shape and refine
$`\mathit{InitAlice}_P(k)` and $`\mathit{InitBob}_P(k)` for every $`P` that agrees with the code. If
$`\mathit{ShapeInv}(s)`, then every successful call of `States::send` on $`s`, with a generator
of any type, and every successful call of `States::recv` on $`s` gives a state with the expected
shape. Hence, if $`s_0` is the state of `init_a` or `init_b` on $`k` and $`s_0 \to^{*}_{ks} s`,
then $`\mathit{ShapeInv}(s)`.

Let $`s` be a code state with $`\mathit{ShapeInv}(s)` and $`\mathit{Refines}(s, \sigma)`.

* *Send.* Let $`P` agree with the code on the buffer, and let $`b` be a buffer of the length
  that `States::send` asks for in $`s`. Then `States::send` on $`s` with the constant generator
  for $`b` succeeds. Its state refines the state of $`\mathit{Send}_P(\sigma, b)`, and its
  message and key map by $`\mathit{absMsg}` and $`\mathit{absKey}` to those of
  $`\mathit{Send}_P(\sigma, b)`.
* *Receive succeeds.* Let $`P` agree with the code, and let the epoch of $`\sigma` plus one fit
  in 64 bits. If $`\mathit{Receive}_P(\sigma, \mathit{absMsg}(m)) = \mathit{some}(\sigma', k)`,
  then `States::recv` on $`s` and $`m` succeeds, with a state that refines $`\sigma'` and a key
  that maps by $`\mathit{absKey}` to $`k`.
* *Receive fails.* Let $`P` agree with the code. If
  $`\mathit{Receive}_P(\sigma, \mathit{absMsg}(m)) = \mathit{none}`, then `States::recv` on $`s`
  and $`m` returns an error and does not panic, at any epoch.
:::

:::defTitle "pb_roundtrip" "Protobuf round trip of states"
:::

:::theorem "pb_roundtrip" (lean := "spqr.v1.chunked.states.ShapeInv.into_pb_from_pb, spqr.v1.chunked.states.run_from_init_into_pb_from_pb") (uses := "shape_inv, step_totality")
If $`\mathit{ShapeInv}(s)`, then `States::into_pb` succeeds on $`s` with some protobuf message
`V1State` $`pb`, and `States::from_pb` on $`pb` returns $`s`. In particular, if
$`|k| + 32 \le \mathit{Usize.max}`, every state of a run from the state of `init_a` or `init_b`
on $`k` comes back unchanged.
:::

:::defTitle "kem_roundtrip" "Round trip of the incremental ML-KEM"
:::

:::theorem "kem_roundtrip" (lean := "spqr.incremental_mlkem768.decaps_encaps_roundTrip")
Let one party run `generate`, with result `keys`, and another run `encaps1` on `keys.hdr`, with
result $`(ct_1, es, ss)`, and then `encaps2` on `keys.ek` and $`es`, with result $`ct_2`. Each
party has its own generator. Let $`d` and $`m` be the buffers that `fill_bytes` returned to
`generate` and `encaps1`, read as arrays of 64 and 32 bytes, where a buffer of another length
is read as the zero array. Assume that

* `fill_bytes`, `generate`, `encaps1` and `encaps2` succeed;
* the K-PKE noise bound of FIPS 203 holds at the K-PKE seed, the first 32 bytes of $`d`, and the
  message $`m`: every coefficient of the decryption noise has centred absolute value less than
  $`\lfloor q/4 \rfloor = 832`, where $`q = 3329` is the ML-KEM modulus.

Then `decaps` on `keys.dk`, $`ct_1` and $`ct_2` returns $`ss`.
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
  `decode_state`, nor a `V1State` that does not come from a state with the expected shape.

:::leanSources
:::
