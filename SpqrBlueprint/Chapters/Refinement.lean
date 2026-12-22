import Verso
import VersoManual
import VersoBlueprint
import SpqrBlueprint.Diagram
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

The chapter "How a party reacts to a message" compares `States::recv` with §2.5 by the names of
the control states and by whether a key is emitted. This chapter compares the whole state, for
both `States::send` and `States::recv`. The verification project writes the state machine of
§2.5 and §2.6 in Lean, over the values that each state holds: the epoch, the authenticator, the
keys, the ciphertexts, and the encoders and decoders. We call it the abstract Braid machine and
write $`\mathit{AbstractBraid}_P`, where $`P` is its choice of primitives (see below). It is not ML-KEM Braid exactly as
the spec writes it: it follows the code at three departures, it does not return the epochs
`sending_epoch` and `receiving_epoch`, and it works for any primitives. The main theorem of this
chapter shows that the code refines $`\mathit{AbstractBraid}_P` if $`P` agrees with the code:
every run of the code from `init_a` or `init_b` is a run of $`\mathit{AbstractBraid}_P` with the
same keys.

{figRef "refinement"}[] shows a run of the code, on top, and a run of $`\mathit{AbstractBraid}_P`, below. A
dashed line means that the two states are related by $`\mathit{Refines}`: they have the same
control state and the same values, except for the header in two states (see the definition
below). Assume that $`P` agrees with the code. Then the states that `init_a` and `init_b` return
are related to the start states `InitAlice` and `InitBob` of §2.6. If the two states are related
and a call of the code succeeds, then $`\mathit{AbstractBraid}_P` has a step to a related state, with the same key. Therefore, step by
step, every run of the code from `init_a` or `init_b` is a run of $`\mathit{AbstractBraid}_P`, and both runs
emit the same keys. This is the main theorem. It does not
state anything about the messages. The Lean proof goes one call at a time, and these theorems
also relate the messages. `send_refines` covers one successful call of `States::send`: for some
randomness, `Send` of $`\mathit{AbstractBraid}_P` returns the code's message, mapped by `absMsg`.
The theorem on seeded runs below names this randomness, under a stronger assumption on
$`P`: if the buffer that `fill_bytes` returned has the length that `States::send` asks for, the
randomness is that buffer. In the states where `States::send` does not call `fill_bytes`, the
randomness is empty.
`recv_refines` covers one successful call of `States::recv`: `Receive` of
$`\mathit{AbstractBraid}_P` takes the code's message, mapped by `absMsg`. The definition of
$`\mathit{Refines}` below gives this map. The proofs of `recv_refines`, of the shape invariant and
of the step theorems below use the equations `CIPHERTEXT1_SIZE_eq` or `CIPHERTEXT2_SIZE_eq`, which give
the ML-KEM 768 ciphertext sizes. The proof of the main theorem uses them through `recv_refines`. In Lean the main theorem is two theorems: `init_refines` for
the start states, and `run_refines` for runs. `run_refines` starts from any pair of states that
are related by $`\mathit{Refines}`, not only from the start states.

:::svgDiagram "refinement.svg" (wide := true) (label := "refinement") (caption := "A run of the code (top) and the run of AbstractBraid_P that the proof of the main theorem builds (bottom). A dashed line is the refinement relation Refines. absMsg and absKey map the code's messages and keys to those of AbstractBraid_P. The main theorem states only the keys.")
:::

$`\mathit{AbstractBraid}_P` takes its primitives as parameters: the incremental KEM of §1.2, the erasure code,
and `MAC`, `PROTOCOL_INFO`, `ToBytes`, `KDF_AUTH` and `KDF_OK` of §2.2. We write $`P` for one
choice of all of them, and the first definition below lists its parts. The authenticator of
§2.4 is built from them. The theorems assume that each primitive returns what the code's function
returns. The encoders and decoders are the code's, and the theorems do not prove that they
compute the erasure code of §2.2.

Where the code departs from the spec, $`\mathit{AbstractBraid}_P` follows the code. Through the primitives, it
takes `kdf-auth-salt`, `protocol-info-no-mac` and `hek-byte-order` as given. In its steps, it
follows `future-epoch-error`, `ct1ack-accepted` and `late-ek-chunk`, and each of these steps names
its departure in the Lean source. The chapter "Departures from the spec" describes all of them.

`Refines` also requires five sizes in the code's state. The project did not choose them: each
one is the size that the code itself builds. A decoder needs one point for every 2 bytes of the
message that it decodes
([`PolyDecoder::new`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/encoding/polynomial.rs#L806-L811)).
The sizes of `ct1` and `ct2` below are those of ML-KEM 768, which the Lean model of libcrux gives
(see the limits). The sizes are these:

* The decoder for `ct2` needs 80 points, for the 128 bytes of `ct2` and the 32 bytes of its MAC
  ([`send_ek.rs`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/send_ek.rs#L171-L173)).
* The decoder for `ct1` needs 480 points, for the 960 bytes of `ct1`
  ([`send_ek.rs`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/send_ek.rs#L87)).
* The decoder for the header needs 48 points, for the 64 bytes of the header and the 32 bytes
  of its MAC ([`send_ct.rs`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/send_ct.rs#L72-L74)).
* A received `ct1` has 960 bytes.
* The MAC key in `NoHeaderReceived` has 32 bytes, the last half of the 64 bytes of `KDF_AUTH`
  ([`Authenticator::update`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/authenticator.rs#L44-L54)).

The code also states the three decoder sizes and the size of `ct1` as invariants, in
annotations for the verification tool hax, for example on
[`receiving_ct2`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/send_ek.rs#L47-L49).
The Lean proofs do not use these annotations. `init_refines`, `send_refines` and `recv_refines`
prove each size where the code builds the state, so every state reached from `init_a` or
`init_b` has them. The theorem on the shape invariant below states these sizes and more as an
invariant of every reachable state. The theorem on the protobuf round trip shows that such a state comes
back unchanged after `States::into_pb` and `States::from_pb`, which convert it to a protobuf
message and back. A state that the caller restores from any other message is not covered: it
need not have the expected shape.

`Refines` carries these sizes for two reasons. First, the code checks a MAC with
[`util::compare`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/util.rs#L25-L33),
which compares only as many bytes as the received MAC has. With the decoder sizes, every received
MAC has 32 bytes, so a MAC that the code accepts also passes the check of
$`\mathit{AbstractBraid}_P`. Second, the contract for the HMAC of libcrux gives a 32-byte tag
only for a key and data of at most `U32.max` bytes. When the code checks the MAC of `ct2`, the
size of `ct1` bounds the data. When it checks the MAC of the header, the size of the MAC key in
`NoHeaderReceived` bounds the key.

The main theorem has these limits:

* It covers successful calls of the code only. The step theorems below add the
  other direction on states with the expected shape, under the conditions that they state: where $`\mathit{AbstractBraid}_P` takes a step, the code
  succeeds, and where $`\mathit{AbstractBraid}_P` rejects a message, `States::recv` returns an
  error and does not panic. The main theorem says nothing about what the caller does after an
  error, so `mac-failure-no-abort` stays a departure.
* It is about one party. It does not show that the two parties get the same keys. The
  primitives $`P` are not assumed to be a correct KEM. The KEM round-trip theorem below shows a KEM
  round trip for the code's own functions, but no theorem combines it with the runs of two
  parties.
* A run records the states and the keys, not the messages.
* The sizes of `ct1` (960 bytes) and `ct2` (128 bytes) come from `CIPHERTEXT1_SIZE` and
  `CIPHERTEXT2_SIZE`. In the Lean translation, these are `Ciphertext1::len` and
  `Ciphertext2::len` with the parameters 960 and 128. The Lean definitions of the two `len`
  functions are written by hand from libcrux-ml-kem 0.0.10, and no tool checks them against
  libcrux.
* There is a choice of primitives that agrees with the code (`codeAgrees_exists`), so the
  assumption can hold. The choice `seededPrims` below also agrees with the code on the buffer
  that `fill_bytes` returned, when that buffer has 64 bytes for `KeyGen` or 32 bytes for
  `Encaps1`. No theorem shows that either choice is a correct KEM.
* The proofs use a hand-written axiom for the HKDF of the code, and a contract for the HMAC of
  libcrux. Both are assumptions, not proofs.

:::definition "primitives" (lean := "BraidModel.Prims")
The primitives $`P` are these functions and values, the fields of the Lean structure `Prims`:

* The erasure code: `Encode`, `next_chunk`, `Decoder.new`, `add_chunk`, and the decoded message
  of a decoder, if it has one.
* The incremental KEM of §1.2: `KeyGen`, `Encaps1`, `Encaps2`, `Decaps`, the check of
  `ek_vector` against the header, and the sizes of the header, `ek_vector`, `ct1` and `ct2`.
* From §2.2: `MAC` and `MAC_SIZE`, `PROTOCOL_INFO`, `ToBytes`, `KDF_AUTH` and `KDF_OK`.
:::

:::definition "abstract_braid" (lean := "BraidModel.State, BraidModel.initAlice, BraidModel.initBob, BraidModel.send, BraidModel.receiveEq, BraidModel.receive, BraidModel.Step, BraidModel.Run") (uses := "primitives, messages")
$`\mathit{AbstractBraid}_P` is the state machine of §2.5 and §2.6 for the primitives $`P`,
changed at `future-epoch-error`, `ct1ack-accepted` and `late-ek-chunk` to follow the code. It has these
parts:

* States. A state $`\sigma` is one of the eleven control states of §2.5 with the values that
  §2.5 gives it, for example `KeysSampled` with the epoch, the authenticator, `dk`, the header,
  `ek_vector` and the encoder of the header. Where §2.5 keeps `ek_seed` and `hek`, the state
  keeps the header `ek_seed ‖ hek` as one value. In `EkReceivedCt1Sampled`, §2.5 keeps only
  `ek_seed`, and the state keeps the whole header. `Encaps2` takes the whole header, as in
  §1.2, where the pseudocode of §2.5 passes `ek_seed`.
* Messages. A message is an epoch and a payload of one of the types of §2.3. `Ct1Ack` carries no
  flag.
* Start states. $`\mathit{InitAlice}_P(k)` is `KeysUnsampled` at epoch 1, and
  $`\mathit{InitBob}_P(k)` is `NoHeaderReceived` at epoch 1. In both, the authenticator is
  initialized from the shared key $`k`.
* Transitions. A transition, or step, from $`\sigma` to $`\sigma'` with the optional key $`k`
  is a send or a receive. A send is $`\mathit{Send}_P(\sigma, r) = (\sigma', m, k)` for some
  randomness $`r` and the message $`m` that it outputs. The randomness is used by `KeyGen` in
  transition (1) and by `Encaps1` in transition (7). A receive is
  $`\mathit{Receive}_P(\sigma, m) = \mathit{some}(\sigma', k)` for some message $`m`.
  $`\mathit{Receive}_P` gives $`\mathit{none}` for a failure, and then there is no step. A
  failure is a failed `VfyHdr` or `VfyCt`, a failed check of `ek_vector`, or a message from a
  later epoch, except in `Ct2Sampled` at the next epoch. A step records the key, but not the
  message.
* Runs. A run from $`\sigma` to $`\sigma'` with the keys $`ks` is a finite sequence of steps
  from $`\sigma` to $`\sigma'`, and $`ks` lists the keys that the steps emit, in order. We write
  $`\sigma \Rightarrow^{*}_{ks} \sigma'`.
* Outputs. Like `States::send` and `States::recv`, $`\mathit{Send}_P` and $`\mathit{Receive}_P`
  do not return the values `sending_epoch` and `receiving_epoch` of §2.5.

For runs of the code we write $`s \to^{*}_{ks} s'` for $`\mathit{Run}(s, s', ks)` ({uses "run"}[]).
:::

:::definition "code_agrees" (lean := "spqr.v1.chunked.states.CodePrims, spqr.v1.chunked.states.CodeAgrees") (uses := "primitives")
The primitives $`P` agree with the code if each primitive returns what the code's function
returns, wherever that function succeeds. The encoders, decoders and chunks are those of the
code. `KDF_AUTH` and `KDF_OK` are the code's HKDF calls, with a salt of 32 zero bytes. For
`KDF_AUTH`, the input key material is `root_key ‖ update_key`. `PROTOCOL_INFO` is
`Signal_PQCKA_V1_MLKEM768`, and the check of `ek_vector` is `ek_matches_header`. Every output of
the code's `generate` and `encaps1` is an output of `KeyGen` and `Encaps1` for some
randomness.
:::

:::definition "refines" (lean := "spqr.v1.chunked.states.absMsg, spqr.v1.chunked.states.absKey, spqr.v1.chunked.states.Refines") (uses := "states, messages, abstract_braid")
A code message maps to the message of $`\mathit{AbstractBraid}_P` with the same epoch and payload. `Ct1Ack(true)` maps
to `Ct1Ack`, and `Ct1Ack(false)` maps to `None`. A code key maps to the pair of its epoch and its
secret. For a list $`ks` of code keys, $`\overline{ks}` is the list of the keys that they map to.

A code state $`s` refines a state $`\sigma` of $`\mathit{AbstractBraid}_P`, written $`\mathit{Refines}(s, \sigma)`, if
both have the same control state and the same epoch, authenticator, byte values, encoders and
decoders. The header of $`\mathit{AbstractBraid}_P` in `KeysSampled` and `EkReceivedCt1Sampled` can be any
value, because the code does not keep it there. Also, $`s` has these sizes: the decoder for
`ct1` needs 480 points, a received `ct1` has 960 bytes, the decoder for `ct2` needs 80 points,
the decoder for the header needs 48 points, and the MAC key in `NoHeaderReceived` has 32 bytes.
:::

:::theorem "main_theorem" (lean := "spqr.v1.chunked.states.init_refines, spqr.v1.chunked.states.run_refines") (uses := "code_agrees, refines, abstract_braid")
Assume that $`P` agrees with the code. Let $`k` be a byte
string. Let $`s_0` be the state that `init_a` returns on $`k` and
$`\sigma_0 = \mathit{InitAlice}_P(k)`, or the state that `init_b` returns on $`k` and
$`\sigma_0 = \mathit{InitBob}_P(k)`. If $`s_0 \to^{*}_{ks} s`, then
$`\sigma_0 \Rightarrow^{*}_{\overline{ks}} \sigma` for some $`\sigma` with
$`\mathit{Refines}(s, \sigma)`.
:::

In the run of $`\mathit{AbstractBraid}_P` that the main theorem gives, each `Send` uses some
randomness, and the theorem does not name it. The next theorem names it for seeded runs, defined
below: each `Send` uses the buffer of the matching call of `States::send`. For this, the
primitives must agree with the code on that buffer.

:::definition "seeded_agrees" (lean := "spqr.v1.chunked.states.SeededAgrees") (uses := "code_agrees")
The primitives $`P` agree with the code on the buffer if they agree with the code and also:
if `generate` succeeds and its `fill_bytes` call returned a buffer of 64 bytes, then `KeyGen`
of $`P` on that buffer gives the keys of `generate`. If `encaps1` succeeds on a header and its
`fill_bytes` call returned a buffer of 32 bytes, then `Encaps1` of $`P` on the header and that
buffer gives the outputs `es`, `ct1` and `ss` of `encaps1`.
:::

:::lemma_ "seeded_prims" (lean := "spqr.v1.chunked.states.seededPrims, spqr.v1.chunked.states.seededAgrees") (uses := "seeded_agrees")
Let `seededPrims` be the primitives whose `KeyGen` is libcrux `from_seed` and whose `Encaps1` is
libcrux `encapsulate1`, both through the FIPS 203 models. `KeyGen` reads the first 64 bytes of
its randomness and `Encaps1` the first 32, with zeros past the end. On a header of fewer than 64
bytes, `Encaps1` gives three empty strings. The other primitives are those of
`codeAgrees_exists`. Then `seededPrims` agrees with the code on the buffer.
:::

:::definition "seeded_run" (lean := "spqr.v1.chunked.states.sendLen, spqr.v1.chunked.states.constRng, spqr.v1.chunked.states.StepInput, spqr.v1.chunked.states.SeededRun, spqr.v1.chunked.states.absInput, BraidModel.RunOn") (uses := "abstract_braid, refines")
`States::send` asks `fill_bytes` for 64 bytes in `KeysUnsampled`, for 32 bytes in
`HeaderReceived`, and for no bytes in the other states. A constant generator for a buffer
returns that buffer on every call of `fill_bytes`.

A seeded run of the code is a run in which each call of `States::send` uses a constant
generator for its own buffer, and the buffer has the length that `States::send` asks for. Its
inputs are the buffers of the sends and the messages of the receives, in order. We write
$`s \to^{*}_{ins, ks} s'`.

A run of $`\mathit{AbstractBraid}_P` on the inputs $`ins` is a run in which each `Send` uses the
randomness of its input and each `Receive` takes the message of its input. We write
$`\sigma \Rightarrow^{*}_{ins, ks} \sigma'`. For code inputs $`ins`, $`\overline{ins}` maps each
buffer to its bytes and each message by `absMsg`.
:::

:::theorem "seeded_theorem" (lean := "spqr.v1.chunked.states.send_refines_fill, spqr.v1.chunked.states.run_refines_seeded") (uses := "seeded_agrees, seeded_run, refines, abstract_braid, main_theorem")
Assume that $`P` agrees with the code on the buffer and that $`\mathit{Refines}(s, \sigma)`. If
$`s \to^{*}_{ins, ks} s'`, then $`\sigma \Rightarrow^{*}_{\overline{ins}, \overline{ks}} \sigma'`
for some $`\sigma'` with $`\mathit{Refines}(s', \sigma')`.

For one call of `States::send` with a generator of any type: if the call succeeds and the buffer
that `fill_bytes` returned has the length that `States::send` asks for (the buffer is empty when
`States::send` does not call `fill_bytes`), then `Send` of
$`\mathit{AbstractBraid}_P` with that buffer as randomness gives a related state, the code's
message mapped by `absMsg` and the code's key mapped by `absKey`.
:::

This theorem has the limits of the main theorem, except that a seeded run records its inputs:
the buffer of each send and the message of each receive. It does not record the messages that
the sends return. It also has these limits:

* It assumes that the buffer has the length that `States::send` asks for. If `fill_bytes`
  returns a slice of another length, `Array.from_slice` in the Lean translation gives the zero
  array, and the translated code runs on zeros. In Rust, `fill_bytes` writes into a fixed-size
  array, so it cannot return a slice of another length.
* A seeded run uses a constant generator for each send. No theorem relates a run with an
  arbitrary generator to a seeded run. Only the theorem for one call covers a generator of any
  type.

The next definition gives the shape of a code state: the sizes of its keys, byte vectors,
encoders and decoders. Every reachable state has this shape, and the last theorems of this
chapter assume it.

:::definition "shape_inv" (lean := "spqr.v1.chunked.states.AuthInv, spqr.v1.chunked.states.EncoderInv, spqr.v1.chunked.states.DecoderInv, spqr.v1.chunked.states.ShapeInv") (uses := "states")
A code state $`s` has the expected shape, written $`\mathit{ShapeInv}(s)`, if these hold:

* The root key and the MAC key of the authenticator have 32 bytes.
* Each stored byte vector has its ML-KEM 768 length: `dk` 2400 bytes, `ek` 1152, `hdr` 64,
  `ct1` 960 and `es` 2080.
* Each slot of an encoder holds 3 points (header and MAC), 36 (`ek`), 30 (`ct1`) or 5 (`ct2`
  and MAC). In the polynomial phase, the slot holds that many coefficients.
* Each decoder needs 48 points (header and MAC), 576 (`ek`), 480 (`ct1`) or 80 (`ct2` and
  MAC). It is not marked complete, and the abscissae in each slot are strictly increasing.

Each control state has its own list of these values. It says nothing about the values of keys,
secrets, epochs or chunks.
:::

:::theorem "shape_invariant" (lean := "spqr.v1.chunked.states.init_a_ok, spqr.v1.chunked.states.init_b_ok, spqr.v1.chunked.states.shapeInv_step, spqr.v1.chunked.states.reachable_shapeInv") (uses := "shape_inv, refines, abstract_braid")
Let $`k` be a byte string with $`|k| + 32 \le \mathit{Usize.max}`. Then `init_a` and `init_b`
succeed on $`k`. Their states have the expected shape, and they refine
$`\mathit{InitAlice}_P(k)` and $`\mathit{InitBob}_P(k)` for every $`P` that agrees with the
code. If a state has the expected shape, then every successful call of `States::send` on it,
with a generator of any type, and every successful call of `States::recv` on it gives a state
with the expected shape. Therefore, if $`s_0` is the state of
`init_a` or `init_b` on $`k` and $`s_0 \to^{*}_{ks} s`, then $`\mathit{ShapeInv}(s)`.
:::

This theorem has the same limit as the main theorem for failed calls. The main theorem starts
from the state that `init_a` or `init_b` returns. This theorem shows that the state exists if
$`|k| + 32 \le \mathit{Usize.max}`.

:::theorem "step_totality" (lean := "spqr.v1.chunked.states.send_ok, spqr.v1.chunked.states.recv_ok, spqr.v1.chunked.states.recv_err") (uses := "shape_inv, refines, abstract_braid, code_agrees, seeded_agrees, seeded_run")
Let $`s` be a code state with $`\mathit{ShapeInv}(s)` and $`\mathit{Refines}(s, \sigma)`.

* Send. Assume that $`P` agrees with the code on the buffer. Let $`b` be a buffer of the length
  that `States::send` asks for in $`s`. Then `States::send` on $`s` with the constant generator
  for $`b` succeeds. Its state refines the state of $`\mathit{Send}_P(\sigma, b)`, and its
  message and key map by `absMsg` and `absKey` to those of $`\mathit{Send}_P(\sigma, b)`.
* Receive succeeds. Assume that $`P` agrees with the code and that the epoch of $`\sigma` plus
  one fits in 64 bits. If $`\mathit{Receive}_P(\sigma, \mathit{absMsg}(m)) = \mathit{some}(\sigma', k)`,
  then `States::recv` on $`s` and $`m` succeeds, with a state that refines $`\sigma'` and a key
  that maps by `absKey` to $`k`.
* Receive fails. Assume that $`P` agrees with the code. If
  $`\mathit{Receive}_P(\sigma, \mathit{absMsg}(m)) = \mathit{none}`, then `States::recv` on $`s`
  and $`m` returns an error and does not panic, at any epoch.
:::

Therefore, on a reachable state whose epoch plus one fits in 64 bits, `States::recv` does not panic:
it succeeds where $`\mathit{AbstractBraid}_P` takes a step and returns an error where it rejects.
A failed `VfyHdr` or `VfyCt`, that is a failed MAC check, is one such rejection. The theorem takes
a parsed message, so it says nothing about the bytes that `spqr::recv` reads. The send part
covers only the constant generator.

:::theorem "pb_roundtrip" (lean := "spqr.v1.chunked.states.ShapeInv.into_pb_from_pb, spqr.v1.chunked.states.run_from_init_into_pb_from_pb") (uses := "shape_inv, shape_invariant")
If $`\mathit{ShapeInv}(s)`, then `States::into_pb` succeeds on $`s` with some message $`pb`,
and `States::from_pb` on $`pb` returns $`s`. Therefore, if $`|k| + 32 \le \mathit{Usize.max}`, every
state of a run from the state of `init_a` or `init_b` on $`k` comes back unchanged after
`into_pb` and `from_pb`.
:::

`into_pb` and `from_pb` convert the state machine part of the state to the protobuf message
`V1State` and back. The library then writes the whole state as bytes with prost, and reads it back
with `decode_state`. No theorem covers that step. A `V1State` that does not come from a state
with the expected shape is not covered either.

:::theorem "kem_roundtrip" (lean := "spqr.incremental_mlkem768.decaps_encaps_roundTrip")
Let one party run `generate`, and another run `encaps1` on the header of its keys and then
`encaps2` on its encapsulation key, each with its own generator. Assume that `fill_bytes`,
`generate`, `encaps1` and `encaps2` succeed and that the K-PKE noise bound of FIPS 203 holds for
the seed and the message that `fill_bytes` returned. Then `decaps` on the decapsulation key and
the two ciphertexts returns the shared secret of `encaps1`.
:::

The theorem is about the FIPS 203 models of the libcrux functions in the Lean translation, not
about libcrux. It assumes the noise bound and does not bound its probability. It is not
connected to the primitives $`P` or to the main theorem.
