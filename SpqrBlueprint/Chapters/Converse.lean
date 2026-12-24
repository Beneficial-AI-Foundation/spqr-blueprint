import Verso
import VersoManual
import VersoBlueprint
import SpqrBlueprint.Diagram
import SpqrBlueprint.LeanSource
import Spqr.Specs.Braid.StateMachine.ShapeInvariant
import Spqr.Specs.Braid.StateMachine.StepTotality
import Spqr.Specs.Braid.StateMachine.PbRoundtrip
import Spqr.Specs.Braid.IncrementalKem.KemRoundTrip

open Verso.Genre
open Verso.Genre.Manual
open Informal
open SpqrBlueprint

#doc (Manual) "Reachable states and a step-wise converse of refinement" =>

The chapter "The code refines a model of the spec" relates each successful call of the code to a
step of $`\mathit{BraidModel}_P`. This chapter shows a converse for single steps on the states that the code
reaches from `init_a` or `init_b`. Every such state has the expected shape
({bpref "reachable_shape"}[]). Take a state with the expected shape that refines a state of
$`\mathit{BraidModel}_P`. Where the model takes a step, the code succeeds with the same step, and
where the model rejects a message, `States::recv` returns an error ({bpref "step_totality"}[]).
Both hold under the conditions that the theorem states. The chapter also proves two round trips:
of reachable states through protobuf ({bpref "pb_roundtrip"}[]), and of the incremental ML-KEM
({bpref "kem_roundtrip"}[]).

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

* {bpref "step_totality"}[] covers failures of `States::recv`, only on states with the expected
  shape. No theorem covers what the caller does after an error, so `mac-failure-no-abort`
  remains a departure.
* {bpref "kem_roundtrip"}[] is about the FIPS 203 models of the libcrux functions, assumes the
  noise bound without bounding its probability, and is not connected to $`P` or to
  {bpref "main_theorem"}[].
* The proofs, except the one of {bpref "kem_roundtrip"}[], assume an axiom for the HKDF of the
  code and a contract for the HMAC of libcrux.
* {bpref "step_totality"}[] takes a parsed message, not the bytes that `spqr::recv` reads.
* {bpref "pb_roundtrip"}[] does not cover the encoding of the state with prost and
  `decode_state`, nor a `V1State` that does not come from such a state $`s`.

:::leanSources
:::
