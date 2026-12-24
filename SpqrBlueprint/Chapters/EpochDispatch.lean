import Verso
import VersoManual
import VersoBlueprint
import SpqrBlueprint.Diagram
import SpqrBlueprint.LeanSource
import Spqr.Specs.Braid.StateMachine.EpochDispatch

open Verso.Genre
open Verso.Genre.Manual
open Informal
open SpqrBlueprint

#doc (Manual) "How a party reacts to a message" =>

When a message arrives, `States::recv` first compares
the message's epoch with the epoch $`e` of the state. Only a message from epoch $`e` is
read further. {figRef "recv-guards"}[] shows the four cases and the theorem for each. Green boxes
agree with ML-KEM Braid §2.5. The red box is the departure `future-epoch-error`.

:::svgDiagram "recv-guards.svg" (width := "44em") (label := "recv-guards") (caption := "How States::recv acts on the epoch of a message.")
:::

The first case means that a message from an earlier epoch, for example a late or repeated
one, cannot change the state.

`spqr::recv` also chooses the epoch of the message key, which §1.1 calls the receiving epoch.
`States::recv` does not compute it, and the theorems here do not cover it. The chapter
"Departures from the spec" compares this epoch with §2.5.

{figRef "recv-eq"}[] shows what a message from the state's own epoch does, plus the move (13) to
the next epoch. It is {figRef "state-machine"}[] with the send transitions removed and `ct1ack-accepted` and
`late-ek-chunk` added. These theorems do not cover send. Black arrows are the receive transitions of §2.5. Red
arrows are the receive sides of these two departures. The chapter "Departures from the spec"
describes them and their effect.

The blue arrow is the move to the next epoch, from {figRef "recv-guards"}[]. On a self-loop, the chunk
goes into the decoder and does not complete it. A message that no arrow accepts leaves the whole
state unchanged, and the figure does not draw these steps. A failed check gives an error.

:::svgDiagram "recv-eq.svg" (wide := true) (label := "recv-eq") (caption := "The receive transitions for a message from the state's own epoch, with ct1ack-accepted and late-ek-chunk.")
:::

The five theorems below cover every epoch of a message. In each case they give the next control
state, whether a key is emitted, and whether the call returns `Ok` or `Err`. The project compares
these results with §2.5 by reading §2.5: by hand for a message from another epoch, and through
the Lean model `specRecvEq` for a message from the state's own epoch. Under this reading,
`future-epoch-error`, `ct1ack-accepted` and `late-ek-chunk` are the only differences. This holds for calls that return, with the code's decoder and
checks taken as the spec's.

The theorems have these limits:

* `recv_of_lt`, `recv_of_gt`, `recv_Ct2Sampled_next_epoch` and `recv_of_eq_unexpected` are total
  and state the whole result of the call. `recv_of_eq_refines` holds only for calls that return.
  Some handlers panic if a state field has the wrong size, for example
  [transition (2)](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/send_ek.rs#L91-L92) and
  [transition (12)](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/incremental_mlkem768.rs#L75-L76).
  The chapter "Reachable states and a step-wise converse of refinement" shows that a state reached from
  `init_a` or `init_b` on a key $`k` with $`|k| + 32 \le 2^{w} - 1`, where $`w` is the number
  of bits of `usize`, has the expected sizes, and that on such a state `States::recv` does not
  panic if the epoch plus one fits in 64 bits.
* `recv_of_eq_refines` compares control states and whether a key is emitted. It does not compare
  the data of the states or the value of the key.
* That `specRecvEq` follows §2.5 is a reading of §2.5, not a theorem.
* `specRecvEq` uses the code's decoder and checks. The theorems do not prove that they compute
  the decoder and the checks of the spec. The `hek` comparison is known to differ from the spec,
  by `hek-byte-order`.
* Transitions (3), (5), (6), (9), (10) and (11), and the step of `late-ek-chunk` to `Ct2Sampled`,
  need a chunk that completes the decoder. The theorems of this chapter do not prove that the decoder completes after enough
  chunks. Therefore,
  `recv_of_eq_refines` also holds for a run in which the decoder never completes and none of
  these transitions occurs.

:::defTitle "recv_of_lt" "Message from an earlier epoch"
:::

:::theorem "recv_of_lt" (lean := "spqr.v1.chunked.states.recv_of_lt") (uses := "calls")
Let $`s` be a state and $`m` a message. If $`m.\mathit{epoch} < s.\mathtt{uc}.\mathtt{epoch}`, then $`\mathit{recv}(s, m) = \mathit{Ok}(s, \mathit{none})`.
:::

:::defTitle "recv_of_gt" "Message from a later epoch"
:::

:::theorem "recv_of_gt" (lean := "spqr.v1.chunked.states.recv_of_gt") (uses := "calls, recv_next_epoch")
Let $`s` be a state and $`m` a message. Assume:

* $`s.\mathtt{uc}.\mathtt{epoch} < m.\mathit{epoch}`.
* If $`\mathit{name}(s)` is `Ct2Sampled`, then $`m.\mathit{epoch} \neq s.\mathtt{uc}.\mathtt{epoch} + 1` in $`\mathbb{N}`.
  {uses "recv_next_epoch"}[] covers that case.

Then $`\mathit{recv}(s, m) = \mathit{Err}(\mathit{EpochOutOfRange}(m.\mathit{epoch}))`.
:::

:::defTitle "recv_next_epoch" "Message from the next epoch in Ct2Sampled"
:::

:::theorem "recv_next_epoch" (lean := "spqr.v1.chunked.states.recv_Ct2Sampled_next_epoch") (uses := "calls")
Let $`s` be a state and $`m` a message. If $`\mathit{name}(s)` is `Ct2Sampled` and $`m.\mathit{epoch} = s.\mathtt{uc}.\mathtt{epoch} + 1` in $`\mathbb{N}`, then
$`\mathit{recv}(s, m) = \mathit{Ok}(s', \mathit{none})`, where $`s'` is the state `KeysUnsampled`
at epoch $`m.\mathit{epoch}` with the authenticator of $`s`.
:::

:::defTitle "expects" "Expected payloads"
:::

:::definition "expects" (lean := "spqr.v1.chunked.states.States.Expects") (uses := "states, messages")
For a state $`s = (c, d)` and a payload $`p`, $`\mathit{Expects}(s, p)` holds exactly when
$`(c, p)` is one of the eleven pairs below. Here $`x` stands for any chunk.

* `(KeysSampled, Ct1(x))`, `(HeaderSent, Ct1(x))`, `(Ct1Received, Ct2(x))`,
  `(EkSentCt1Received, Ct2(x))` and `(NoHeaderReceived, Hdr(x))`.
* `(Ct1Sampled, Ek(x))`, `(Ct1Sampled, EkCt1Ack(x))`, `(EkReceivedCt1Sampled, EkCt1Ack(x))` and
  `(Ct1Acknowledged, EkCt1Ack(x))`.
* `(EkReceivedCt1Sampled, Ct1Ack(true))`, from `ct1ack-accepted`, and
  `(Ct1Acknowledged, Ek(x))`, from `late-ek-chunk`.
:::

:::defTitle "spec_recv_eq" "Receive of the spec at the current epoch"
:::

:::definition "spec_recv_eq" (lean := "spqr.v1.chunked.states.decodes, spqr.v1.chunked.states.States.Decodes, spqr.v1.chunked.states.States.CheckPasses, spqr.v1.chunked.states.States.Accepts, spqr.v1.chunked.states.States.Rejects, spqr.v1.chunked.states.specRecvEq") (uses := "states, messages")
Let $`s = (c, d)` be a state and $`p` a payload. If $`p` carries a chunk $`x` and $`(c, p)` is
one of the pairs below, $`c` adds $`x` to a decoder $`\delta` that $`d` holds. The chunk completes $`\delta` with the
message $`m` if `add_chunk` on $`\delta` and $`x` gives $`\delta'`, and `decoded_message` on
$`\delta'` gives $`\mathit{some}(m)`.

* `HeaderSent` and `Ct1(x)`: the decoder `receiving_ct1`.
* `EkSentCt1Received` and `Ct2(x)`: the decoder `receiving_ct2`.
* `NoHeaderReceived` and `Hdr(x)`: the decoder `receiving_hdr`.
* `Ct1Sampled` or `Ct1Acknowledged`, and `Ek(x)` or `EkCt1Ack(x)`: the decoder `receiving_ek`.

A message $`m` passes the check of $`c` if the call below returns without a panic and succeeds.
Here $`m[..i]` is the first $`i` bytes of $`m` and $`m[i..]` is the rest.

* `EkSentCt1Received`: [`recv_ct2`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/unchunked/send_ek.rs#L139-L172) on
  $`m[..i]` and $`m[i..]` returns `Ok`, with $`i` = `CIPHERTEXT2_SIZE`.
* `NoHeaderReceived`: [`verify_hdr`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/authenticator.rs#L82-L88) on the authenticator and the
  epoch of $`d`, $`m[..i]` and $`m[i..]` returns `Ok`, with $`i` = `HEADER_SIZE`.
* `Ct1Sampled` and `Ct1Acknowledged`: [`ek_matches_header`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/incremental_mlkem768.rs#L28-L30)
  on $`m` and the header in $`d` returns `true`.
* Every other control state, `HeaderSent` included: every $`m` passes.

$`\mathit{Accepts}(s, p)` holds if the chunk of $`p` completes the decoder of $`s` with a message
that passes the check of $`c`. $`\mathit{Rejects}(s, p)` holds if it completes the decoder with a
message that does not pass. On every other pair $`(c, p)`, neither holds. For $`n \in C` and a Boolean $`b`, let $`\mathit{complete}(n, b)` be
$`\mathit{some}(n, b)` if $`\mathit{Accepts}(s, p)`, $`\mathit{none}` if $`\mathit{Rejects}(s, p)`, and
$`\mathit{some}(c, \mathit{false})` otherwise.

Then $`\mathit{specRecvEq}(s, p)`, an optional pair of a control state and a Boolean, is given by
the first row below that matches $`(c, p)`. The number in brackets is the transition of §2.5.

* `(KeysSampled, Ct1(x))`: $`\mathit{some}`(`HeaderSent`, $`\mathit{false}`). (2)
* `(HeaderSent, Ct1(x))`: $`\mathit{complete}`(`Ct1Received`, $`\mathit{false}`). (3)
* `(Ct1Received, Ct2(x))`: $`\mathit{some}`(`EkSentCt1Received`, $`\mathit{false}`). (4)
* `(EkSentCt1Received, Ct2(x))`: $`\mathit{complete}`(`NoHeaderReceived`, $`\mathit{true}`). (5)
* `(NoHeaderReceived, Hdr(x))`: $`\mathit{complete}`(`HeaderReceived`, $`\mathit{false}`). (6)
* `(Ct1Sampled, Ek(x))`: $`\mathit{complete}`(`EkReceivedCt1Sampled`, $`\mathit{false}`). (10)
* `(Ct1Sampled, EkCt1Ack(x))`: $`\mathit{some}`(`Ct2Sampled`, $`\mathit{false}`) if
  $`\mathit{Accepts}(s, p)`, $`\mathit{none}` if $`\mathit{Rejects}(s, p)`, and
  $`\mathit{some}`(`Ct1Acknowledged`, $`\mathit{false}`) otherwise. (9) and (8)
* `(EkReceivedCt1Sampled, EkCt1Ack(x))`: $`\mathit{some}`(`Ct2Sampled`, $`\mathit{false}`). (12)
* `(EkReceivedCt1Sampled, Ct1Ack(true))`: $`\mathit{some}`(`Ct2Sampled`, $`\mathit{false}`).
  This is `ct1ack-accepted`.
* `(Ct1Acknowledged, EkCt1Ack(x))`: $`\mathit{complete}`(`Ct2Sampled`, $`\mathit{false}`). (11)
* `(Ct1Acknowledged, Ek(x))`: $`\mathit{complete}`(`Ct2Sampled`, $`\mathit{false}`). This is
  `late-ek-chunk`.
* Every other pair: $`\mathit{some}(c, \mathit{false})`.
:::

:::defTitle "recv_of_eq_unexpected" "Unexpected payload at the current epoch"
:::

:::theorem "recv_of_eq_unexpected" (lean := "spqr.v1.chunked.states.recv_of_eq_unexpected") (uses := "calls, expects")
Let $`s` be a state and $`m` a message. If $`m.\mathit{epoch} = s.\mathtt{uc}.\mathtt{epoch}` and not $`\mathit{Expects}(s, m.\mathit{payload})`, then
$`\mathit{recv}(s, m) = \mathit{Ok}(s, \mathit{none})`.
:::

:::defTitle "recv_of_eq_refines" "Receive at the current epoch follows the spec"
:::

:::theorem "recv_of_eq_refines" (lean := "spqr.v1.chunked.states.recv_of_eq_refines") (uses := "calls, spec_recv_eq")
Let $`s` be a state and $`m` a message with $`m.\mathit{epoch} = s.\mathtt{uc}.\mathtt{epoch}`. Assume
that $`\mathit{recv}(s, m)` does not panic. Then:

* If $`\mathit{recv}(s, m) = \mathit{Ok}(s', k)`, then
  $`\mathit{specRecvEq}(s, m.\mathit{payload}) = \mathit{some}(\mathit{name}(s'), b)`, where $`b`
  is true exactly when the call emits a key ($`k \neq \mathit{none}`).
* If $`\mathit{recv}(s, m) = \mathit{Err}(e)` for some $`e`, then
  $`\mathit{specRecvEq}(s, m.\mathit{payload}) = \mathit{none}`.
:::

:::leanSources
:::
