import Verso
import VersoManual
import VersoBlueprint
import SpqrBlueprint.Diagram
import SpqrBlueprint.LeanSource
import Spqr.Specs.V1.Chunked.States.Serialize.Message.Roundtrip
import Spqr.Specs.V1.Chunked.States.Serialize.Message.NotInjective

open Verso.Genre
open Verso.Genre.Manual
open Informal
open SpqrBlueprint

#doc (Manual) "How a message is written as bytes" =>

The earlier chapters treat a message as a value of the type `Message`. Between the parties, a
message travels as a byte string. ML-KEM Braid §2.3 (p. 8) describes the fields of a message and
leaves their byte format to the implementation. [`Message::serialize`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states/serialize.rs#L172-L197)
writes the bytes. The public function
[`spqr::recv`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/lib.rs#L355-L486)
reads them back in two steps.
[`msg_preamble`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/lib.rs#L563-L590)
reads a version byte, the epoch and an index. Then
[`Message::deserialize`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states/serialize.rs#L200-L219)
reads the payload from the remaining bytes. `spqr::recv`
[gives the message to `States::recv`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/lib.rs#L458-L460)
of the chapter "How a party reacts to a message", and it uses the index to
[look up the message key](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/lib.rs#L467).

The epoch, the index and the index of a chunk are written as varints. A varint (LEB128) stores
a number in groups of 7 bits, the lowest group first, one group in each byte. The high bit of a
byte is 1 if another byte follows. For example, `05` is 5 and `81 01` is 129.
{figRef "wire-roundtrip"}[] shows the layout and the calls.

:::svgDiagram "wire-roundtrip.svg" (wide := true) (label := "wire-roundtrip") (caption := "How a message goes to bytes and back. The green arrow is the round trip: the parse gives m back if e ≠ 0 and p is not Ct1Ack(false).")
:::

This chapter answers two questions. First, does a parse of the bytes that `serialize` writes
give the message back? Second, can two different inputs give the same output?

The answer to the first question is yes, except for two kinds of message. For these,
`serialize` writes bytes, but the parse does not give the message back:

* A message with epoch 0. `msg_preamble`
  [rejects epoch 0](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/lib.rs#L575-L577),
  so the parse fails. Both parties
  [start at epoch 1](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/unchunked/send_ek.rs#L78)
  and the epoch only goes up, so a party does not send epoch 0 unless the epoch overflows. This
  follows from the code and is not proved here.
* A message with the payload `Ct1Ack(false)`. `Message::deserialize`
  [always rebuilds `Ct1Ack(true)`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states/serialize.rs#L208),
  so the parse gives a different message.
  [`States::send` builds only `Ct1Ack(true)`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states.rs#L180-L183),
  so no party sends this payload.

The answer to the second question is also yes. {figRef "wire-collisions"}[] shows one example
for each step:

* `serialize` writes only the tag for a `Ct1Ack` payload, and
  [`MessageType::from_payload`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states/serialize.rs#L128)
  gives both flags the tag `04`. Thus, two messages have the same bytes. No party sends
  `Ct1Ack(false)`, so this is not an ambiguity between two messages that are sent.
* [`decode_varint`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/lib.rs#L524-L561)
  reads a varint for `msg_preamble`, and it accepts a varint that is longer than necessary.
  `81 00` is 1, as `01` is.
* `Message::deserialize`
  [ignores bytes after the message on purpose](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states/serialize.rs#L215-L218).
  A comment in the code gives the reason: later versions of the protocol can add data.

:::svgDiagram "wire-collisions.svg" (width := "36em") (label := "wire-collisions") (caption := "Three collisions. In each row, two different inputs give one result. Bytes are hexadecimal.")
:::

The theorem `recv_eq_of_parse_eq` shows that these collisions do not change what `spqr::recv`
returns. `spqr::recv` uses the bytes only through the version, the epoch, the index and the
result of `Message::deserialize`. Therefore, it returns the same result on byte strings that agree on
these, from any state. `recv_on_witnesses` applies this to the byte strings of
{figRef "wire-collisions"}[].

The theorems have these limits:

* `roundtrip` reads back only the bytes that `serialize` writes. In these bytes each varint has
  the shortest form.
* `roundtrip` is about `serialize`, `msg_preamble` and `Message::deserialize`, not about
  `spqr::recv`. It does not show that `spqr::recv` accepts a message that a party sends.
  `spqr::recv` can still return an error, for example
  [if the versions of the two parties differ](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/lib.rs#L373-L374).
* Rows 2 and 3 of {figRef "wire-collisions"}[] are single examples. The theorems do not describe
  all the byte strings that parse to the same message.
* `recv_eq_of_parse_eq` is about the value that `spqr::recv` returns. This value can be the same
  error on both inputs. A caller that keeps the raw bytes, for example to find repeated
  messages, can tell the byte strings apart. Whether this matters depends on what the caller
  authenticates. The verification project read the libsignal code and found that the MAC of
  its `SignalMessage` covers the exact bytes. This reading is outside the Lean translation and
  is not proved.

:::defTitle "wire_calls" "Calls of the wire format"
:::

:::definition "wire_calls" (lean := "spqr.v1.chunked.states.serialize.Message.serialize, spqr.msg_preamble, spqr.v1.chunked.states.serialize.Message.deserialize, spqr.recv") (uses := "messages")
These are the calls of {figRef "wire-roundtrip"}[]. Each has a result as in {uses "calls"}[]:
`Ok`, `Err` or a panic, except $`\mathit{serialize}`, which has no `Err` case.

* For a message $`m` and a 32-bit index $`i`, $`\mathit{serialize}(m, i)` is the result of
  `Message::serialize`: a byte string or a panic.
* For a byte string $`b`, $`\mathit{preamble}(b)` is the result of `msg_preamble`. On success it
  is $`\mathit{Ok}(p)`, where $`p` is a preamble: a record with the fields $`\mathit{version}`,
  $`\mathit{epoch}`, $`\mathit{index}` and $`\mathit{remaining}`, the bytes after the index. On
  the empty byte string, it is $`\mathit{Ok}(p)` with version, epoch and index $`0` and empty
  $`\mathit{remaining}`.
* For an epoch $`e` and a byte string $`r`, $`\mathit{deserialize}(e, r)` is the result of
  `Message::deserialize`.
* For byte strings $`\sigma`, the serialized state of a party, and $`b`,
  $`\mathit{recvBytes}(\sigma, b)` is the result of `spqr::recv`.
:::

:::defTitle "roundtrip" "Round trip of the wire format"
:::

:::theorem "roundtrip" (lean := "spqr.v1.chunked.states.serialize.Message.serialize_parse_roundtrip") (uses := "wire_calls")
Let $`m` be a message with $`m.\mathit{epoch} \neq 0` and $`m.\mathit{payload} \neq`
`Ct1Ack(false)`, and let $`i` be a 32-bit index. Then there are a byte string $`b` and a
preamble $`p` such that:

* $`\mathit{serialize}(m, i)` returns $`b`.
* $`\mathit{preamble}(b) = \mathit{Ok}(p)`, with $`p.\mathit{version} = 1`,
  $`p.\mathit{epoch} = m.\mathit{epoch}` and $`p.\mathit{index} = i`.
* $`\mathit{deserialize}(p.\mathit{epoch}, p.\mathit{remaining}) = \mathit{Ok}(m)`.
:::

:::defTitle "not_injective" "Collisions of the wire format"
:::

:::theorem "not_injective" (lean := "spqr.v1.chunked.states.serialize.Message.serialize_parse_not_injective, spqr.v1.chunked.states.serialize.Message.serialize_spec") (uses := "wire_calls")
Let $`b_1` = `01 01 00 00`, $`b_2` = `01 81 00 00 00` and $`b_3` = `01 01 00 00 00`. Let $`p`
and $`p_3` be the preambles with version $`1`, epoch $`1`, index $`0`, and $`\mathit{remaining}`
equal to `00` and `00 00`. These are the three collisions of {figRef "wire-collisions"}[]:

* For every index $`i`, $`\mathit{serialize}((1, \mathtt{Ct1Ack}(\mathit{false})), i) =
  \mathit{serialize}((1, \mathtt{Ct1Ack}(\mathit{true})), i)`. `Message.serialize_spec` gives
  the bytes: $`\mathit{serialize}` always returns `01`, the epoch and $`i` as varints, the tag of
  the payload and its chunk, if any.
* $`b_1 \neq b_2`, $`\mathit{preamble}(b_1) = \mathit{preamble}(b_2) = \mathit{Ok}(p)` and
  $`\mathit{deserialize}(1, p.\mathit{remaining}) = \mathit{Ok}((1, \mathtt{None}))`.
* $`b_1 \neq b_3`, $`\mathit{preamble}(b_3) = \mathit{Ok}(p_3)` and
  $`\mathit{deserialize}(1, p_3.\mathit{remaining}) = \mathit{Ok}((1, \mathtt{None}))`.

Thus, $`\mathit{serialize}` is not injective, and $`\mathit{preamble}` is not injective on the
byte strings that it parses.
:::

:::defTitle "recv_eq_of_parse_eq" "Equal parses give equal receives"
:::

:::theorem "recv_eq_of_parse_eq" (lean := "spqr.recv_eq_of_parse_eq") (uses := "wire_calls")
Let $`b_1` and $`b_2` be byte strings with $`\mathit{preamble}(b_1) = \mathit{Ok}(p_1)` and
$`\mathit{preamble}(b_2) = \mathit{Ok}(p_2)`. Assume:

* $`p_1` and $`p_2` have the same version, the same epoch $`e` and the same index.
* $`\mathit{deserialize}(e, p_1.\mathit{remaining}) = \mathit{deserialize}(e, p_2.\mathit{remaining})`:
  the same message, the same error, or a panic in both.

Then $`\mathit{recvBytes}(\sigma, b_1) = \mathit{recvBytes}(\sigma, b_2)` for every serialized
state $`\sigma`.
:::

:::defTitle "recv_on_witnesses" "Receive on the collisions"
:::

:::theorem "recv_on_witnesses" (lean := "spqr.recv_on_witnesses_eq") (uses := "recv_eq_of_parse_eq, not_injective")
Let $`b_1`, $`b_2` and $`b_3` be as in {uses "not_injective"}[]. Then for every serialized
state $`\sigma`:

* $`\mathit{recvBytes}(\sigma, b_1) = \mathit{recvBytes}(\sigma, b_2)`.
* $`\mathit{recvBytes}(\sigma, b_1) = \mathit{recvBytes}(\sigma, b_3)`.
:::

:::leanSources
:::
