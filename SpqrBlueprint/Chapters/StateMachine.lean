import Verso
import VersoManual
import VersoBlueprint
import SpqrBlueprint.Diagram
import SpqrBlueprint.LeanSource
import SrcTranslated.Types
import Spqr.Specs.Braid.StateMachine.EpochDispatch
import Spqr.Specs.Braid.StateMachine.ConstRng

open Verso.Genre
open Verso.Genre.Manual
open Informal
open SpqrBlueprint

#doc (Manual) "The state machine" =>

Two parties, Alice and Bob, agree on a new shared key in each epoch. An epoch is one round of
key agreement, numbered from 1. In each epoch one party makes a new ML-KEM key pair and sends
the encapsulation key. The other party encapsulates against that key and sends back the
ciphertext in two parts, `ct1` and `ct2`. Both parties then hold a key for the epoch. In the
next epoch the parties swap roles.

The protocol is built for limited bandwidth (§3.1), so the header, the encapsulation key and
the ciphertexts travel in chunks of an erasure code (§1.3). A receiver collects chunks in a
decoder until it has the whole value. "Complete" below means that a chunk completes the
decoder. See also
[`ErasureCode`](https://beneficial-ai-foundation.github.io/secure-messaging/Erasure-Codes/Erasure-Code-Definitions/#ErasureCode) in the
secure-messaging blueprint.

The state of a party has two parts. The control state is one of eleven names, the eleven boxes
in {figRef "state-machine"}[]. The data are the values that the party holds: the epoch, the
authenticator, the keys and values that the party has so far, and the encoders and decoders for
the chunks. A machine of this kind is an extended finite-state machine: its transitions go
between control states, and each one can test and change the data. Its transitions are also
in the style of a Mealy machine: each one reads an input and gives an output.

{figRef "state-machine"}[] follows Fig. 1 of ML-KEM Braid §2.5 (p. 10). Each arrow is a call
that succeeds, labeled "input / output". A send call has no input and outputs a message. A
receive call has a message as input and can output a key. The numbered arrows are the thirteen
transitions of the spec, which change the control state. Fig. 1 draws only these. The self-loops
keep the control state, and they send a message or put a chunk into a decoder. The left half,
`send_ek`, is the side that makes the key pair and sends the encapsulation key. The right half,
`send_ct`, is the side that encapsulates and sends the ciphertext.

The secure-messaging blueprint has Lean models of the same eleven control states:
[`Braid.State`](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/ML-KEM-Braid/#Braid___State)
for the spec and
[`SPQR.Chunked.PartyState`](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/SPQR/#SPQR___Chunked___PartyState)
for a model of the code. No theorem connects either model to the code. Its
[message diagram](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/ML-KEM-Braid/#braid-exchange-chart)
shows one epoch for both parties side by side: the data that each state holds, the messages
between the parties, and where `KEM.KeyGen`, `KEM.Encaps1`, `KEM.Encaps2` and `KEM.Decaps` run.
It numbers the states 1 to 10, not the transitions. These pages use the transition numbers of
§2.5.

:::svgDiagram "overview.svg" (wide := true) (label := "state-machine") (caption := "The state machine of one party, after Fig. 1 of ML-KEM Braid §2.5, with the self-loops added.")
:::

The arrows show the following:

* Blue dashed arrows are send calls. The label gives the type of the message sent (definition
  "messages" below).
* A party makes an encoder for each value that it sends, and keeps the encoder in its data
  (§2.2, p. 7). Each send call that sends a chunk of the value takes the next chunk from this
  encoder. The encoder counts the chunks that it gave out, so it gives chunk 0, then chunk 1,
  and so on. The index of a chunk is this count modulo $`2^{16}`.
* The send call (1) also makes the ML-KEM key pair of the epoch, with `KEM.KeyGen` (p. 11).
  The party keeps the decapsulation key `dk` in its data, to decapsulate the ciphertext later.
  It sends the encapsulation key as two values: first the header, which is `ek_seed` and the
  hash `hek` with a MAC, and then `ek_vector`.
* The send call (7) also does the first step of the encapsulation, `KEM.Encaps1` (§1.2, p. 4
  and p. 17). This step needs only the header, not `ek_vector`. It gives `ct1`, the shared
  secret and an encapsulation secret. The shared secret, after a key derivation, is the key of
  the epoch, so (7) outputs a key. The party keeps the encapsulation secret. It computes `ct2`
  with `KEM.Encaps2` when it has all of `ek_vector` and the other party has acknowledged all of
  `ct1`.
* The SPQR code, `src/v1/chunked/states.rs` at `dd8e6b9`, sends the same types as §2.5, with
  one exception, in red. In `EkSentCt1Received` the code
  [sends `Ct1Ack`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states.rs#L175-L186),
  where §2.5 sends `None` (p. 15). This is part of the departure `ct1ack-accepted`, from the
  chapter "Departures from the spec".
* Black arrows are receive calls. Except for (13), each one needs a message from the state's
  own epoch. The label gives the type of the message received and the condition on it. On a
  self-loop, the chunk goes into the decoder and does not complete it.
* `VfyHdr` and `VfyCt` mean that the MAC on the header or on the ciphertext verifies (§2.4).
  See also
  [`RatchetedAuthenticator`](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/Ratcheted-Authenticator/#RatchetedAuthenticator)
  in the secure-messaging blueprint.
  "hek matches" means that the SHA3-256 hash of `ek_seed` and the received `ek_vector` equals
  `hek`, the hash that the header carries.
* Amber arrows output a key. There are two: (5) on the side that sent the encapsulation key,
  and (7) on the side that encapsulates.
* Transitions (5) and (13) move to the next epoch, and there the party moves to the other half.

A message that no arrow accepts leaves the whole state unchanged, and the figure does not draw
these steps. If a check fails, the spec stops with an error.

Alice starts in `KeysUnsampled` and Bob in `NoHeaderReceived`, both at epoch 1 (§2.6).

:::defTitle "states" "Code states"
:::

::::definition "states" (lean := "spqr.v1.chunked.states.States, spqr.v1.chunked.states.SpecState, spqr.v1.chunked.states.States.name, spqr.v1.chunked.states.States.epochOf")
Let $`C` be the set of the eleven control states below. A state is a pair $`s = (c, d)` of a
control state $`c \in C` and data $`d \in D_c`, where $`D_c` is the type of the data that $`c`
holds. This is the type `States` of
[`src/v1/chunked/states.rs`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states.rs#L16-L29).
In Lean, $`C` is the type `SpecState`, and $`\mathit{name}(s) = c` is `States.name`. The set $`C`
has these elements, five on the side `send_ek` and six on the side `send_ct`:

:::table +header (align := left)
*
  * `send_ek`
  * `send_ct`
*
  * `KeysUnsampled`
  * `NoHeaderReceived`
*
  * `KeysSampled`
  * `HeaderReceived`
*
  * `HeaderSent`
  * `Ct1Sampled`
*
  * `Ct1Received`
  * `EkReceivedCt1Sampled`
*
  * `EkSentCt1Received`
  * `Ct1Acknowledged`
*
  *  
  * `Ct2Sampled`
:::

For a field $`f` of the data $`d`, $`s.f` denotes $`d.f`. Every $`d` has a field `uc`, the state
of the unchunked layer (`src/v1/unchunked/`), which holds the epoch `epoch`, a 64-bit unsigned
integer, the authenticator `auth`, and the byte values among `dk`, `ek`, `hdr`, `es` and `ct1`.
For $`v \in \{\mathtt{hdr}, \mathtt{ek}, \mathtt{ct1}, \mathtt{ct2}\}`, $`d` can also have an
encoder `sending_`$`v` and a decoder `receiving_`$`v` for the chunks of $`v`. In Lean,
$`s.\mathtt{uc}.\mathtt{epoch}` is `States.epochOf s`.
For a decoder $`\mathit{dec}`, $`\mathit{pts}(\mathit{dec})` is its field `pts_needed`: the
length of the value that $`\mathit{dec}` decodes, in 2-byte points of the erasure code. This
value has $`2 \cdot \mathit{pts}(\mathit{dec})` bytes. For a byte vector, byte slice or list $`x`, $`|x|` is its
length. For a byte vector or byte slice $`x` (`Vec<u8>` or `&[u8]`), $`\mathit{bytes}(x)` is the
list of its bytes.
::::

:::defTitle "messages" "Messages"
:::

:::definition "messages" (lean := "spqr.v1.chunked.states.Message, spqr.v1.chunked.states.MessagePayload")
A message is a pair $`m = (e, p)` of an epoch $`e`, a 64-bit unsigned integer, and a payload
$`p`. We write $`m.\mathit{epoch} = e` and $`m.\mathit{payload} = p`.
This is the type [`Message`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states.rs#L41-L44). A payload is a value of the type
[`MessagePayload`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states.rs#L31-L39), which has seven variants. A chunk below is a
16-bit index and 32 bytes of data. The header with its MAC has 96 bytes, `ek_vector` has 1152
bytes, `ct1` has 960 bytes, and `ct2` with its MAC has 160 bytes. So a receiver needs at least
3, 36, 30 and 5 chunks to decode them.

* `None` holds nothing.
* `Hdr(c)`: $`c` is a chunk of the header with its MAC.
* `Ek(c)`: $`c` is a chunk of the encapsulation key `ek_vector`.
* `EkCt1Ack(c)`: $`c` is a chunk of `ek_vector`. The message also says that its sender has all
  of `ct1`.
* `Ct1Ack(b)`: $`b` is a flag. If $`b` is `true`, the message says that its sender has all of
  `ct1`. The code always sends it with $`b` equal to `true`.
* `Ct1(c)`: $`c` is a chunk of `ct1`, the first part of the ciphertext.
* `Ct2(c)`: $`c` is a chunk of `ct2`, the second part of the ciphertext, with its MAC.
:::

:::defTitle "calls" "Results of send and recv"
:::

:::definition "calls" (lean := "spqr.v1.chunked.states.States.send, spqr.v1.chunked.states.States.recv, spqr.v1.chunked.states.sendLen") (uses := "states, messages")
For a state $`s` and a message $`m`, $`\mathit{recv}(s, m)` is the result of `States::recv` on
$`s` and $`m`. For a state $`s` and a random number generator $`\rho`, $`\mathit{send}(s, \rho)`
is the result of `States::send` on $`s` and $`\rho`. A successful call returns the next state
$`s'` and an optional key $`k`, and `send` also returns a message $`m'`. A failed call returns
an error $`e`. `send` returns, in both cases, the generator $`\rho'` after the call. Then
$$`\mathit{recv}(s, m) = \begin{cases} \mathit{Ok}(s', k) & \text{if the call returns } \mathtt{Ok}, \\ \mathit{Err}(e) & \text{if it returns } \mathtt{Err}, \\ \mathit{panic} & \text{otherwise,} \end{cases}`
$$`\mathit{send}(s, \rho) = \begin{cases} (\mathit{Ok}(m', s', k), \rho') & \text{if the call returns } \mathtt{Ok}, \\ (\mathit{Err}(e), \rho') & \text{if it returns } \mathtt{Err}, \\ \mathit{panic} & \text{otherwise.} \end{cases}`
A call returns no value if it fails, for example at an integer overflow or an out-of-bounds
index, or if it does not terminate. We then say that it panics.

`States::send` on $`s` asks the generator, with `fill_bytes`, for $`\mathit{sendLen}(s)` bytes:
$$`\mathit{sendLen}(s) = \begin{cases} 64 & \text{if } \mathit{name}(s) = \mathtt{KeysUnsampled}, \\ 32 & \text{if } \mathit{name}(s) = \mathtt{HeaderReceived}, \\ 0 & \text{otherwise.} \end{cases}`
These are the send calls (1) and (7) of {figRef "state-machine"}[], which make the key pair and
start the encapsulation. In the other states, `States::send` does not call `fill_bytes`.
:::

:::leanSources
:::
