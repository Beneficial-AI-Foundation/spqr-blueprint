import Verso
import VersoManual
import VersoBlueprint
import SpqrBlueprint.Diagram
import SpqrBlueprint.LeanSource
import Spqr.Specs.Braid.Scka.EpochUniqueness

open Verso.Genre
open Verso.Genre.Manual
open Informal
open SpqrBlueprint

#doc (Manual) "One key per epoch" =>

ML-KEM Braid is a sparse continuous key agreement (SCKA) protocol. Such a protocol outputs a
numbered sequence of keys, and the number of a key is its epoch (§1.1). "Sparse" means that a
new key does not come at every round trip, because the large post-quantum messages travel in
pieces. §1.1 says that the
epochs must be strictly ordered without gaps, so that the keys are used correctly. One of the
properties that §1.1 lists is that each party outputs at most one key per epoch.

{figRef "epochs-run"}[] shows one possible run of each party, using the states and transition
numbers of {figRef "state-machine"}[]. Keys appear only on the amber transitions (5) and (7). In the code, these are
[the `HeaderReceived` arm of `send`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states.rs#L203-L220) and
[the completing `Ct2` chunk in `EkSentCt1Received`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states.rs#L361-L370). For each state,
`keyFloor` is the epoch that the next key from the state would carry. It is computed from the
control state and the epoch, not stored. A key moves `keyFloor` up by one, and no other step changes
it.

:::svgDiagram "epochs-run.svg" (width := "32em") (label := "epochs-run") (caption := "One possible run of each party, with the epoch e and keyFloor of each state.")
:::

The theorems are about one party and one unbroken run. They do not say that Alice's key of
epoch 1 equals Bob's. They do not cover a state that is saved and restored between calls, a
party that goes back to an older saved state, or the message keys that the library derives
from these keys. The chapter "Reachable states and a step-wise converse of refinement" shows that a state
reached from `init_a` or `init_b` on a key $`k` with $`|k| + 32 \le 2^{w} - 1`, where $`w` is
the number of bits of `usize`, comes back unchanged from the conversion to a protobuf message
and back, but not from the encoding of that message as bytes.

The theorems are also only about calls that succeed. They do not show that a step that emits a
key can succeed. SPQR proves elsewhere when encapsulation and decapsulation succeed
(`encaps1_spec`, `decaps_spec`), but the proofs of this chapter do not use these results, and
the HMAC of libcrux is opaque. Thus, a party whose key steps always fail also satisfies the
theorems. But if (5) or (7)
succeeds, it emits its key.

:::defTitle "run" "Steps and runs"
:::

:::definition "run" (lean := "spqr.v1.chunked.states.Step, spqr.v1.chunked.states.Run")
A key $`k` is a value of the type `EpochSecret` and carries an epoch $`\mathit{epoch}(k)`, a
64-bit unsigned integer. For states $`s` and $`s'` ({uses "states"}[]) and an optional key
$`k`, $`\mathit{Step}(s, s', k)` holds if one of these holds ({uses "calls"}[]):

* $`\mathit{send}(s, \rho) = (\mathit{Ok}(m, s', k), \rho')` for some random number generators
  $`\rho` and $`\rho'` and some message $`m`.
* $`\mathit{recv}(s, m) = \mathit{Ok}(s', k)` for some message $`m`.

$`\mathit{Run}(s, s', \mathit{ks})`, for a list $`\mathit{ks}` of keys, is the smallest relation
with these two rules:

* $`\mathit{Run}(s, s, [])` for every state $`s`.
* If $`\mathit{Step}(s, s_1, k)` and $`\mathit{Run}(s_1, s_2, \mathit{ks})`, then
  $`\mathit{Run}(s, s_2, k' :: \mathit{ks})` if $`k = \mathit{some}(k')`, and
  $`\mathit{Run}(s, s_2, \mathit{ks})` if $`k = \mathit{none}`. Here $`k' :: \mathit{ks}` is the
  list $`\mathit{ks}` with $`k'` added in front.
:::

:::defTitle "key_floor" "Key floor"
:::

:::definition "key_floor" (lean := "spqr.v1.chunked.states.keyFloor") (uses := "states")
Let $`C_{+} = \{\mathtt{Ct1Sampled},\allowbreak \mathtt{EkReceivedCt1Sampled},\allowbreak \mathtt{Ct1Acknowledged},\allowbreak \mathtt{Ct2Sampled}\} \subseteq C`.
For a state $`s = (c, d)`, we define $`\mathit{keyFloor}(s) \in \mathbb{N}` by
$$`\mathit{keyFloor}(s) = \begin{cases} s.\mathtt{uc}.\mathtt{epoch} + 1 & \text{if } c \in C_{+}, \\ s.\mathtt{uc}.\mathtt{epoch} & \text{otherwise.} \end{cases}`
Here $`s.\mathtt{uc}.\mathtt{epoch}` is read as its value in $`\mathbb{N}`, so the sum does not overflow.
:::

:::defTitle "epochs_consecutive" "Consecutive key epochs"
:::

:::lemma_ "epochs_consecutive" (lean := "spqr.v1.chunked.states.epochs_consecutive") (uses := "run, key_floor")
Let $`s` and $`s'` be states and $`k_1, \dots, k_n` keys with
$`\mathit{Run}(s, s', [k_1, \dots, k_n])`. Then:

* The keys carry the consecutive epochs $`\mathit{keyFloor}(s), \mathit{keyFloor}(s) + 1, \dots, \mathit{keyFloor}(s) + n - 1`,
  in order: $`\mathit{epoch}(k_i) = \mathit{keyFloor}(s) + i - 1`.
* $`\mathit{keyFloor}(s') = \mathit{keyFloor}(s) + n`.

Epochs are compared as natural numbers, so the sums do not overflow.
:::

:::defTitle "epochs_nodup" "Distinct key epochs"
:::

:::theorem "epochs_nodup" (lean := "spqr.v1.chunked.states.epochs_nodup") (uses := "run, epochs_consecutive")
Let $`s` and $`s'` be states and $`k_1, \dots, k_n` keys. If
$`\mathit{Run}(s, s', [k_1, \dots, k_n])`, then no two of these keys carry the same epoch:
$`\mathit{epoch}(k_i) \neq \mathit{epoch}(k_j)` for all $`i \neq j`.
:::

:::leanSources
:::
