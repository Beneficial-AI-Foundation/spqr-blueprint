# Spec accuracy review, round 1

Codex (through `/codex-critique`) checked the four chapters and the four diagrams against
ML-KEM Braid (`../SparsePostQuantumRatchet-verify/docs/mlkembraid.pdf`) and against the Lean
source. This file records what changed and what did not change. It is the input for round 2.

Codex found these parts correct:

* the eleven state names, the thirteen transitions and their numbers
* the section and page references
* the send, receive, key and epoch marks
* every label in `epochs-run.dot` and the four cases in `recv-guards.dot`
* the departures D2, D3 and D4

## Findings that changed the docs

1. The sentence "A message that matches no arrow leaves the state unchanged" was false. A chunk
   that does not complete a decoder goes into the decoder, a failed check is an error, and the
   code rejects most later-epoch messages. `StateMachine.lean` and `EpochDispatch.lean` now say
   that the state name stays the same, and they name these cases.
2. The overview diagram left out guards. `overview.dot` now has "not complete" on (8), `VfyCt`
   on (5), `VfyHdr` on (6) and "hek matches" on (9), (10) and (11). `StateMachine.lean` now says
   that each arrow is a step that succeeds. It says that every receive arrow except (13) needs a
   message from the state's own epoch. It also says what `VfyHdr`, `VfyCt` and "hek matches"
   mean.
3. `specRecvEq` was called the receive table of §2.5 without a limit. Its conditions use the
   code's functions (`add_chunk` and `decoded_message`, `recv_ct2`, `verify_hdr`,
   `ek_matches_header`). The `spec_recv_eq` block and the comment in `recv-eq.dot` now say this.
   The block also says that the theorems do not prove that these functions compute the checks
   of the spec.
4. "Only (1) and (7) change the state" mixed up state names and state contents. The text now
   says "state name" and says that other send calls can move an encoder to its next chunk.
5. `keyFloor` was called a counter that each state carries. The text now says that it is
   computed from the state name and epoch.
6. "The theorems compare state names" was true only for `recv_of_eq_refines`. The sentence now
   names that theorem. `recv_of_lt` and `recv_of_eq_unexpected` give the exact state.
7. "The i-th key carries epoch keyFloor(s) + i" did not say that i counts from 0. The
   `epochs_consecutive` block and the comment in `epochs-run.dot` now list the epochs.
8. The (5) label in `recv-eq.dot` said "emits key, epoch + 1". It now says "key for e, moves to
   e + 1".
9. The `epochs_from_init` block claimed the result for Alice and for Bob but linked only
   `epochs_from_init_a`. There are now two blocks, `epochs_from_init_a` and
   `epochs_from_init_b`.

Also changed: the `svgDiagram` example in `README.md` no longer shows the old width of
`recv-eq.svg`.

## Findings that did not change the docs

1. "Proved against the code at `dd8e6b9`" (`Overview.lean`). Codex says the epoch dispatch
   proofs came in a later SPQR commit, `32298cb`. The sentence stays. The proofs are about
   the translated code of `dd8e6b9`, and Codex found that this code is the same in both commits.
2. The send-side difference. The code sends `Ct1Ack true` from `EkSentCt1Received`, where §2.5
   sends `None`. No chapter covers send behavior and no theorem in the Blueprint states it. If
   it is wanted, a Lean statement in SPQR comes first.
3. A note that `recv_of_eq_refines` does not prove termination. The block already starts with
   "If `States::recv` returns", and Codex agrees that this is accurate.
4. The label "(§2.5 plus D3, D4)" in `recv-guards.dot`. The figure label stays short. The limit
   from finding 3 is in the `spec_recv_eq` block of the same chapter.

## Questions for round 2

1. Is the new text accurate against §2.4 and §2.5, in particular "If a check fails, the spec
   stops with an error"? For a MAC failure, §2.4 says `FAIL`. For a failed `hek` comparison,
   §2.5 raises an error.
2. Is "Every send call that succeeds returns a message" true for the code and for the spec?
3. Does any sentence still describe a theorem as stronger than its Lean statement?
