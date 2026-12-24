# SPQR verification blueprint

SPQR, the Sparse Post-Quantum Ratchet, is Signal's Rust implementation of the ML-KEM Braid
protocol. The [SPQR verification project](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify)
proves properties of this code in Lean. This blueprint explains the main results in plain
words and diagrams, and links each result to its Lean proof.

Read it at <https://beneficial-ai-foundation.github.io/spqr-blueprint/>.

## Main results

All results are proved in Lean, with no `sorry`, at SPQR commit `42bcd44`.

1. The code refines a model of the spec. The project writes the state machine of the spec
   (§2.5 and §2.6) in Lean, changed to follow the code at three departures. If the model uses primitives that agree with the code, every finite sequence of
   successful calls of the code from `init_a` or `init_b` is a run of the model, with the same
   keys.
2. Take a state that the code can reach, with an epoch below the 64-bit maximum. Then
   `States::recv` does not panic on it. With primitives that agree with the code, the code
   succeeds where the model takes a step. Where the model rejects a message, the code returns
   an error.
3. One key per epoch. In one run of one party, the keys carry consecutive epochs, so no two keys
   carry the same epoch.
4. A message from an earlier epoch leaves the state unchanged. A message from a later epoch gives
   an error, where the spec ignores it. The exception is the move to the next epoch, (13). Take a message from the current epoch, and a call that
   does not panic. Then the next control state, and whether the call emits a key, follow §2.5,
   with two departures.
5. A message survives the trip to bytes and back, except a message with epoch 0 or with the
   payload `Ct1Ack(false)`. The code does not send these, unless an
   epoch overflows. Different byte strings can parse to
   the same message, and the blueprint gives three examples.

The blueprint also lists the seven places where the code departs from the spec. On each one, the
results follow the code. These decisions are provisional until Signal rules on them.

## Limitations

* The proofs are about a Lean translation of the Rust code, made by Aeneas from slightly patched
  code. A review, not a proof, checks the patches. If the Rust code is built without overflow
  checks and an epoch overflows, the results do not apply.
* The refinement and its step-wise converse are about one party. They do not show that the two parties
  get the same keys.
* The refinement takes the primitives as a parameter that agrees with the code. Nothing shows
  that the primitives form a correct KEM.
* The proofs assume an axiom for the HKDF of the code and a contract for the HMAC of libcrux.
* The library saves a state as a protobuf message, then as bytes. A result covers the first
  step, but no result covers the second.
* The diagrams are drawn by hand. Nothing checks them against the theorems.

## Maintainers

See [`maintaining.md`](maintaining.md) for the sources, the build, the SPQR pin and the content
rules.
