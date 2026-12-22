# Spec accuracy review, round 2

Codex (through `/codex-critique`) checked every sentence and every diagram label against
ML-KEM Braid, the Rust code and the Lean theorems. Each claim got its own evidence from the
PDF, the code and the theorems. A Lean name that contains "spec" did not count as evidence
about the PDF. Codex also compared every `Send` of §2.5 with the Rust `send`. It compared
every receive case (state, message type, epoch relation) of §2.5 with the code.

Inputs:

* `mlkembraid.pdf`, SHA-256 `c38a3ab844c7c583e7be15ff714b07792220cb662b5d1e9590e46aa5909a3ee6`,
  text from `pdftotext -layout`
* SPQR checkout at `05d4e3b`. Codex found no difference from `dd8e6b9` in the Rust code or in
  the Lean translation.

Codex found no wrong sentence. It found D2, D3 and D4 correct, and found no other difference
in how `recv` dispatches on message type and epoch.

## Findings that changed the docs

1. The send-side difference that round 1 left out. Round 1 said that no chapter covers send
   behavior, but `StateMachine.lean` describes send calls. In `EkSentCt1Received` the code
   sends `Ct1Ack(true)`, where §2.5 sends `None`. This is the sender side of D3. The send
   bullet of `StateMachine.lean` now says this. All other ten `Send` functions agree with the
   code in message type, epoch, state change and key.
2. "If no arrow out of the current state applies to a message, the state name stays the same"
   was true for §2.5 only. Under D3 and D4 the code changes the state name where no arrow of
   the overview applies. `StateMachine.lean` now says "In §2.5" and names D3 and D4.
3. "A chunk that does not complete a decoder goes into the decoder" was too wide. Only a chunk
   of the type that the state decodes goes into the decoder. Other chunks are ignored. Both
   `StateMachine.lean` and `EpochDispatch.lean` now say this.
4. "Proved in Lean against the code at `dd8e6b9`" did not say that the translation checks epoch
   additions for overflow. `EpochUniqueness.lean` in SPQR states this hypothesis.
   `Overview.lean` and the intro of `scripts/single_page.py` now give the two conditions
   under which the results hold for the Rust code: a build with overflow checks, or no epoch
   overflow (§3.8).
5. "Each linked to its theorem" was wrong for `Run`, `keyFloor`, `epochOf` and `specRecvEq`,
   which are definitions. `Overview.lean` now says "its Lean definition or theorem".

## Findings that did not change the docs

1. The authenticator key derivation. §2.2 defines `KDF_AUTH` with HKDF salt `root_key` and
   input key material `update_key`. The code (`src/authenticator.rs`, `update`) uses a zero
   salt and input key material `root_key || update_key`. So a MAC that is valid under §2.2
   is not always valid in the code. No page claims byte-level agreement. The `spec_recv_eq`
   block already says that the theorems do not prove that `verify_hdr` and `recv_ct2` compute
   the checks of the spec. `docs/spqr-properties.md` in SPQR records this difference as D1.
2. `PROTOCOL_INFO`. §2.2 asks for a protocol, KEM and MAC name. The code uses
   `Signal_PQCKA_V1_MLKEM768`, with no MAC name. SPQR records this as D6. No page states the
   value.
3. Session abandonment after a MAC failure. §2.4 says that the parties stop using the session.
   The code returns an error and the caller keeps the old serialized state. SPQR records this
   as D5. No page states anything about the session after an error.
4. The return values. §2.5 also returns `sending_epoch` and `receiving_epoch`. `States::send`
   and `States::recv` do not. No page uses these values.
5. The claim in `scripts/single_page.py` that PROP-30 is in draft PR #663 and not merged.
   Codex had no evidence for it. `gh pr view` shows that #663 is an open draft and that #574
   is merged, so the note is correct.
