import Verso
import VersoManual
import VersoBlueprint
import SpqrBlueprint.Diagram

open Verso.Genre
open Verso.Genre.Manual
open Informal
open SpqrBlueprint

#doc (Manual) "Departures from the spec" =>
%%%
tag := "departures"
%%%

The SPQR code departs from ML-KEM Braid in seven places. Each departure has a name, and
chapters 4 and 6 refer to some of them by name. For each one, the verification project decided that
the properties follow the code. These decisions are provisional until Signal rules on them.

* `kdf-auth-salt`. `KDF_AUTH` in §2.2 (p. 7) uses the salt `root_key` and the input key
  material `update_key`. [`Authenticator::update`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/authenticator.rs#L44-L54) uses a salt
  of 32 zero bytes and the input key material `root_key ‖ update_key`. Therefore, the code derives
  other keys than the spec.
* `future-epoch-error`. §2.5 ignores a message from a later epoch.
  [`recv`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states.rs#L275-L533) returns the error `EpochOutOfRange` in every
  arm. The exception is (13): in `Ct2Sampled`, a message from the next epoch moves to
  `KeysUnsampled`.
* `ct1ack-accepted`. In `EkSentCt1Received`, §2.5 sends `None` (p. 15), but the code
  [sends `Ct1Ack`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states.rs#L175-L186), the red loop in
  {figRef "state-machine"}[]. In `EkReceivedCt1Sampled`, the code
  [accepts `Ct1Ack(true)`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states.rs#L465-L468) and moves to `Ct2Sampled`, as on
  (12). §2.3 defines the type `Ct1Ack`, but no transition of §2.5 sends or reads it.
  The project reads in the code, without a proof, that a normal run never reaches this arm. In
  a normal run, both parties start from `init_a` and `init_b`, each call gets the state of the
  party's last successful call, and every message comes from the other party in the same
  session. A forged message or a reused older state can reach the arm.
* `late-ek-chunk`. In `Ct1Acknowledged`, the code
  [also accepts `Ek` chunks](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states.rs#L485-L493), not only `EkCt1Ack` chunks.
  A [comment in the code](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states.rs#L486-L489) gives the reason: messages can
  arrive out of order. When the key is complete and passes `ek_matches_header`, the party moves to
  `Ct2Sampled`, as in (11).
  In a normal run, such a chunk is late. If it has an index that the decoder lacks, the code
  can complete the key with fewer `EkCt1Ack` chunks than §2.5 needs. This is also read from the
  code and is not proved.
* `mac-failure-no-abort`. If a MAC check fails, §2.4 (p. 9) says that the parties should not
  go on with the session and should negotiate a new one. The code
  [returns the error `MacVerifyFailed`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/lib.rs#L144-L148) and does not end the session.
  The caller keeps its previous state and can call again.
* `protocol-info-no-mac`. §2.2 (p. 7) builds `PROTOCOL_INFO` from a protocol identifier, a KEM
  name and a MAC name, for example `MyProtocol_MLKEM768_SHA-256`. The code uses
  [`Signal_PQCKA_V1_MLKEM768`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/authenticator.rs#L47), which names no MAC.
  `PROTOCOL_INFO` goes into the key derivations of §2.2 and the MAC inputs of §2.4, so the code
  derives other keys and MACs than a party that includes a MAC name.
* `hek-byte-order`. §1.2.1 (p. 5) defines `hek` as the SHA3-256 hash of `ek_seed ‖ ek_vector`,
  and §2.5 (pp. 19 and 22) checks a received `ek_vector` against it. The code's check,
  [`ek_matches_header`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/incremental_mlkem768.rs#L28-L30), calls the libcrux function
  `validate_pk_bytes`, which hashes `ek_vector ‖ ek_seed`. This is the encapsulation key of
  FIPS 203 in its own byte order. The function also checks the input lengths, and that
  `ek_vector` is a canonical encoding (FIPS 203 §7.2). The spec asks for neither check. The
  spec can mean the hash of FIPS 203 and give the order loosely, so this departure can be a
  matter of notation.

The theorems on these pages are about the code as written. At each departure they use the
code's behavior, and no theorem shows that a departure is harmless.

The receiving epoch is not a departure. On a version 1 message and a version 1 state,
`spqr::recv` uses the epoch [`msg.epoch - 1`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/lib.rs#L462) for the message key. This is the sending
epoch of the other party, as §1.1 requires of the receiving epoch. The pseudocode of §2.5
returns `state.epoch - 1` as the receiving epoch, which differs only for a message from an
earlier epoch. SPQR proves the use of `msg.epoch - 1` for a state that does not negotiate a
version, under readiness conditions on the state, the chain and the message (`recv_spec_equal_v1_no_negotiation`). No theorem
on these pages covers the receiving epoch.

The secure-messaging blueprint found `future-epoch-error`, `ct1ack-accepted` and `late-ek-chunk`
independently. Its file [`Correspondence.lean`](https://github.com/beneficial-ai-foundation/secure-messaging/blob/4831a16a92bf37f472c71c900cdeadc811e50c66/SecureMessaging/SCKA/SPQR/Correspondence.lean) compares its Lean model of §2.5 with a hand-written Lean model of
the code at a revision whose `states.rs` differs from `dd8e6b9` only in one log message. Its
[SPQR page](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/SPQR/)
gives the pseudocode of that model and marks in pink where it differs from its model of §2.5.
