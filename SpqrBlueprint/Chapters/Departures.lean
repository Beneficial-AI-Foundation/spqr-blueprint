import Verso
import VersoManual
import VersoBlueprint
import SpqrBlueprint.Diagram

open Verso.Genre
open Verso.Genre.Manual
open Informal
open SpqrBlueprint

#doc (Manual) "Departures from the spec" =>

The SPQR code departs from ML-KEM Braid in seven places. The verification project gives each
one a name, and the other chapters refer to them by these names. This chapter is the one place
that describes them. The Lean files use the same names for `future-epoch-error`,
`ct1ack-accepted` and `late-ek-chunk`. For each departure, the project decided that the
properties follow the code. These decisions are provisional until Signal rules on them. Each
entry below also says which theorems on these pages involve the departure. The chapter "How a
party reacts to a message" is called chapter 4 below, and the chapter "Every step of the code
is a step of the spec" is called chapter 6.

* `kdf-auth-salt`. [`Authenticator::update`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/authenticator.rs#L44-L54) derives the next root key and MAC key with
  HKDF, with a salt of 32 zero bytes and the input key material `root_key ‖ update_key`.
  `KDF_AUTH` in §2.2 (p. 7) uses the salt `root_key` and the input key material `update_key`.
  So the code derives other keys than the spec. Theorems: the abstract Braid machine of chapter 6 uses the
  code's `KDF_AUTH`, so its theorems take this departure as given. No theorem compares it with
  the spec.
* `future-epoch-error`. A message from a later epoch gives the error `EpochOutOfRange` in every arm of
  [`recv`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states.rs#L275-L533), where §2.5 ignores it. The exception is (13): in `Ct2Sampled`, a
  message from the next epoch moves to `KeysUnsampled`. Theorems: `recv_of_gt` in chapter 4 states
  the error. The abstract Braid machine of chapter 6 follows the code here.
* `ct1ack-accepted`. In `EkSentCt1Received` the code [sends `Ct1Ack`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states.rs#L175-L186), the red loop in
  {figRef "state-machine"}[], where §2.5 sends `None` (p. 15). In `EkReceivedCt1Sampled` the
  code [accepts `Ct1Ack`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states.rs#L465-L468) and moves to `Ct2Sampled`, as on (12). §2.3 defines
  the type `Ct1Ack`, but no transition of §2.5 sends or reads it. Theorems: chapter 4 covers the
  receive side. The abstract Braid machine of chapter 6 follows the code on both sides. The effect is described
  after this list.
* `late-ek-chunk`. In `Ct1Acknowledged` the code [also accepts `Ek` chunks](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states.rs#L485-L493), not only
  `EkCt1Ack` chunks. A [comment in the code](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/v1/chunked/states.rs#L486-L489) gives the reason: messages can
  arrive out of order. When the key is complete and `hek` matches, the party moves to
  `Ct2Sampled`, as in (11). Theorems: chapter 4 covers this step, and the abstract Braid machine of chapter 6
  follows the code here. The effect is described after this list.
* `mac-failure-no-abort`. If a MAC check fails, §2.4 (p. 9) says that the parties should not go on with the
  session and should negotiate a new one. The code
  [returns the error `MacVerifyFailed`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/lib.rs#L144-L148) and does not end the
  session. The caller keeps its previous state and can call again. Theorems: chapter 6 shows
  that `States::recv` returns an error, and does not panic, where the Lean model of §2.5
  rejects a message, for example on a failed MAC check. No theorem covers what the caller does
  after the error.
* `protocol-info-no-mac`. §2.2 (p. 7) defines `PROTOCOL_INFO` as a protocol identifier, a name of the KEM and a
  name of the MAC, joined with `_`, for example `MyProtocol_MLKEM768_SHA-256`. The code uses
  [`Signal_PQCKA_V1_MLKEM768`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/authenticator.rs#L47), which names no MAC. `PROTOCOL_INFO` goes into the key
  derivations of §2.2 and the MAC inputs of §2.4, so the code derives other keys and MACs than
  a party that includes a MAC name. Theorems: as for `kdf-auth-salt`, the abstract Braid machine of chapter 6
  uses the code's `PROTOCOL_INFO`, and no theorem compares it with the spec.
* `hek-byte-order`. §1.2.1 (p. 5) defines `hek` as the SHA3-256 hash of `ek_seed ‖ ek_vector`,
  and §2.5 (pp. 19 and 22) checks a received `ek_vector` against it. The code does this check in
  [`ek_matches_header`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/incremental_mlkem768.rs#L28-L30),
  which calls the libcrux function `validate_pk_bytes`. This function hashes
  `ek_vector ‖ ek_seed`, which is the encapsulation key of FIPS 203 in its own byte order. It
  also checks the input lengths, and that `ek_vector` is a canonical encoding (FIPS 203 §7.2).
  The spec asks for neither check. The spec text can mean the hash of FIPS 203 and give the
  order loosely, so this departure can be a matter of notation. This name is new on these pages,
  and the team has not agreed on it yet. Theorems: chapters 4 and 6 use the code's check, and no
  theorem compares it with the spec.

One more difference is not counted as a departure, because the code follows §1.1 there. The
caller gets a receiving epoch for each message.
[`src/lib.rs` uses `msg.epoch - 1`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/dd8e6b9c8295e27e28aec68ea05c03a8719e45b9/src/lib.rs#L462),
which is the sending epoch of the other party, as §1.1 requires. The pseudocode of §2.5 returns
`state.epoch - 1`. The two differ only for a message from an earlier epoch. No theorem on these
pages covers the receiving epoch.

The Lean files also reason about the effect of `ct1ack-accepted` and `late-ek-chunk`. This
reasoning reads the code and is not proved. It uses a normal run: both parties start from
`init_a` and `init_b`, each call of a party gets the state that its previous successful call
returned, and every message comes from the other party's `send` in the same session, possibly
out of order.

In a normal run, the `ct1ack-accepted` arm in `EkReceivedCt1Sampled` is never reached. The peer
sends `Ct1Ack` only after it gets a `Ct2` chunk, only `Ct2Sampled` sends one, and no transition
leads from `Ct2Sampled` back to `EkReceivedCt1Sampled` in the same epoch. A forged message or a
reused older state can reach it.

In a normal run, an `Ek` chunk that arrives in `Ct1Acknowledged` (`late-ek-chunk`) is late. If it
has an index that the decoder lacks, the code can complete the key with fewer `EkCt1Ack` chunks
than §2.5 needs.

The secure-messaging blueprint finds `future-epoch-error`, `ct1ack-accepted` and `late-ek-chunk`
independently. Its file
[`Correspondence.lean`](https://github.com/beneficial-ai-foundation/secure-messaging/blob/4831a16a92bf37f472c71c900cdeadc811e50c66/SecureMessaging/SCKA/SPQR/Correspondence.lean) compares its Lean model of §2.5 with a Lean model of the Rust code
at revision `f2589fe`, written by hand. It lists these three departures among the places where
the two models differ. At `f2589fe`, `states.rs` differs from `dd8e6b9` only in the format of
one log message.
