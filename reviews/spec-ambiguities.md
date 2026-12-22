# Ambiguities in the ML-KEM Braid spec

This note lists places where ML-KEM Braid Rev. 1 (last updated 2025-09-26,
`../SparsePostQuantumRatchet-verify/docs/mlkembraid.pdf`) contradicts itself or says nothing.
For each item it gives the reading of two Lean models and the behavior of the code:

* SM: the model of §2.5 in the secure-messaging blueprint,
  `SecureMessaging/SCKA/MLKEMBraid/Basic.lean` at commit `4831a16`.
* Code: SPQR at `dd8e6b9`.

The items come from a line-by-line comparison of SM with §2.3 to §2.6. SM agrees with §2.5 on
the eleven states, the thirteen transitions, their guards, the send messages and the epoch
values. This note does not list the differences that are only abstraction:

* one `header` value in place of `ek_seed` and `hek`
* an abstract `validPK` in place of the SHA3-256 check of `hek`
* typed payloads in place of byte slicing
* natural numbers in place of 64-bit epochs
* an error value in place of `FAIL`

The D labels are those of the property list, `docs/spqr-properties.md` in the SPQR checkout.

## 1. The receiving epoch of a late message

§1.1 (Epoch agreement): `Receive(msg)` must return the `sending_epoch` that the other party
got from the `Send()` call that made `msg`. Every send in §2.5 sets `msg.epoch = state.epoch`
and `sending_epoch = state.epoch - 1`, so this value is `msg.epoch - 1`.

§2.5: every `Receive` returns `state.epoch - 1`. For (13), the spec computes it after the move,
which gives `msg.epoch - 1`. For a message from an earlier epoch, `state.epoch - 1` is larger
than `msg.epoch - 1`, so §2.5 breaks the rule of §1.1.

* SM: `MLKEMBraid.receive` follows §2.5. Its SCKA adapter `recvSCKA` reports `msg.epoch - 1`,
  and a comment there gives §1.1 as the reason.
* Code: `States::recv` returns no receiving epoch. `src/lib.rs` uses `msg.epoch - 1` for the
  epoch of the message key (`msg_key_epoch`). This follows §1.1.

A caller that follows §2.5 literally uses the wrong message key for a late message. No D label
covers this item.

## 2. The fields of `KeysSampled`

The field list of `KeysSampled` (§2.5) gives `dk`, `ek_vector` and `header_encoder`. The call
in transition (1) builds `KeysSampled` with seven arguments, which add `ek_seed` and `hek`. No
later state reads these two values from `KeysSampled`.

* SM: follows the field list.
* Code: follows the field list. `KeysSampled` holds `dk`, the 1152-byte `ek` vector and the
  header encoder.

## 3. The order of the fields of `Ct1Acknowledged`

The field list gives `ek_seed, hek, encaps_secret, ct1, ek_decoder`. The call in transition (8)
gives `encaps_secret, ek_seed, hek, ct1, ek_decoder`. This is only a matter of presentation.

## 4. Malformed messages

§2.3: if the type is not `None` or `Ct1Ack`, the message has `data`. §2.5 does not say
what happens to a message that breaks this rule. For example, a `Ct1` message without data
makes `add_chunk(msg.data)` undefined.

* SM: ignores such a message (`Message.wellFormed`). The guard also applies to (13), which
  §2.5 takes for any message from epoch `e + 1`, whatever its type.
* Code: a message without the chunk that its type needs cannot be built.
  `Message::deserialize` returns `MsgDecode`. Extra bytes after the payload are allowed and
  ignored, so a `None` message with data is read as `None`.

## 5. A complete decoder that returns no message

§2.2 gives the decoder two calls: `has_message()` and `message()`. If `message()` cannot
rebuild the message, it returns Null. The pseudocode calls `message()` after `has_message()`
is true and does not handle Null.

* SM: one call, `decodedPayload`. No payload means that the state does not change.
* Code: one call, `decoded_message()`, which returns an `Option`.

## 6. The arguments of `Authenticator.Init`

§2.4 defines `Authenticator.Init(auth_state, epoch, key)`. §2.6 calls
`Authenticator.Init(epoch, shared_secret)`.

* SM: abstract, `auth.init ik 1`.

## 7. `Ct1Ack` is defined but not used

§2.3 defines the message type `Ct1Ack`. No transition in §2.5 sends or reads it.

* SM: defines the type and uses it nowhere.
* Code: sends `Ct1Ack(true)` from `EkSentCt1Received` and accepts it in
  `EkReceivedCt1Sampled`. This is D3.
