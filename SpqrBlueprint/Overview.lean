import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import SpqrBlueprint.Chapters.StateMachine
import SpqrBlueprint.Chapters.Departures
import SpqrBlueprint.Chapters.EpochUniqueness
import SpqrBlueprint.Chapters.EpochDispatch
import SpqrBlueprint.Chapters.WireFormat
import SpqrBlueprint.Chapters.Refinement
import SpqrBlueprint.Chapters.Converse

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "SPQR state properties" =>

SPQR, the Sparse Post-Quantum Ratchet, is Signal's Rust implementation of
[ML-KEM Braid](https://signal.org/docs/specifications/mlkembraid/mlkembraid.pdf) (R. Schmidt,
Rev. 1, last updated 2025-09-26). ML-KEM Braid gives two parties a sequence of
shared keys, built on ML-KEM, a post-quantum key encapsulation mechanism. A higher-level
protocol, such as the Double Ratchet of secure messaging, can use these keys (§1). Section
numbers on these pages refer to the ML-KEM Braid spec.

The [secure-messaging blueprint](https://beneficial-ai-foundation.github.io/secure-messaging/) formalizes the spec and the primitives that it uses
in Lean. This blueprint links to the secure-messaging blueprint for background definitions.
The secure-messaging blueprint also proves correctness and security bounds for its own Lean
models of ML-KEM Braid and of SPQR, on its pages
[ML-KEM Braid](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/ML-KEM-Braid/)
and [SPQR](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/SPQR/).
This blueprint proves no security property. The
[SpqrBridge blueprint](https://beneficial-ai-foundation.github.io/spqr-sm-bridge/) transfers the
correctness bound for the SPQR model of secure-messaging to the Lean translation of the code.
It does not yet transfer the security bounds.

This Blueprint illustrates properties of the SPQR state machine that are proved in Lean
against the code at `dd8e6b9`. This commit of the verification project carries SPQR v1.6.0.
The Lean statements are about a Lean translation of the Rust code, which the tool Aeneas makes.
Aeneas reads the code with small patches applied. Each patch claims the same behavior, and a
review checks this claim, not a proof. The translation also checks each epoch addition for
overflow. Therefore, the results carry over to the Rust code only if it is built with overflow checks,
or if no epoch overflows.

The first chapter introduces the state machine. The second lists the seven places where the
code departs from the spec, each with a name. Chapters 3 to 6 start with a picture of one property,
then list the Lean statements, each linked to its Lean definition or theorem. Chapter 7 has no
picture. The fifth
chapter is about how a message is written as bytes and read back. The sixth chapter shows that,
with primitives that agree with the code, every finite sequence of successful calls of the code
from `init_a` or `init_b` is a run of a Lean model of the state machine of §2.5 and §2.6. This
model follows the code at three of the departures. On the states that the code reaches, the last
chapter shows the other direction, under conditions that it states: where the model takes a step,
the code succeeds, and where the model rejects a message, the code returns an error.

{include 0 SpqrBlueprint.Chapters.StateMachine}
{include 0 SpqrBlueprint.Chapters.Departures}
{include 0 SpqrBlueprint.Chapters.EpochUniqueness}
{include 0 SpqrBlueprint.Chapters.EpochDispatch}
{include 0 SpqrBlueprint.Chapters.WireFormat}
{include 0 SpqrBlueprint.Chapters.Refinement}
{include 0 SpqrBlueprint.Chapters.Converse}


{blueprint_graph}
{blueprint_summary}

