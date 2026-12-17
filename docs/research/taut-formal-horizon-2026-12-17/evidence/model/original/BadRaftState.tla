---- MODULE BadRaftState ----
\* Generated from executable Taut `impl StateMachine for BadRaftState`
EXTENDS Integers, Sequences

VARIABLES v0, v1, v2, l0, l1

\* Executable Shared-MIR methods:
\*   fn step(self: Self, ev: BadRaftEv) -> Result[BadRaftState, BadRaftRej]

\* Note: Taut verifies `impl StateMachine` directly on Shared-MIR
\* (same MIR lowered to Cranelift JIT & LLVM AOT — zero model/code drift).
====
