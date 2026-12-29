# Verification record

*Subsystems of Random Steiner Triple Systems*, James Kurz, Independent Researcher. 29 December 2026.

`./verify_all.sh` exits 0 with all seven steps passing (macOS, Lean 4.37.0, Mathlib v4.37.0, two threads).

| Step | Result |
| --- | --- |
| Python checks of constants and small cases | 11 of 11 gates pass under `python3.12 -W error` |
| Source scan | 14 Lean files, 7,577 lines; no `sorry` outside the specification file; no `native_decide`, `axiom`, `admit` or `unsafe` |
| Build | `lake build --wfail` completes 18,843 jobs; the specification file builds with its 7 intended open proofs |
| Axioms | 17 of 17 checks give only `propext`, `Classical.choice`, `Quot.sound` |
| Statement comparison | 7 of 7 theorems match the specification; the negative control is rejected |
| Kernel replay | `leanchecker` passes on `StsSubsystemsSolution`, `StsSubsystems` and `StsSubsystemsAudit` |
| Paper | 18 pages, no warnings, no overfull boxes |

**Scope.** Theorem 1(1)–(5), except for the total variation bound in (2), Theorem 2 in discrete form, and Lemma 3 are verified in Lean 4 relative to the pinned `StsV4` (`61e15263`) and `TdHost` (`ae41e1fe`) libraries. Section 6 of the paper is proved on paper only. The work has not been peer reviewed.
