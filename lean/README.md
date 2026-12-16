# Lean proofs: elementary steps of the proofs of Grothendieck's section conjecture for non-isotrivial curves

This folder proves in Lean 4 elementary steps of the proofs of the paper's three theorems, stated with Lean's mathematical library: the numerical bounds and the field-intersection step behind the separation by a varying quotient, the weight and local injectivity arguments, the perfectness and Baer-difference steps, the two-prime vanishing of the Kummer tests and the patching of the integral classes, Sah's argument, the Frattini and congruence-filtration steps and the descent to a point section, and the valuation, genus and annulus computations of the local argument. Every theorem is proved outright, with its hypotheses stated in full. Theorems A, B and C themselves are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 44 distinct declarations across 44 mapped rows (3 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
