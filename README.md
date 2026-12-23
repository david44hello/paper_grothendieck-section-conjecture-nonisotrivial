# Grothendieck's Section Conjecture Holds for Non-Isotrivial Curves

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/YKDKO.MMTNM  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25558845  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25303974  
**Hexagon:** https://hexagonmath.org/2612.03031  

This repository contains the frozen manuscript (`v2`), public LaTeX source, figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Grothendieck's Section Conjecture Holds for Non-Isotrivial Curves*.

## Summary

We prove Grothendieck's section conjecture for every smooth projective geometrically connected non-isotrivial curve of genus at least two over every finitely generated field of characteristic zero, showing that its rational points are in bijection with the conjugacy classes of continuous sections of its arithmetic étale fundamental group without assuming any birational lifting hypothesis, local point condition, rational base point, or finiteness of Tate–Shafarevich groups.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/grothendieck_sc_nonisotrivial_v2.pdf` | Frozen `v2` manuscript PDF |
| `paper/grothendieck_sc_nonisotrivial_v2.tex` | Public LaTeX source for `v2` (with `paper/figures/*.pdf`) |
| `lean/` | Pure-Mathlib Lean 4 formalization companion (pinned at tag [`v1.18`](https://github.com/david44hello/paper_grothendieck-section-conjecture-nonisotrivial/tree/v1.18/lean)) |
| `comparator/` | Frozen statement definitions and `lake comparator` configuration (`nanoda 0.4.32`) |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_grothendieck-section-conjecture-nonisotrivial/tree/v1.18/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 44 checked statements (standalone algebraic, group-theoretic, linear-algebraic, and numerical steps under their displayed hypotheses supporting Sections 2–3, 5–9, and Appendices A–F: the cover-genus and degree inequalities and field-intersection descent of Section 2, Frobenius weight mismatch and local Kummer injectivity of Section 3, dimension contradiction and Lie-algebra perfectness of Section 5, Baer difference and divisible-element vanishing of Section 6, simultaneous two-prime vanishing and coprime homomorphism triviality of Section 7, Sah's cocycle argument, congruence filtration, Frattini generation, integral Kummer patching, and profinite section descent of Section 8, branch-point separability of Section 9, and the value-group, Kummer cover genus, Raynaud prime, rank count, projector, Frobenius-fixed lift, Artin–Schreier genus, irrational-radius, and Tate-curve annulus steps of Appendices A–F) are proved unconditionally using only Lean's three standard axioms. Theorems A, B, and C, étale fundamental groups, p-adic Hodge theory, and Berkovich curves are not formalized as stated.

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 09:11:48 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981298** (`2026-12-23 09:35:11 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
