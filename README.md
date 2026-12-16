# Grothendieck's Section Conjecture Holds for Non-Isotrivial Curves

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1.18` (December 16, 2026)  
**Preprint:** [Hexagon `2612.03031`](https://hexagonmath.org/2612.03031) · [Zenodo Concept DOI `10.5281/zenodo.25303974`](https://doi.org/10.5281/zenodo.25303974) (`v1.18`: [10.5281/zenodo.25303975](https://doi.org/10.5281/zenodo.25303975))

This repository contains the frozen manuscript (`v1.18`), public LaTeX source, figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Grothendieck's Section Conjecture Holds for Non-Isotrivial Curves*.

## Summary

We prove Grothendieck's section conjecture for every smooth projective geometrically connected non-isotrivial curve of genus at least two over every finitely generated field of characteristic zero, showing that its rational points are in bijection with the conjugacy classes of continuous sections of its arithmetic étale fundamental group without assuming any birational lifting hypothesis, local point condition, rational base point, or finiteness of Tate–Shafarevich groups.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/grothendieck_sc_nonisotrivial_v1.18.pdf` | Frozen `v1.18` manuscript PDF (32 pages) |
| `paper/grothendieck_sc_nonisotrivial.tex` | Public LaTeX source for `v1.18` (with `paper/figures/*.pdf`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization companion (`44` unconditional elementary steps, `0` custom axioms) |
| `comparator/` | Frozen statement definitions and `lake comparator` configuration (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen Lean statement digest |

## Lean 4 Verification Scope

- **Verified declarations (`44` unconditional `PROVED` / `0` `PROVED GIVEN`, `0` custom axioms):** Selected elementary steps of the proofs in Sections 2–3, 5–9, and Appendices A–F (the numerical bounds and field-intersection step behind separation by a varying quotient, weight and local injectivity arguments, perfectness and Baer-difference steps, two-prime vanishing and patching of Kummer classes, Sah's argument and descent to a point section, and valuation, genus, and annulus computations of the local argument), checked in Lean 4 (`v4.35.0`) with `lake comparator` using `nanoda 0.4.32`.
- **Scope boundary:** Lean's library does not yet contain étale fundamental groups, `p`-adic Hodge theory, or Berkovich curves, so Theorems A, B, and C themselves are not formalized.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/AUDIT.md`](lean/AUDIT.md) for the complete statement map and verification details.

## How to Verify

```bash
cd lean
bash scripts/check.sh
```

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
