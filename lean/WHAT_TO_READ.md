# What to read

This folder proves in Lean 4 elementary steps of the proofs of Theorems A, B and C that can be stated with Lean's mathematical library (Mathlib). Theorems A, B and C themselves are not formalized: they concern étale fundamental groups of curves and their sections, Jacobians and their Kummer classes, `p`-adic Hodge theory, Berkovich curves and their skeleta, Néron models and Tate curves, and this folder does not construct these objects. Every Lean theorem here is proved outright, with its hypotheses stated in full. No result of another paper is assumed, and the Lean files contain no axioms of their own.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized step, or what is outside the formalization. The statements are in [SectionConj/Paper/Statements.lean](SectionConj/Paper/Statements.lean). [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: only `propext`, `Classical.choice` and `Quot.sound`.

## Proved

Each summary below inherits every hypothesis of its Lean theorem; the statements in [SectionConj/Paper/Statements.lean](SectionConj/Paper/Statements.lean) are the exact claims.

§2, separation by a varying quotient:

- `sec2_numerics`: for g ≥ 2 and l > 2g + 7, n − 1 = l^{2g}(g − 1) ≥ 11⁴ > 264, and (n − 1)/((n − 1)/6 − 11) < 8 with positive denominator.
- `sec2_eq5_degree_bound` ((5)): for n − 1 > 264, a ≥ (n − 1)/6 and r ≤ 5, a − 2r ≥ (n − 1)/6 − 10, a − 2r − 1 > 0 and (n − 1)/(a − 2r − 1) ≤ (n − 1)/((n − 1)/6 − 11) < 8.
- `sec2_two_strict_steps`: for any family of intermediate fields of L, if every intersection of at most three has degree less than 8 below L, the intersection of all of them is an intersection of at most two, of degree less than 8.
- `sec2_eq6_parenthesis` ((6)): if 2b + max(0, s₀ − 1) ≥ 2g, g ≥ 2 and l > 2g + 7, then 2b − 2 + s₀(1 − 1/l) ≥ 2g − 2, with equality only for b = g and s₀ = 0.
- `sec2_eq6_genus_bound`: for g ≥ 2, l > 2g + 7 and 2b + max(0, s₀ − 1) ≥ 2g, with n − 1 = l^{2g}(g − 1) and 2h − 2 = l^{2g}(2b − 2 + s₀(1 − 1/l)), h ≥ n.
- `sec2_hurwitz_degree_one`: if d(2h − 2) ≤ 2n − 2 with h ≥ n ≥ 2 and d ≥ 1, then d = 1.

§3, the extension on the surface:

- `sec3_weight_mismatch`: complex linear algebra after scalar extension. A linear map from a space on which Frobenius acts by q > 1 to a space on which every eigenvalue μ has |μ|² = q, commuting with Frobenius, is zero.
- `sec3_local_kummer_injective`: if U has finite index d in an abelian group A and U is isomorphic to ℤ_p^r, a point lying in every (d pⁱ)-multiple of A is zero.

§5, the locus of split points:

- `sec5_eq12_contradiction` ((12)): 1 + dim G ≤ dim W ≤ 2 + dim G − a is impossible when a ≥ (n − 1)/6 and n − 1 > 264.
- `sec5_lie_perfect`: for a Lie ideal U of L with [L, U] = U and [L, L] + U = L (the quotient is perfect), L is perfect.

§6, descent of the branches:

- `sec6_baer_difference`: for an additive map κ, (κ(y₁) − c) − (κ(y₂) − c) = κ(y₁ − y₂).
- `sec6_fg_divisible_eq_zero`: in a finitely generated abelian group an element divisible by every positive integer is zero.

§7, simultaneous Kummer tests:

- `sec7_simultaneous_vanishing` ((15)): finitely many pairs of homomorphisms from a group into torsion-free abelian groups that are separated at r and at u; if at every element and every level one candidate passes both tests, one candidate has both homomorphisms identically zero.
- `sec7_finite_index_zero`: a homomorphism into a torsion-free group that vanishes on a subgroup of finite index is zero.
- `sec7_coprime_hom_trivial`: a homomorphism between finite groups of coprime orders is trivial.

§8, descent from the torsion towers:

- `sec8_sah_identity` ((16)): for a cocycle d and λ commuting with σ, (λ − 1)d(σ) = (σ − 1)d(λ).
- `sec8_sah_coboundary`: if a central λ acts on a vector space as a scalar c ≠ 1, every cocycle is a coboundary.
- `sec8_congruence_power`: for i ≥ 2, (1 + rⁱX)^r = 1 + r^{i+1}X + r^{i+2}Y for some Y, in any ring.
- `sec8_frattini_generation`: in a finite group, a subgroup that generates together with the Frattini subgroup is the whole group.
- `sec8_rational_kummer_torsion`: in a finitely generated abelian group, if r^k x lies in every r^h-multiple (r ≥ 2), then x is torsion.
- `sec8_integral_tests` ((17)–(18)): for a finitely generated abelian group A and maps K_p, R_p such that R_p ∘ K_p has exactly the torsion kernel, the target of K_p has no torsion prime to p, and the kernel of R_p consists of Kummer classes of p-power torsion points; if for every two distinct primes one point matches the rational classes at both, this gives one point z and one torsion η with K_p(z + η) = c_p at every prime.
- `sec8_section_descent` ((19)): in a compact zero-dimensional group over G, a section s with closed image is conjugate by an element of the kernel to some section from a finite list, if every open subgroup containing the image of s contains a conjugate of the image of one of them.

§9, birational sections:

- `sec9_eq20_branch_points` ((20)): over a field of characteristic zero, for t ∉ {0, …, 6}, (T − t)∏_{i=0}^{6}(T − i) has degree 8 and is separable.

§10, local sections:

- `sec10_coarsening`: the elements bounded by an integer multiple of γ > 0 form a convex subgroup containing γ, proper when γ is not cofinal.
- `sec10_infinitesimals`: when γ is cofinal, the infinitesimals form a convex subgroup, and every positive non-infinitesimal element has a multiple above any element.

§§11–12, towers and integral characters:

- `sec11_kummer_genus`: with q = 4 and a stable vertex with r ≥ 2 marks (r ≥ 3 if g_v = 0), 2g_v − 2 + r(1 − 1/q) > 0, and Hurwitz gives genus at least two.
- `sec11_raynaud_prime`: for every p and M there is a prime l ≠ p with l + 1 ≥ (p − 1)M.
- `sec11_eq23_new_rank` ((23)): (1 + nle₀ − nv₀) − (1 + ne₀ − nv₀) = n(l − 1)e₀.
- `sec12_eq25_projector` ((25)): if l is a unit and σ^l = 1, e = 1 − l⁻¹∑σⁱ is idempotent, commutes with σ, and σ fixes the image of 1 − e.
- `sec12_fixed_lift`: if φ − 1 is injective on a finite-dimensional φ-stable subspace W and φ is trivial modulo W, every vector has a φ-fixed vector in its class modulo W.
- `sec12_eq27_count` ((27)): the powers of p in [1, m] number 1 + ⌊log_p m⌋.
- `sec12_eq27_lt_rank`: f(1 + ⌊log_p(2g_n − 1)⌋) < n(l − 1)e₀ for all large n, with g_n = 1 + n(g(Y) − 1), p ≥ 2, l ≥ 2 and e₀ ≥ 1.
- `sec12_eq28_index` ((28)): an index i ≥ 1 that is not a power of the prime p is p^s d with d > 1 and p ∤ d.

§13, positive-genus points:

- `sec13_eq29_depth` ((29)): v(c) + iρ_N = N + 1/(p − 1) and (1 − N) + v(c) + iρ_N = p/(p − 1).
- `sec13_eq30` ((30)): for λ ≠ 0 and p ≥ 2, ((1 + λw)^p − 1)/λ^p = w^p + (p/λ^{p−1})w + ∑_{j=2}^{p−1} C(p, j)λ^{j−p}w^j.
- `sec13_p_over_lam`: from (1 + λ)^p = 1 with λ ≠ 0, p/λ^{p−1} = −1 − ∑_{j=2}^{p−1} C(p, j)λ^{j−p}.
- `sec13_artin_schreier_genus`: 2g − 2 = −2p + (p − 1)(d + 1) gives 2g = (p − 1)(d − 1) > 0 for d > 1.
- `sec13_uniformizer_exponents`: for a prime p with p ∤ d, there are integers a, b′ with −pa − db′ = 1, and p ∤ b′.

§§14–15, roots on collars:

- `sec14_irrational_level`: if max(A, s) = r > 0 with A = 0 or A ∈ p^ℚ and r ∉ p^ℚ, then A < s = r.
- `sec14_tie_rational`: for p > 1 and a radius ρ > 0, p^{q₁}ρ^k = p^{q₂}ρ^m with k ≠ m forces ρ ∈ p^ℚ.
- `sec14_base_change_index`: the denominator of a/e is e/gcd(e, a), which divides e.
- `sec15_relative_error`: for D < a < 2D and L > 6D, min(a, L − 2a, L − a) > D.
- `sec15_eq35_annuli` ((35)): for D > 0, L > 6D and m ≥ 1, m x − jL ∈ (D, 2D) if and only if x ∈ ((jL + D)/m, (jL + 2D)/m); these intervals are disjoint for distinct j and lie in [0, L) for 0 ≤ j < m.
- `sec15_term_inversion`: z/(1 − z)² = z⁻¹/(1 − z⁻¹)² for z ≠ 0, 1.

## Not formalized

Theorems A, B and C as stated, and the geometric and arithmetic inputs that the rows above take as their hypotheses: the characteristic cover and its genus (2); Xiao's inequality (4); the finite-pairs lemma (Manin–Mumford); the Kummer classes (7)–(8) and the comparison theorems of §3; the horizontal equation (9) and the period isomorphism (10); the dimension estimate (11); the Hodge condition (13) and Grauert's theorem in §6; the Hilbert irreducibility and Chebotarev tests of §7; Bogomolov's homothety theorem, the exact sequence (17) and the final identification Q = [z] in §8; the genus-three curve and its non-isotriviality in §9; the results of Pop–Stix and Koenigsmann and the completion assertion of §10; stable reduction, lifting of harmonic morphisms and Raynaud's ordinarity theorem in §11; Néron models, p-divisible groups and the formal characters (26) in §12; the division points and residue fields of §13; Berkovich skeleta in §14; and the Tate curve (33)–(34) in §15. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) names, for each row, what is outside the formalization.

## Where Lean takes another route

The Lean statements quantify over all data with the stated properties, so several are more general than the printed steps. The field-intersection step holds for any family of intermediate fields. The two-prime vanishing of §7 holds for any group; Neumann's lemma on coset covers replaces the Haar-measure argument. The descent (19) is stated for any compact zero-dimensional group. Sah's argument holds for any group acting linearly on a vector space. The valuation and annulus computations of §§13–15 are stated as identities and inequalities of rational and real numbers.

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the 44 theorems of `SectionConj/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms. [comparator/README.md](../comparator/README.md) gives the commands.

## How this release was checked

All checks below ran on the same Lean files, with Lean 4.35.0 and Mathlib for Lean 4.35.0.

- `bash scripts/check.sh` from an empty build: exit 0, with the three lines given in [README.md](README.md), and no untracked or changed files afterwards.
- `#print axioms` for each of the 44 theorems: only `propext`, `Classical.choice` and `Quot.sound` (three of them use only `propext` and `Quot.sound`, and one uses only `propext`), as in [AUDIT.md](AUDIT.md); [PrintAxioms.lean](PrintAxioms.lean) repeats nine of them.
- The Lean kernel replayed the 14 modules containing declarations. The root module contains imports only.
- The export of the whole library (35,035 declaration records including dependencies) was checked by seven checker runs: `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `con-leche`, `con-ron`, the NanoDa bundled with the comparator, and NanoDa 0.4.32. All seven passed. `lean4lean` and NanoDa count quotient and inductive declarations differently, so their record counts differ.
- `lake comparator` on the 44 theorems: three runs, standard and `--paranoid` with the NanoDa bundled with the comparator, and standard with NanoDa 0.4.32. All three ended with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
