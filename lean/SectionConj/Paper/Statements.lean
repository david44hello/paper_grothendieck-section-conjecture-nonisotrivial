-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SectionConj.Proofs.JointDescent
public import SectionConj.Proofs.Divisibility
public import SectionConj.Proofs.Intersections
public import SectionConj.Proofs.Cocycles
public import SectionConj.Proofs.Patching
public import SectionConj.Proofs.Linear
public import SectionConj.Proofs.RingIdentities
public import SectionConj.Proofs.BranchPoints
public import SectionConj.Proofs.Counting
public import SectionConj.Proofs.Valuations
public import SectionConj.Proofs.Annuli
public import SectionConj.Proofs.Residue
public import SectionConj.Proofs.Bounds
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Lie.IdealOperations
public import Mathlib.Algebra.Group.Torsion
public import Mathlib.GroupTheory.Frattini
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statements

One theorem per formalized claim of the paper *Grothendieck's section conjecture for non-isotrivial
curves over finitely generated fields of characteristic zero*. Each docstring names the section and
the displayed equation of the paper. Theorems A, B and C concern étale fundamental groups of
curves, Galois sections, `p`-adic Hodge theory and Berkovich curves, which are beyond Lean's
library; `CLAIM_MAP.tsv` records what is outside the formalization. The theorems below are the
elementary steps of the proofs: numerical bounds, group theory, linear algebra, ordered groups and
explicit identities.
-/

@[expose] public section

open Polynomial

namespace SectionConj

/-! ## §2 Separation by a varying quotient -/

/-- §2, after (4). If `g ≥ 2` and `l > 2g + 7`, then `n - 1 = l^{2g}(g - 1) ≥ 11^4 > 264`, and
`(n - 1)/((n - 1)/6 - 11) < 8` with positive denominator. -/
theorem sec2_numerics (g l : ℕ) (hg : 2 ≤ g) (hl : 2 * g + 7 < l) :
    11 ^ 4 ≤ l ^ (2 * g) * (g - 1) ∧ 264 < l ^ (2 * g) * (g - 1) ∧
      (0 : ℚ) < ((l ^ (2 * g) * (g - 1) : ℕ) : ℚ) / 6 - 11 ∧
      ((l ^ (2 * g) * (g - 1) : ℕ) : ℚ) / (((l ^ (2 * g) * (g - 1) : ℕ) : ℚ) / 6 - 11) < 8 :=
  sec2_numerics_proof g l hg hl

/-- §2, (5). If `n - 1 > 264`, `a ≥ (n - 1)/6` and `r ≤ 5`, then `a - 2r ≥ (n - 1)/6 - 10`,
`a - 2r - 1 > 0` and `(n - 1)/(a - 2r - 1) ≤ (n - 1)/((n - 1)/6 - 11) < 8`. -/
theorem sec2_eq5_degree_bound (n₁ a : ℚ) (r : ℕ) (hn : 264 < n₁) (ha : n₁ / 6 ≤ a)
    (hr : r ≤ 5) :
    n₁ / 6 - 10 ≤ a - 2 * r ∧ 0 < a - 2 * r - 1 ∧
      n₁ / (a - 2 * r - 1) ≤ n₁ / (n₁ / 6 - 11) ∧ n₁ / (n₁ / 6 - 11) < 8 :=
  sec2_eq5_degree_bound_proof n₁ a r hn ha hr

/-- §2, after (5). Fields `F i` inside `L`: if every intersection of at most three of them has
degree less than eight below `L`, then the intersection of all of them is already the intersection
of at most two, and it too has degree less than eight. (Each strict step at least doubles the
index, so at most two strict steps occur.) -/
theorem sec2_two_strict_steps {k L ι : Type*} [Field k] [Field L] [Algebra k L]
    (F : ι → IntermediateField k L)
    (hF : ∀ s : Finset ι, s.card ≤ 3 →
      FiniteDimensional (⨅ i ∈ s, F i : IntermediateField k L) L ∧
        Module.finrank (⨅ i ∈ s, F i : IntermediateField k L) L < 8) :
    ∃ s : Finset ι, s.card ≤ 2 ∧ (⨅ i ∈ s, F i) = (⨅ i, F i) ∧
      FiniteDimensional (⨅ i, F i : IntermediateField k L) L ∧
      Module.finrank (⨅ i, F i : IntermediateField k L) L < 8 :=
  sec2_two_strict_steps_proof F hF

/-- §2, (6). Let `g ≥ 2`, `l > 2g + 7`, and let `b, s₀` satisfy the connectedness inequality
`2b + max(0, s₀ - 1) ≥ 2g`. Then the parenthesis `2b - 2 + s₀(1 - 1/l)` is at least `2g - 2`, with
equality only for `b = g` and `s₀ = 0`. -/
theorem sec2_eq6_parenthesis (g b s₀ l : ℕ) (hg : 2 ≤ g) (hl : 2 * g + 7 < l)
    (hconn : 2 * g ≤ 2 * b + (s₀ - 1)) :
    (2 * g - 2 : ℚ) ≤ 2 * b - 2 + s₀ * (1 - 1 / (l : ℚ)) ∧
      ((2 * g - 2 : ℚ) = 2 * b - 2 + s₀ * (1 - 1 / (l : ℚ)) → b = g ∧ s₀ = 0) :=
  sec2_eq6_parenthesis_proof g b s₀ l hg hl hconn

/-- §2, after (6). With `|D| = l^{2g}`, `n - 1 = l^{2g}(g - 1)` from (2) and
`2h - 2 = |D|(2b - 2 + s₀(1 - 1/l))` from (6), the genus `h` of `V` satisfies `h ≥ n`. -/
theorem sec2_eq6_genus_bound (g b s₀ l h n : ℕ) (hg : 2 ≤ g) (hl : 2 * g + 7 < l)
    (hconn : 2 * g ≤ 2 * b + (s₀ - 1))
    (hn : (n : ℚ) - 1 = (l : ℚ) ^ (2 * g) * (g - 1))
    (hh : 2 * (h : ℚ) - 2 = (l : ℚ) ^ (2 * g) * (2 * b - 2 + s₀ * (1 - 1 / (l : ℚ)))) :
    n ≤ h :=
  sec2_eq6_genus_bound_proof g b s₀ l h n hg hl hconn hn hh

/-- §2, end of the birationality proof. Hurwitz for `Y → V` of degree `d`: if
`d(2h - 2) ≤ 2n - 2` with `h ≥ n ≥ 2`, then `d = 1` (so `I = L`). -/
theorem sec2_hurwitz_degree_one (n h d : ℕ) (hn : 2 ≤ n) (hnh : n ≤ h) (hd : 1 ≤ d)
    (hH : (d : ℤ) * (2 * h - 2) ≤ 2 * n - 2) : d = 1 :=
  sec2_hurwitz_degree_one_proof n h d hn hnh hd hH

/-! ## §3 The extension on the surface -/

/-- §3, after (7). Arithmetic Frobenius has weight two on the source `ℤ_p(1)` (it acts by `q`) and
weight one on the target (every eigenvalue `μ` has `|μ| = q^{1/2}`). An equivariant homomorphism
is then zero. -/
theorem sec3_weight_mismatch {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (q : ℝ) (hq : 1 < q) (G : Module.End ℂ W)
    (hG : ∀ μ : ℂ, G.HasEigenvalue μ → ‖μ‖ ^ 2 = q) (φ : V →ₗ[ℂ] W)
    (hφ : ∀ v, G (φ v) = (q : ℂ) • φ v) : φ = 0 :=
  sec3_weight_mismatch_proof q hq G hG φ hφ

/-- §3, injectivity over finite extensions of `ℚ_p`. Let `U` be a subgroup of finite index `d` of
an abelian group `A`, isomorphic to a finite free `ℤ_p`-module. A point lying in all
`dp^i`-multiples lies in all `p^i`-multiples of `U`, hence is zero. -/
theorem sec3_local_kummer_injective {A : Type*} [AddCommGroup A] (p : ℕ) [Fact p.Prime] (r : ℕ)
    (U : AddSubgroup A) [U.FiniteIndex] (e : U ≃+ (Fin r → ℤ_[p])) (x : A)
    (hx : ∀ i : ℕ, ∃ y : A, x = (U.index * p ^ i) • y) : x = 0 :=
  sec3_local_kummer_injective_proof p r U e x hx

/-! ## §5 The locus of split points -/

/-- §5, (12). The inequalities `1 + dim G ≤ dim W ≤ 2 + dim G - a` contradict (4), which gives
`a ≥ (n - 1)/6` with `n - 1 > 264`. -/
theorem sec5_eq12_contradiction (n₁ : ℕ) (a dG dW : ℤ) (hn : 264 < n₁) (ha : (n₁ : ℚ) / 6 ≤ a)
    (h₁ : 1 + dG ≤ dW) (h₂ : dW ≤ 2 + dG - a) : False :=
  sec5_eq12_contradiction_proof n₁ a dG dW hn ha h₁ h₂

/-- §5, before (12). Let `U` be an ideal of a Lie algebra `L` with `[L, U] = U` (the coefficient
`Lie S` acts with `[Lie S, U] = U`), and let the quotient `L/U` be perfect, i.e. the derived
algebra of `L` together with `U` spans `L`. Then `L` is perfect. -/
theorem sec5_lie_perfect {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    (U : LieIdeal k L) (hU : ⁅(⊤ : LieIdeal k L), U⁆ = U)
    (hquot : ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ ⊔ U = ⊤) :
    ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ = ⊤ :=
  sec5_lie_perfect_proof U hU hquot

/-! ## §6 Descent of the branches -/

/-- §6, the Baer difference. For an additive Kummer map `κ`, subtracting `κ(y₂) - c` from
`κ(y₁) - c` cancels the unknown base class `c` and gives the class of `P₁₂ = y₁ - y₂`. -/
theorem sec6_baer_difference {A B : Type*} [AddCommGroup A] [AddCommGroup B] (κ : A →+ B)
    (c : B) (y₁ y₂ : A) : (κ y₁ - c) - (κ y₂ - c) = κ (y₁ - y₂) :=
  sec6_baer_difference_proof κ c y₁ y₂

/-- §6, end of the descent; also §3 ([Co, Corollary 7.2] used for finitely generated groups). In a
finitely generated abelian group an element divisible by every positive integer is zero. -/
theorem sec6_fg_divisible_eq_zero {A : Type*} [AddCommGroup A] [AddGroup.FG A] (x : A)
    (hx : ∀ n : ℕ, 0 < n → ∃ y : A, x = n • y) : x = 0 :=
  sec6_fg_divisible_eq_zero_proof x hx

/-! ## §7 Simultaneous Kummer tests -/

/-- §7, (15) and the sentence after it. Let `f z`, `g z` (for `z` in a finite set) be
homomorphisms from a group into torsion-free abelian groups `A`, `B` that are separated for the
primes `r` and `u` (`⋂ₙ rⁿA = 0`, `⋂ₙ uⁿB = 0`). If for every element and every level `n` a single
`z` passes both tests modulo `rⁿ` and `uⁿ`, then a single `z` has both homomorphisms identically
zero. -/
theorem sec7_simultaneous_vanishing {Z G A B : Type*} [Finite Z] [Group G] [AddCommGroup A]
    [AddCommGroup B] [IsAddTorsionFree A] [IsAddTorsionFree B] (r u : ℕ)
    (f : Z → Additive G →+ A) (g : Z → Additive G →+ B)
    (sepA : ∀ a : A, (∀ n : ℕ, ∃ b, a = r ^ n • b) → a = 0)
    (sepB : ∀ a : B, (∀ n : ℕ, ∃ b, a = u ^ n • b) → a = 0)
    (tests : ∀ (x : Additive G) (n : ℕ), ∃ z, (∃ a, f z x = r ^ n • a) ∧ ∃ b, g z x = u ^ n • b) :
    ∃ z, ∀ x : Additive G, f z x = 0 ∧ g z x = 0 :=
  sec7_simultaneous_vanishing_proof r u f g sepA sepB tests

/-- §7, last paragraph. A homomorphism into a torsion-free abelian group that vanishes on a
subgroup of finite index has finite image, hence is zero. -/
theorem sec7_finite_index_zero {G B : Type*} [Group G] [AddCommGroup B] [IsAddTorsionFree B]
    (H : Subgroup G) [H.FiniteIndex] (f : Additive G →+ B) (hf : ∀ h ∈ H, f (Additive.ofMul h) = 0) :
    f = 0 :=
  sec7_finite_index_zero_proof H f hf

/-- §7, last paragraph, at a finite level. A homomorphism between finite groups of coprime
orders (a `u`-group into an `r`-group) is trivial. -/
theorem sec7_coprime_hom_trivial {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hcop : Nat.Coprime (Nat.card G) (Nat.card H)) (f : G →* H) : f = 1 :=
  sec7_coprime_hom_trivial_proof hcop f

/-! ## §8 Descent from the torsion towers -/

/-- §8, (16). For a cocycle `d` and an element `λ` commuting with `σ`,
`(λ - 1)d(σ) = (σ - 1)d(λ)`. -/
theorem sec8_sah_identity {Γ V : Type*} [Group Γ] [AddCommGroup V] [DistribMulAction Γ V]
    (d : Γ → V) (hd : ∀ g h, d (g * h) = d g + g • d h) (lam σ : Γ) (hc : lam * σ = σ * lam) :
    lam • d σ - d σ = σ • d lam - d lam :=
  sec8_sah_identity_proof d hd lam σ hc

/-- §8, after (16) (Sah's argument). If a central element `λ` acts on a vector space as a scalar
`c ≠ 1`, every cocycle is a coboundary, so (14) is zero with rational coefficients. -/
theorem sec8_sah_coboundary {Γ k V : Type*} [Group Γ] [Field k] [AddCommGroup V] [Module k V]
    [DistribMulAction Γ V] [SMulCommClass Γ k V] (d : Γ → V)
    (hd : ∀ g h, d (g * h) = d g + g • d h) (lam : Γ) (hcent : ∀ σ, lam * σ = σ * lam) (c : k)
    (hc : c ≠ 1) (hscalar : ∀ v : V, lam • v = c • v) :
    ∃ v : V, ∀ σ, d σ = σ • v - v :=
  sec8_sah_coboundary_proof d hd lam hcent c hc hscalar

/-- §8, the congruence filtration. For `i ≥ 2`, `(1 + rⁱX)^r = 1 + r^{i+1}X + r^{i+2}Y` for some
`Y`: taking `r`-th powers moves the leading term one level deeper. -/
theorem sec8_congruence_power {R : Type*} [Ring R] (r i : ℕ) (hi : 2 ≤ i) (X : R) :
    ∃ Y : R, (1 + (r : R) ^ i * X) ^ r = 1 + (r : R) ^ (i + 1) * X + (r : R) ^ (i + 2) * Y :=
  sec8_congruence_power_proof r i hi X

/-- §8, the maximal-subgroup criterion on finite groups. A subgroup that generates together with
the Frattini subgroup is the whole group. -/
theorem sec8_frattini_generation {P : Type*} [Group P] [Finite P] (H : Subgroup P)
    (hH : H ⊔ frattini P = ⊤) : H = ⊤ :=
  sec8_frattini_generation_proof H hH

/-- §8, the rational `r`-adic Kummer map has torsion kernel. In a finitely generated abelian group,
if `r^k x` lies in every `r^h`-multiple, then `x` is torsion. -/
theorem sec8_rational_kummer_torsion {A : Type*} [AddCommGroup A] [AddGroup.FG A] (r : ℕ)
    (hr : 2 ≤ r) (k : ℕ) (x : A) (hx : ∀ h : ℕ, ∃ y : A, r ^ k • x = r ^ h • y) :
    IsOfFinAddOrder x :=
  sec8_rational_kummer_torsion_proof r hr k x hx

/-- §8, (17)–(18). Let `A` be a finitely generated abelian group with points `point z`, and for
each prime `p` let `K p : A → H p` (integral `p`-adic Kummer map) and `R p : H p → V p` (passage to
rational coefficients) be homomorphisms such that `R p ∘ K p` has exactly the torsion kernel,
`H p` has no torsion prime to `p`, and every class in the kernel of `R p` is the Kummer class of a
`p`-power torsion point (17). If for every two distinct primes one point has the rational classes
`R p (c p)` and `R q (c q)`, then a single point `z` and a single torsion `η` give
`K p (point z + η) = c p` at every prime: `Q = [z] + η` of (18). -/
theorem sec8_integral_tests {A Z : Type*} [AddCommGroup A] {H V : Nat.Primes → Type*}
    [∀ p, AddCommGroup (H p)] [∀ p, AddCommGroup (V p)] [AddGroup.FG A]
    (point : Z → A) (K : ∀ p, A →+ H p) (R : ∀ p, H p →+ V p) (c : ∀ p, H p)
    (kernel : ∀ p a, R p (K p a) = 0 ↔ IsOfFinAddOrder a)
    (units : ∀ p n, Nat.Coprime n p.val → ∀ y : H p, n • y = 0 → y = 0)
    (lift : ∀ p y, R p y = 0 → ∃ a : A, (∃ n : ℕ, p.val ^ n • a = 0) ∧ K p a = y)
    (pairs : ∀ p q, p ≠ q → ∃ z, R p (K p (point z)) = R p (c p) ∧
      R q (K q (point z)) = R q (c q)) :
    ∃ z, ∃ η ∈ AddCommGroup.torsion A, ∀ p, K p (point z + η) = c p :=
  sec8_integral_tests_proof point K R c kernel units lift pairs

/-- §8, (19) and the sentence after it. In a compact zero-dimensional group `P` mapping onto `G`
with a section `s` with closed image, let `t z` (for `z` in a finite list) be further sections.
If every open subgroup containing the image of `s` contains a conjugate of the image of some
`t z`, then some `t z` is conjugate to `s` by an element of the kernel. -/
theorem sec8_section_descent {P G Z : Type*} [Group P] [Group G] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [ZeroDimensionalSpace P] [Finite Z]
    (q : P →* G) (s : G →* P) (t : Z → G →* P)
    (hs : ∀ x, q (s x) = x) (ht : ∀ z x, q (t z x) = x)
    (closed : IsClosed (s.range : Set P))
    (localPoint : ∀ U : OpenSubgroup P, s.range ≤ U.toSubgroup →
      ∃ z g, ∀ x, g⁻¹ * t z x * g ∈ U) :
    ∃ z, ∃ k ∈ q.ker, ∀ x, k⁻¹ * t z x * k = s x :=
  sec8_section_descent_proof q s t hs ht closed localPoint

/-! ## §9 Birational sections in every genus -/

/-- §9, (20). If `t` is not one of `0, …, 6` (for example `t` transcendental over `ℚ`), the
polynomial `(T - t)∏_{i=0}^{6}(T - i)` has degree eight and is separable: the eight branch
points are distinct. -/
theorem sec9_eq20_branch_points {K : Type*} [Field K] [CharZero K] (t : K)
    (ht : ∀ i : ℕ, i < 7 → t ≠ i) :
    ((X - C t) * ∏ i ∈ Finset.range 7, (X - C (i : K))).natDegree = 8 ∧
      ((X - C t) * ∏ i ∈ Finset.range 7, (X - C (i : K))).Separable :=
  sec9_eq20_branch_points_proof t ht

/-! ## §10 Local sections and replacement of disks -/

/-- §10, the case where `γ` is not cofinal. The elements bounded in absolute value by an integer
multiple of `γ > 0` form a convex subgroup containing `γ`; it is proper when `γ` is not cofinal. -/
theorem sec10_coarsening {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (γ : Γ) (hγ : 0 < γ) :
    ∃ C : AddSubgroup Γ, (∀ δ, δ ∈ C ↔ ∃ n : ℕ, |δ| ≤ n • γ) ∧ γ ∈ C ∧
      (∀ x y, 0 ≤ x → x ≤ y → y ∈ C → x ∈ C) ∧
      ((¬ ∀ x : Γ, ∃ n : ℕ, x ≤ n • γ) → C ≠ ⊤) :=
  sec10_coarsening_proof γ hγ

/-- §10, the case where `γ` is cofinal. The infinitesimals `δ` (with `n|δ| < γ` for every `n`)
form a convex subgroup, and the quotient is archimedean: every positive non-infinitesimal element
has a multiple exceeding any given element. -/
theorem sec10_infinitesimals {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (γ : Γ) (hγ : 0 < γ) (hcof : ∀ x : Γ, ∃ n : ℕ, x ≤ n • γ) :
    ∃ I : AddSubgroup Γ, (∀ δ, δ ∈ I ↔ ∀ n : ℕ, n • |δ| < γ) ∧
      (∀ x y, 0 ≤ x → x ≤ y → y ∈ I → x ∈ I) ∧
      (∀ x y, 0 < y → y ∉ I → ∃ n : ℕ, x < n • y) :=
  sec10_infinitesimals_proof γ hγ hcof

/-! ## §11 A tower with many toric directions -/

/-- §11, preparing the graph. With `q = 4`, a stable vertex of genus `g_v` with `r ≥ 2` marks
(`r ≥ 3` when `g_v = 0`) has `2g_v - 2 + r(1 - 1/q) > 0`, and the Kummer compositum of degree
`q^{r-1}`, with index `q` at each mark, has genus at least two by Hurwitz. -/
theorem sec11_kummer_genus (gv r g' : ℕ) (hr : 2 ≤ r) (hstable : gv = 0 → 3 ≤ r)
    (hH : 2 * (g' : ℚ) - 2 = (4 : ℚ) ^ (r - 1) * (2 * gv - 2 + r * (1 - 1 / 4))) :
    (0 : ℚ) < 2 * gv - 2 + r * (1 - 1 / 4) ∧ 2 ≤ g' :=
  sec11_kummer_genus_proof gv r g' hr hstable hH

/-- §11, the ordinary cyclic cover. For every `p` and every bound `M` there is a prime `l ≠ p` with
`l + 1 ≥ (p - 1)M`. -/
theorem sec11_raynaud_prime (p M : ℕ) : ∃ l : ℕ, l.Prime ∧ l ≠ p ∧ (p - 1) * M ≤ l + 1 :=
  sec11_raynaud_prime_proof p M

/-- §11, after (23). The first Betti numbers `1 + nle₀ - nv₀` and `1 + ne₀ - nv₀` differ by the
rank `r_n = n(l - 1)e₀` of the nontrivial part of graph homology. -/
theorem sec11_eq23_new_rank (n l e₀ v₀ : ℤ) :
    (1 + n * l * e₀ - n * v₀) - (1 + n * e₀ - n * v₀) = n * (l - 1) * e₀ :=
  sec11_eq23_new_rank_proof n l e₀ v₀

/-! ## §12 Integral characters on the Abel disk -/

/-- §12, (25). If `l` is invertible and `σ^l = 1`, then `e = 1 - l⁻¹∑_{i<l} σ^i` is idempotent,
commutes with `σ`, and `σ` acts trivially on the image of `1 - e`. -/
theorem sec12_eq25_projector {R : Type*} [Ring R] (l : ℕ) (hl : IsUnit (l : R)) (σ : R)
    (hσ : σ ^ l = 1) :
    IsIdempotentElem (1 - Ring.inverse (l : R) * ∑ i ∈ Finset.range l, σ ^ i) ∧
      σ * (1 - Ring.inverse (l : R) * ∑ i ∈ Finset.range l, σ ^ i) =
        (1 - Ring.inverse (l : R) * ∑ i ∈ Finset.range l, σ ^ i) * σ ∧
      σ * (Ring.inverse (l : R) * ∑ i ∈ Finset.range l, σ ^ i) =
        Ring.inverse (l : R) * ∑ i ∈ Finset.range l, σ ^ i :=
  sec12_eq25_projector_proof l hl σ hσ

/-- §12, the `φ`-fixed lift. If `φ - 1` is injective on a finite-dimensional `φ`-stable subspace
`W` and `φ` acts trivially modulo `W`, every vector has a `φ`-fixed vector in its class
modulo `W`. -/
theorem sec12_fixed_lift {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (φ : V →ₗ[k] V) (W : Submodule k V) [FiniteDimensional k W] (hW : ∀ w ∈ W, φ w ∈ W)
    (hinj : ∀ w ∈ W, φ w = w → w = 0) (hquot : ∀ v, φ v - v ∈ W) (v : V) :
    ∃ w ∈ W, φ (v - w) = v - w :=
  sec12_fixed_lift_proof φ W hW hinj hquot v

/-- §12, (27). The indices `1 ≤ i ≤ m` that are powers of `p` number `1 + ⌊log_p m⌋`. -/
theorem sec12_eq27_count (p m : ℕ) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    {i : ℕ | 1 ≤ i ∧ i ≤ m ∧ ∃ s : ℕ, i = p ^ s}.ncard = Nat.log p m + 1 :=
  sec12_eq27_count_proof p m hp hm

/-- §12, after (27). With `g_n = 1 + n(g(Y) - 1)` and `r_n = n(l - 1)e₀` (`l ≥ 2`, `e₀ ≥ 1`), the
number `[F₁ : ℚ_p](1 + ⌊log_p(2g_n - 1)⌋)` of linear equations is less than `r_n` for large `n`. -/
theorem sec12_eq27_lt_rank (f p l e₀ gY : ℕ) (hp : 2 ≤ p) (hl : 2 ≤ l) (he : 1 ≤ e₀) :
    ∃ N : ℕ, ∀ n ≥ N, f * (1 + Nat.log p (2 * (1 + n * (gY - 1)) - 1)) < n * (l - 1) * e₀ :=
  sec12_eq27_lt_rank_proof f p l e₀ gY hp hl he

/-- §12, (28). An index `i ≥ 1` that is not a power of the prime `p` has the form `i = p^s d` with
`d > 1` and `p ∤ d`. -/
theorem sec12_eq28_index (p i : ℕ) (hp : p.Prime) (hi : 1 ≤ i) (hnot : ∀ s : ℕ, i ≠ p ^ s) :
    ∃ s d : ℕ, i = p ^ s * d ∧ 1 < d ∧ ¬ p ∣ d :=
  sec12_eq28_index_proof p i hp hi hnot

/-! ## §13 Positive-genus points at unbounded depth -/

/-- §13, (29). At depth `ρ_N = (N + 1/(p - 1) - v(c))/i`, the term `c tⁱ` has valuation
`N + 1/(p - 1)`, and `p^{1-N} c αⁱ` has valuation `p/(p - 1)`. -/
theorem sec13_eq29_depth (p N i : ℕ) (hp : 2 ≤ p) (hi : 1 ≤ i) (vc : ℚ) :
    vc + i * ((N + 1 / ((p : ℚ) - 1) - vc) / i) = N + 1 / ((p : ℚ) - 1) ∧
      (1 - (N : ℚ)) + vc + i * ((N + 1 / ((p : ℚ) - 1) - vc) / i) = p / ((p : ℚ) - 1) :=
  sec13_eq29_depth_proof p N i hp hi vc

/-- §13, (30). With `W = 1 + λw` and `V = W^p`,
`(V - 1)/λ^p = w^p + (p/λ^{p-1})w + ∑_{j=2}^{p-1} C(p,j) λ^{j-p} w^j`. -/
theorem sec13_eq30 {K : Type*} [Field K] (p : ℕ) (hp : 2 ≤ p) (lam w : K) (hlam : lam ≠ 0) :
    ((1 + lam * w) ^ p - 1) / lam ^ p =
      w ^ p + (p / lam ^ (p - 1)) * w +
        ∑ j ∈ Finset.Ico 2 p, (p.choose j : K) * lam ^ ((j : ℤ) - p) * w ^ j :=
  sec13_eq30_proof p hp lam w hlam

/-- §13, after (30). From `(1 + λ)^p = 1` with `λ ≠ 0`,
`p/λ^{p-1} = -1 - ∑_{j=2}^{p-1} C(p,j) λ^{j-p}`. -/
theorem sec13_p_over_lam {K : Type*} [Field K] (p : ℕ) (hp : 2 ≤ p) (lam : K) (hlam : lam ≠ 0)
    (hζ : (1 + lam) ^ p = 1) :
    (p : K) / lam ^ (p - 1) = -1 - ∑ j ∈ Finset.Ico 2 p, (p.choose j : K) * lam ^ ((j : ℤ) - p) :=
  sec13_p_over_lam_proof p hp lam hlam hζ

/-- §13, the Artin–Schreier genus. Hurwitz `2g - 2 = -2p + (p - 1)(d + 1)` for the degree-`p`
cover gives `2g = (p - 1)(d - 1)`, positive for `d > 1`. -/
theorem sec13_artin_schreier_genus (p d g : ℤ) (hp : 2 ≤ p) (hd : 1 < d)
    (hH : 2 * g - 2 = -2 * p + (p - 1) * (d + 1)) : 2 * g = (p - 1) * (d - 1) ∧ 0 < g :=
  sec13_artin_schreier_genus_proof p d g hp hd hH

/-- §13, the uniformizer at infinity. If `p ∤ d` there are integers `a, b'` with `-pa - db' = 1`,
and then `p ∤ b'`. -/
theorem sec13_uniformizer_exponents (p d : ℕ) (hp : p.Prime) (hd : ¬ p ∣ d) :
    ∃ a b : ℤ, -(p : ℤ) * a - d * b = 1 ∧ ¬ (p : ℤ) ∣ b :=
  sec13_uniformizer_exponents_proof p d hp hd

/-! ## §14 Square roots on the whole inverse collar -/

/-- §14. At a point `ζ(a, s)`, `|t| = max(|a|, s)` with `|a| = 0` or `|a| ∈ p^ℚ`. If this equals
`r > 0` with `r ∉ p^ℚ`, then `|a| < s = r`. -/
theorem sec14_irrational_level (p : ℝ) (hp : 1 < p) (A s r : ℝ) (hr0 : 0 < r)
    (hA : A = 0 ∨ ∃ q : ℚ, A = p ^ (q : ℝ)) (hr : ∀ q : ℚ, r ≠ p ^ (q : ℝ))
    (hmax : max A s = r) : A < s ∧ s = r :=
  sec14_irrational_level_proof p hp A s r hr0 hA hr hmax

/-- §14, the description (31) of units. A tie `|a_k|ρ^k = |a_m|ρ^m` between distinct exponents with
`|a_k|, |a_m| ∈ p^ℚ` forces `ρ ∈ p^ℚ` (rational depth). -/
theorem sec14_tie_rational (p : ℝ) (hp : 1 < p) (ρ : ℝ) (hρ : 0 < ρ) (k m : ℤ) (hkm : k ≠ m)
    (q₁ q₂ : ℚ) (htie : p ^ (q₁ : ℝ) * ρ ^ k = p ^ (q₂ : ℝ) * ρ ^ m) :
    ∃ q : ℚ, ρ = p ^ (q : ℝ) :=
  sec14_tie_rational_proof p hp ρ hρ k m hkm q₁ q₂ htie

/-- §14, end. Under the base change `t = s^a u` an extension of index `e` acquires index
`e/gcd(e, a)`, the denominator of `a/e`; it divides `e`. -/
theorem sec14_base_change_index (a e : ℕ) (he : 0 < e) :
    ((a : ℚ) / e).den = e / Nat.gcd a e ∧ e / Nat.gcd a e ∣ e :=
  sec14_base_change_index_proof a e he

/-! ## §15 Arbitrary roots from a Tate curve -/

/-- §15, after (34). For `D < a < 2D` and `L > 6D`, `min(a, L - 2a, L - a) > D`. -/
theorem sec15_relative_error (D L a : ℝ) (hD : 0 < D) (hL : 6 * D < L) (ha₁ : D < a)
    (ha₂ : a < 2 * D) : D < min a (min (L - 2 * a) (L - a)) :=
  sec15_relative_error_proof D L a hD hL ha₁ ha₂

/-- §15, (35). With `u = w^m Q^{-j}`, `v(u) ∈ (D, 2D)` exactly when
`v(w) ∈ ((jL + D)/m, (jL + 2D)/m)`; these intervals are disjoint for distinct `j`, and for
`0 ≤ j < m` they lie in `[0, L)`. -/
theorem sec15_eq35_annuli (D L : ℝ) (hD : 0 < D) (hL : 6 * D < L) (m : ℕ) (hm : 1 ≤ m) :
    (∀ (j : ℕ) (x : ℝ), (D < m * x - j * L ∧ m * x - j * L < 2 * D) ↔
        ((j * L + D) / m < x ∧ x < (j * L + 2 * D) / m)) ∧
      (∀ j j' : ℕ, j < j' → (j * L + 2 * D) / m < (j' * L + D) / m) ∧
      (∀ j : ℕ, j < m → 0 ≤ (j * L + D) / m ∧ (j * L + 2 * D) / m < L) :=
  sec15_eq35_annuli_proof D L hD hL m hm

/-- §15, after (34). The terms of (33) satisfy `z/(1 - z)^2 = z⁻¹/(1 - z⁻¹)^2`. -/
theorem sec15_term_inversion {K : Type*} [Field K] (z : K) (hz : z ≠ 0) (hz₁ : z ≠ 1) :
    z / (1 - z) ^ 2 = z⁻¹ / (1 - z⁻¹) ^ 2 :=
  sec15_term_inversion_proof z hz hz₁

end SectionConj
