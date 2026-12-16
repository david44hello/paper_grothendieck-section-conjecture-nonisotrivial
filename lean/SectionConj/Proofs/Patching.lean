-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Data.Nat.Prime.Basic

public section

namespace SectionConj

section
variable {A Z : Type*} [AddCommGroup A]
  {H V : Nat.Primes → Type*} [∀ p, AddCommGroup (H p)] [∀ p, AddCommGroup (V p)]

/-- The torsion subgroup of a finitely generated abelian group is finite. -/
theorem finite_torsion [AddGroup.FG A] : Finite (AddCommGroup.torsion A) := by
  let _ : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  rw [← Submodule.torsion_int]
  exact Module.finite_of_fg_torsion (Submodule.torsion ℤ A) Submodule.torsion_isTorsion

/-- A common kernel for the rational maps makes agreement at one fixed prime
sufficient to transport all the other rational tests to a single candidate. -/
theorem rational_tests (point : Z → A) (ratK : ∀ p, A →+ V p) (target : ∀ p, V p)
    (kernel : ∀ p a, ratK p a = 0 ↔ IsOfFinAddOrder a)
    (pairs : ∀ p q, p ≠ q → ∃ z, ratK p (point z) = target p ∧ ratK q (point z) = target q) :
    ∃ z, ∀ p, ratK p (point z) = target p := by
  let r : Nat.Primes := ⟨2, Nat.prime_two⟩
  let u : Nat.Primes := ⟨3, Nat.prime_three⟩
  obtain ⟨z, hz, _⟩ := pairs r u (fun h =>
    (by decide : (2 : ℕ) ≠ 3) (congrArg (fun q : Nat.Primes => q.val) h))
  refine ⟨z, fun p => ?_⟩
  by_cases hp : r = p
  · exact hp ▸ hz
  obtain ⟨w, hw, hwp⟩ := pairs r p hp
  have tors : IsOfFinAddOrder (point z - point w) :=
    (kernel r _).mp (by rw [map_sub, hz, hw, sub_self])
  exact (sub_eq_zero.mp ((map_sub (ratK p) _ _).symm.trans ((kernel p _).mpr tors))).trans hwp

/-- A collection of primary corrections in a finitely generated abelian group
patches to one torsion element, even if indexed by the entire set of primes. -/
theorem patch_primary [AddGroup.FG A] (K : ∀ p, A →+ H p) (err : ∀ p, H p)
    (units : ∀ p n, Nat.Coprime n p.val → ∀ y : H p, n • y = 0 → y = 0)
    (lift : ∀ p, ∃ a : A, (∃ n : ℕ, p.val ^ n • a = 0) ∧ K p a = err p) :
    ∃ η ∈ AddCommGroup.torsion A, ∀ p, K p η = err p := by
  classical
  choose a ha he using lift
  have tor (p : Nat.Primes) : a p ∈ AddCommGroup.torsion A := by
    obtain ⟨n, hn⟩ := ha p
    exact (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨_, pow_pos p.property.pos n, hn⟩)
  have off (p q : Nat.Primes) (hne : q ≠ p) : K p (a q) = 0 := by
    obtain ⟨n, hn⟩ := ha q
    have hc := (Nat.coprime_primes q.property p.property).mpr (mt Subtype.ext hne)
    exact units p _ (hc.pow_left n) _ (by rw [← map_nsmul, hn, map_zero])
  let bad := {p | err p ≠ 0}
  have hf : bad.Finite := by
    have : Finite (AddCommGroup.torsion A) := finite_torsion
    apply Set.Finite.of_injOn (s := bad) (f := a) (t := (AddCommGroup.torsion A : Set A))
      (fun p _ => tor p) _ (Set.toFinite _)
    intro p hp q _ heq
    by_contra hne
    exact hp ((he p).symm.trans ((congrArg (K p) heq).trans (off p q (Ne.symm hne))))
  refine ⟨∑ p ∈ hf.toFinset, a p, AddSubgroup.sum_mem _ (fun p _ => tor p), fun p => ?_⟩
  rw [map_sum, Finset.sum_eq_single p (fun q _ h => off p q h), he]
  intro h
  rw [he]
  exact of_not_not (fun hne => h (hf.mem_toFinset.mpr hne))

end

theorem sec8_integral_tests_proof {A Z : Type*} [AddCommGroup A] {H V : Nat.Primes → Type*}
    [∀ p, AddCommGroup (H p)] [∀ p, AddCommGroup (V p)] [AddGroup.FG A]
    (point : Z → A) (K : ∀ p, A →+ H p) (R : ∀ p, H p →+ V p) (c : ∀ p, H p)
    (kernel : ∀ p a, R p (K p a) = 0 ↔ IsOfFinAddOrder a)
    (units : ∀ p n, Nat.Coprime n p.val → ∀ y : H p, n • y = 0 → y = 0)
    (lift : ∀ p y, R p y = 0 → ∃ a : A, (∃ n : ℕ, p.val ^ n • a = 0) ∧ K p a = y)
    (pairs : ∀ p q, p ≠ q → ∃ z, R p (K p (point z)) = R p (c p) ∧
      R q (K q (point z)) = R q (c q)) :
    ∃ z, ∃ η ∈ AddCommGroup.torsion A, ∀ p, K p (point z + η) = c p := by
  obtain ⟨z, hz⟩ := rational_tests point (fun p => (R p).comp (K p))
    (fun p => R p (c p)) kernel pairs
  obtain ⟨η, ht, hη⟩ := patch_primary K (fun p => c p - K p (point z)) units
    (fun p => lift p _ (by rw [map_sub, sub_eq_zero]; exact (hz p).symm))
  exact ⟨z, η, ht, fun p => by rw [map_add, hη, add_sub_cancel]⟩

end SectionConj
