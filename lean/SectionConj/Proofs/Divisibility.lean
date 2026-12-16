-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.GroupTheory.OrderOfElement

public section

namespace SectionConj

private theorem separated_integer (x : ℤ) (r : ℕ) (hr : 2 ≤ r)
    (hx : ∀ i : ℕ, ∃ y : ℤ, x = (r ^ i : ℕ) • y) : x = 0 := by
  obtain ⟨y, hy⟩ := hx x.natAbs
  rw [nsmul_eq_mul] at hy
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨y, hy⟩
    (by rw [Int.natAbs_natCast]; exact Nat.lt_pow_self hr)

private theorem free_part_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B] {n : ℕ}
    (e : A ≃+ (Fin n →₀ ℤ) × B) (x : A) (r : ℕ) (hr : 2 ≤ r)
    (hx : ∀ i : ℕ, ∃ y : A, x = (r ^ i) • y) : (e x).1 = 0 := by
  ext j
  apply separated_integer _ r hr
  intro i
  obtain ⟨y, hy⟩ := hx i
  exact ⟨(e y).1 j, by rw [hy, map_nsmul]; rfl⟩

theorem sec3_local_kummer_injective_proof {A : Type*} [AddCommGroup A] (p : ℕ) [Fact p.Prime] (r : ℕ)
    (U : AddSubgroup A) [U.FiniteIndex] (e : U ≃+ (Fin r → ℤ_[p])) (x : A)
    (hx : ∀ i : ℕ, ∃ y : A, x = (U.index * p ^ i) • y) : x = 0 := by
  have hxU : x ∈ U := by
    obtain ⟨y, hy⟩ := hx 0
    rw [hy, pow_zero, mul_one]
    exact U.nsmul_index_mem y
  let u : U := ⟨x, hxU⟩
  suffices e u = 0 by
    have h : u = 0 := e.injective (this.trans (map_zero e).symm)
    exact congrArg Subtype.val h
  funext j
  change e u j = 0
  by_contra hn
  let n := (e u j).valuation + 1
  obtain ⟨y, hy⟩ := hx n
  let v : U := ⟨U.index • y, U.nsmul_index_mem y⟩
  have huv : u = (p ^ n) • v := Subtype.ext (by
    change x = (p ^ n) • (U.index • y)
    rw [hy, Nat.mul_comm, mul_smul])
  have hdiv : (p : ℤ_[p]) ^ n ∣ e u j := by
    refine ⟨e v j, ?_⟩
    rw [huv, map_nsmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
  exact (Nat.not_succ_le_self _)
    ((PadicInt.mem_span_pow_iff_le_valuation _ hn n).mp (Ideal.mem_span_singleton.mpr hdiv))

theorem sec6_fg_divisible_eq_zero_proof {A : Type*} [AddCommGroup A] [AddGroup.FG A] (x : A)
    (hx : ∀ n : ℕ, 0 < n → ∃ y : A, x = n • y) : x = 0 := by
  obtain ⟨n, ι, _, p, hp, d, ⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  have (i : ι) : NeZero (p i ^ d i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have hf : (e x).1 = 0 := free_part_zero e x 2 le_rfl (fun i => hx _ (pow_pos (by decide) i))
  let B := DirectSum ι (fun i => ZMod (p i ^ d i))
  have : Finite B := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  obtain ⟨y, hy⟩ := hx (Nat.card B) Nat.card_pos
  apply e.injective
  rw [map_zero]
  refine Prod.ext hf ?_
  rw [hy, map_nsmul]
  exact card_nsmul_eq_zero'

theorem sec8_rational_kummer_torsion_proof {A : Type*} [AddCommGroup A] [AddGroup.FG A] (r : ℕ)
    (hr : 2 ≤ r) (k : ℕ) (x : A) (hx : ∀ h : ℕ, ∃ y : A, r ^ k • x = r ^ h • y) :
    IsOfFinAddOrder x := by
  obtain ⟨n, ι, _, p, hp, d, ⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  have (i : ι) : NeZero (p i ^ d i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let B := DirectSum ι (fun i => ZMod (p i ^ d i))
  have : Finite B := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  have hf := free_part_zero e (r ^ k • x) r hr hx
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨Nat.card B * r ^ k, Nat.mul_pos Nat.card_pos (pow_pos (by omega) _), ?_⟩
  apply e.injective
  rw [mul_smul, map_nsmul, map_zero]
  refine Prod.ext ?_ card_nsmul_eq_zero'
  rw [Prod.smul_fst, hf, smul_zero]
  rfl

end SectionConj
