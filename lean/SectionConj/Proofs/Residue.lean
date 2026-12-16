-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

public section

namespace SectionConj

theorem sec13_eq29_depth_proof (p N i : ℕ) (hp : 2 ≤ p) (hi : 1 ≤ i) (vc : ℚ) :
    vc + i * ((N + 1 / ((p : ℚ) - 1) - vc) / i) = N + 1 / ((p : ℚ) - 1) ∧
      (1 - (N : ℚ)) + vc + i * ((N + 1 / ((p : ℚ) - 1) - vc) / i) = p / ((p : ℚ) - 1) := by
  have hi0 : (i : ℚ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  have hp0 : (p : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp
    linarith
  constructor <;> field_simp <;> ring

theorem sec13_eq30_proof {K : Type*} [Field K] (p : ℕ) (hp : 2 ≤ p) (lam w : K) (hlam : lam ≠ 0) :
    ((1 + lam * w) ^ p - 1) / lam ^ p =
      w ^ p + (p / lam ^ (p - 1)) * w +
        ∑ j ∈ Finset.Ico 2 p, (p.choose j : K) * lam ^ ((j : ℤ) - p) * w ^ j := by
  let f := fun i => (lam * w) ^ i * (p.choose i : K)
  have he : (1 + lam * w) ^ p =
      (1 + lam * w * p + ∑ j ∈ Finset.Ico 2 p, f j) + (lam * w) ^ p := by
    rw [add_comm 1, add_pow, Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ hp]
    simp [f, Finset.sum_range_succ]
  have hsum : (∑ j ∈ Finset.Ico 2 p, f j) / lam ^ p =
      ∑ j ∈ Finset.Ico 2 p, (p.choose j : K) * lam ^ ((j : ℤ) - p) * w ^ j := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold f
    rw [zpow_sub₀ hlam, zpow_natCast, zpow_natCast, mul_pow]
    ring
  have hlin : lam * w * p / lam ^ p = (p / lam ^ (p - 1)) * w := by
    rw [show lam ^ p = lam ^ (p - 1) * lam by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    field_simp
  have htop : (lam * w) ^ p / lam ^ p = w ^ p := by
    rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero p hlam)]
  rw [he, ← hsum, ← hlin, ← htop]
  ring

theorem sec13_p_over_lam_proof {K : Type*} [Field K] (p : ℕ) (hp : 2 ≤ p) (lam : K) (hlam : lam ≠ 0)
    (hζ : (1 + lam) ^ p = 1) :
    (p : K) / lam ^ (p - 1) = -1 - ∑ j ∈ Finset.Ico 2 p, (p.choose j : K) * lam ^ ((j : ℤ) - p) := by
  have h := sec13_eq30_proof p hp lam 1 hlam
  simp only [mul_one, hζ, sub_self, zero_div, one_pow] at h
  linear_combination -h

theorem sec13_artin_schreier_genus_proof (p d g : ℤ) (hp : 2 ≤ p) (hd : 1 < d)
    (hH : 2 * g - 2 = -2 * p + (p - 1) * (d + 1)) : 2 * g = (p - 1) * (d - 1) ∧ 0 < g := by
  constructor
  · linarith
  · nlinarith [mul_pos (by omega : 0 < p - 1) (by omega : 0 < d - 1)]

theorem sec13_uniformizer_exponents_proof (p d : ℕ) (hp : p.Prime) (hd : ¬ p ∣ d) :
    ∃ a b : ℤ, -(p : ℤ) * a - d * b = 1 ∧ ¬ (p : ℤ) ∣ b := by
  have hc := hp.coprime_iff_not_dvd.mpr hd
  have h := Nat.gcd_eq_gcd_ab p d
  rw [hc.gcd_eq_one, Nat.cast_one] at h
  refine ⟨-Nat.gcdA p d, -Nat.gcdB p d, by linarith, ?_⟩
  intro hdvd
  have hbad : (p : ℤ) ∣ (1 : ℤ) := by
    rw [h]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_neg.mp hdvd) _)
  exact hp.not_dvd_one (by exact_mod_cast hbad)

end SectionConj
