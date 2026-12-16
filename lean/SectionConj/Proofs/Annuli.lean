-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace SectionConj

theorem sec14_irrational_level_proof (p : ℝ) (hp : 1 < p) (A s r : ℝ) (hr0 : 0 < r)
    (hA : A = 0 ∨ ∃ q : ℚ, A = p ^ (q : ℝ)) (hr : ∀ q : ℚ, r ≠ p ^ (q : ℝ))
    (hmax : max A s = r) : A < s ∧ s = r := by
  have hne : A ≠ r := by
    rintro rfl
    rcases hA with ha | ⟨q, hq⟩
    · exact hr0.ne ha.symm
    · exact hr q hq
  have hlt : A < s := lt_of_not_ge fun h => hne ((max_eq_left h).symm.trans hmax)
  exact ⟨hlt, (max_eq_right hlt.le).symm.trans hmax⟩

theorem sec14_tie_rational_proof (p : ℝ) (hp : 1 < p) (ρ : ℝ) (hρ : 0 < ρ) (k m : ℤ) (hkm : k ≠ m)
    (q₁ q₂ : ℚ) (htie : p ^ (q₁ : ℝ) * ρ ^ k = p ^ (q₂ : ℝ) * ρ ^ m) :
    ∃ q : ℚ, ρ = p ^ (q : ℝ) := by
  have hp0 : 0 < p := by linarith
  have h := congrArg Real.log htie
  rw [Real.log_mul (Real.rpow_pos_of_pos hp0 _).ne' (zpow_ne_zero _ hρ.ne'),
    Real.log_mul (Real.rpow_pos_of_pos hp0 _).ne' (zpow_ne_zero _ hρ.ne'),
    Real.log_rpow hp0, Real.log_rpow hp0, Real.log_zpow, Real.log_zpow] at h
  refine ⟨(q₂ - q₁) / ((k : ℚ) - m), Real.log_injOn_pos hρ (Real.rpow_pos_of_pos hp0 _) ?_⟩
  have hne : (k : ℝ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkm)
  rw [Real.log_rpow hp0]
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff hne]
  linarith

theorem sec14_base_change_index_proof (a e : ℕ) (he : 0 < e) :
    ((a : ℚ) / e).den = e / Nat.gcd a e ∧ e / Nat.gcd a e ∣ e := by
  have hm : (a : ℚ) / e = mkRat (a : ℤ) e := by
    rw [Rat.mkRat_eq_div, Int.cast_natCast]
  rw [hm, Rat.den_mkRat, ite_eq_right he.ne', Int.natAbs_natCast, Nat.gcd_comm]
  exact ⟨rfl, Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a e)⟩

theorem sec15_relative_error_proof (D L a : ℝ) (hD : 0 < D) (hL : 6 * D < L) (ha₁ : D < a)
    (ha₂ : a < 2 * D) : D < min a (min (L - 2 * a) (L - a)) := by
  exact lt_min ha₁ (lt_min (by linarith only [hL, ha₂, hD]) (by linarith))

theorem sec15_eq35_annuli_proof (D L : ℝ) (hD : 0 < D) (hL : 6 * D < L) (m : ℕ) (hm : 1 ≤ m) :
    (∀ (j : ℕ) (x : ℝ), (D < m * x - j * L ∧ m * x - j * L < 2 * D) ↔
        ((j * L + D) / m < x ∧ x < (j * L + 2 * D) / m)) ∧
      (∀ j j' : ℕ, j < j' → (j * L + 2 * D) / m < (j' * L + D) / m) ∧
      (∀ j : ℕ, j < m → 0 ≤ (j * L + D) / m ∧ (j * L + 2 * D) / m < L) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hL' : 0 < L := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro j x
    rw [div_lt_iff₀ hm', lt_div_iff₀ hm', mul_comm (m : ℝ)]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  · intro j j' hj
    have h : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hj
    apply (div_lt_div_iff_of_pos_right hm').mpr
    linarith [mul_le_mul_of_nonneg_right h hL'.le]
  · intro j hj
    have h : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
    refine ⟨div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hL'.le) hD.le) hm'.le,
      (div_lt_iff₀ hm').mpr ?_⟩
    linarith [mul_le_mul_of_nonneg_right h hL'.le]

theorem sec15_term_inversion_proof {K : Type*} [Field K] (z : K) (hz : z ≠ 0) (hz₁ : z ≠ 1) :
    z / (1 - z) ^ 2 = z⁻¹ / (1 - z⁻¹) ^ 2 := by
  have h₁ : 1 - z ≠ 0 := sub_ne_zero.mpr hz₁.symm
  have h₂ : 1 - z⁻¹ ≠ 0 := sub_ne_zero.mpr (by simpa using hz₁)
  field_simp
  ring

end SectionConj
