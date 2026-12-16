-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Tactic.Abel

public section

namespace SectionConj

private theorem expansion {R : Type*} [Ring R] (x : R) (n : ℕ) :
    ∃ y : R, (1 + x) ^ n = 1 + n • x + x ^ 2 * y := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨y + n • (1 : R) + x * y, ?_⟩
    rw [pow_succ', hy, succ_nsmul]
    have hx : x * n • (1 : R) = n • x := by
      rw [nsmul_eq_mul, mul_one, (Nat.cast_commute n x).eq.symm, nsmul_eq_mul]
    simp only [pow_two, add_mul, mul_add, one_mul, mul_one, hx, mul_assoc]
    abel

theorem sec8_congruence_power_proof {R : Type*} [Ring R] (r i : ℕ) (hi : 2 ≤ i) (X : R) :
    ∃ Y : R, (1 + (r : R) ^ i * X) ^ r = 1 + (r : R) ^ (i + 1) * X + (r : R) ^ (i + 2) * Y := by
  obtain ⟨y, hy⟩ := expansion ((r : R) ^ i * X) r
  refine ⟨(r : R) ^ (i - 2) * (X ^ 2 * y), ?_⟩
  rw [hy, nsmul_eq_mul, ← mul_assoc, ← pow_succ', ((Nat.cast_commute r X).pow_left i).mul_pow,
    ← pow_mul, show i * 2 = i + 2 + (i - 2) by omega, pow_add _ (i + 2)]
  simp only [mul_assoc]

theorem sec12_eq25_projector_proof {R : Type*} [Ring R] (l : ℕ) (hl : IsUnit (l : R)) (σ : R)
    (hσ : σ ^ l = 1) :
    IsIdempotentElem (1 - Ring.inverse (l : R) * ∑ i ∈ Finset.range l, σ ^ i) ∧
      σ * (1 - Ring.inverse (l : R) * ∑ i ∈ Finset.range l, σ ^ i) =
        (1 - Ring.inverse (l : R) * ∑ i ∈ Finset.range l, σ ^ i) * σ ∧
      σ * (Ring.inverse (l : R) * ∑ i ∈ Finset.range l, σ ^ i) =
        Ring.inverse (l : R) * ∑ i ∈ Finset.range l, σ ^ i := by
  let S := ∑ i ∈ Finset.range l, σ ^ i
  let P := Ring.inverse (l : R) * S
  have left : σ * S = S := by
    have h := mul_geom_sum σ l
    rw [sub_mul, one_mul, hσ, sub_self, sub_eq_zero] at h
    exact h
  have right : S * σ = S := by
    have h := geom_sum_mul σ l
    rw [mul_sub, mul_one, hσ, sub_self, sub_eq_zero] at h
    exact h
  have cancel : (l : R) * P = S := by
    unfold P
    rw [← mul_assoc, Ring.mul_inverse_cancel _ hl, one_mul]
  have fixed : σ * P = P := by
    apply hl.mul_right_inj.mp
    rw [← mul_assoc, (Nat.cast_commute l σ).eq, mul_assoc, cancel, left]
  have fixed' : P * σ = P := by
    rw [show P = Ring.inverse (l : R) * S from rfl, mul_assoc, right]
  have average : S * P = S := by
    have power (i : ℕ) : σ ^ i * P = P := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, mul_assoc, fixed, ih]
    calc
      S * P = ∑ _i ∈ Finset.range l, P := by
        unfold S
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => power i)
      _ = S := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, cancel]
  have idem : IsIdempotentElem P := hl.mul_right_inj.mp (by rw [← mul_assoc, cancel, average])
  refine ⟨idem.one_sub, ?_, fixed⟩
  change σ * (1 - P) = (1 - P) * σ
  rw [mul_sub, sub_mul, mul_one, one_mul, fixed, fixed']

end SectionConj
