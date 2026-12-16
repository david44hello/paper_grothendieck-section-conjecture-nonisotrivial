-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace SectionConj

private theorem square_bound (k : ℕ) (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith

theorem sec12_eq27_count_proof (p m : ℕ) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    {i : ℕ | 1 ≤ i ∧ i ≤ m ∧ ∃ s : ℕ, i = p ^ s}.ncard = Nat.log p m + 1 := by
  let S := Finset.range (Nat.log p m + 1)
  have he : {i : ℕ | 1 ≤ i ∧ i ≤ m ∧ ∃ s : ℕ, i = p ^ s} =
      (fun s : ℕ => p ^ s) '' (S : Set ℕ) := by
    ext i
    constructor
    · rintro ⟨_, h, s, rfl⟩
      exact ⟨s, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp h)), rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨one_le_pow₀ (by omega : 1 ≤ p),
        Nat.pow_le_of_le_log (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hs)), s, rfl⟩
  have hinj : Function.Injective (fun s : ℕ => p ^ s) := (pow_right_strictMono₀ hp).injective
  rw [he, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_range]

theorem sec12_eq27_lt_rank_proof (f p l e₀ gY : ℕ) (hp : 2 ≤ p) (hl : 2 ≤ l) (he : 1 ≤ e₀) :
    ∃ N : ℕ, ∀ n ≥ N, f * (1 + Nat.log p (2 * (1 + n * (gY - 1)) - 1)) < n * (l - 1) * e₀ := by
  let C := 2 * (gY - 1) + 1
  let T := 2 * C * f + 4
  refine ⟨f * (1 + T) + 1, fun n hn => ?_⟩
  let m := 2 * (1 + n * (gY - 1)) - 1
  let k := Nat.log p m
  have hn1 : 1 ≤ n := by omega
  have Cm : m ≤ C * n := by
    dsimp [m, C]
    rw [Nat.add_mul, one_mul, mul_assoc, mul_comm (gY - 1) n]
    omega
  have hkn : f * (1 + k) < n := by
    by_cases small : k ≤ T
    · exact lt_of_le_of_lt (Nat.mul_le_mul_left f (Nat.add_le_add_left small _)) hn
    have big : 2 * C * f < k := by unfold T at small; omega
    have hk : 4 ≤ k := by unfold T at small; omega
    have hpow : k * k ≤ C * n := (square_bound k hk).trans
      ((Nat.pow_le_pow_left hp k).trans ((Nat.pow_log_le_self p (by unfold m; omega : m ≠ 0)).trans Cm))
    have strict : C * (f * (1 + k)) < C * n := calc
      C * (f * (1 + k)) ≤ C * (f * (2 * k)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = (2 * C * f) * k := by ring
      _ < k * k := Nat.mul_lt_mul_of_pos_right big (by omega)
      _ ≤ C * n := hpow
    exact lt_of_not_ge (fun h => strict.not_ge (Nat.mul_le_mul_left C h))
  exact hkn.trans_le ((Nat.le_mul_of_pos_right n (by omega : 0 < l - 1)).trans
    (Nat.le_mul_of_pos_right _ he))

theorem sec12_eq28_index_proof (p i : ℕ) (hp : p.Prime) (hi : 1 ≤ i) (hnot : ∀ s : ℕ, i ≠ p ^ s) :
    ∃ s d : ℕ, i = p ^ s * d ∧ 1 < d ∧ ¬ p ∣ d := by
  obtain ⟨s, d, hd, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : i ≠ 0) p hp.ne_one
  refine ⟨s, d, he, ?_, hd⟩
  have h0 : d ≠ 0 := fun h => hd (by rw [h]; exact dvd_zero _)
  have h1 : d ≠ 1 := fun h => hnot s (by rw [he, h, mul_one])
  omega

end SectionConj
