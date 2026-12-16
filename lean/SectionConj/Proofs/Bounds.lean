-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section

namespace SectionConj

theorem sec2_numerics_proof (g l : ℕ) (hg : 2 ≤ g) (hl : 2 * g + 7 < l) :
    11 ^ 4 ≤ l ^ (2 * g) * (g - 1) ∧ 264 < l ^ (2 * g) * (g - 1) ∧
      (0 : ℚ) < ((l ^ (2 * g) * (g - 1) : ℕ) : ℚ) / 6 - 11 ∧
      ((l ^ (2 * g) * (g - 1) : ℕ) : ℚ) / (((l ^ (2 * g) * (g - 1) : ℕ) : ℚ) / 6 - 11) < 8 := by
  have bound : 11 ^ 4 ≤ l ^ (2 * g) * (g - 1) := calc
    11 ^ 4 ≤ l ^ 4 := Nat.pow_le_pow_left (by omega) _
    _ ≤ l ^ (2 * g) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have big : 264 < l ^ (2 * g) * (g - 1) := lt_of_lt_of_le (by decide : 264 < 11 ^ 4) bound
  have q : (264 : ℚ) < ((l ^ (2 * g) * (g - 1) : ℕ) : ℚ) := by exact_mod_cast big
  have den : (0 : ℚ) < ((l ^ (2 * g) * (g - 1) : ℕ) : ℚ) / 6 - 11 := by linarith
  exact ⟨bound, big, den, (div_lt_iff₀ den).mpr (by linarith)⟩

theorem sec2_eq5_degree_bound_proof (n₁ a : ℚ) (r : ℕ) (hn : 264 < n₁) (ha : n₁ / 6 ≤ a)
    (hr : r ≤ 5) :
    n₁ / 6 - 10 ≤ a - 2 * r ∧ 0 < a - 2 * r - 1 ∧
      n₁ / (a - 2 * r - 1) ≤ n₁ / (n₁ / 6 - 11) ∧ n₁ / (n₁ / 6 - 11) < 8 := by
  have h : (r : ℚ) ≤ 5 := by exact_mod_cast hr
  have hd : 0 < n₁ / 6 - 11 := by linarith
  exact ⟨by linarith, by linarith, div_le_div_of_nonneg_left (by linarith) hd (by linarith),
    (div_lt_iff₀ hd).mpr (by linarith)⟩

theorem sec2_eq6_parenthesis_proof (g b s₀ l : ℕ) (hg : 2 ≤ g) (hl : 2 * g + 7 < l)
    (hconn : 2 * g ≤ 2 * b + (s₀ - 1)) :
    (2 * g - 2 : ℚ) ≤ 2 * b - 2 + s₀ * (1 - 1 / (l : ℚ)) ∧
      ((2 * g - 2 : ℚ) = 2 * b - 2 + s₀ * (1 - 1 / (l : ℚ)) → b = g ∧ s₀ = 0) := by
  have hL : (2 : ℚ) * g + 7 < l := by exact_mod_cast hl
  have hl1 : (1 : ℚ) < l := by exact_mod_cast (show 1 < l by omega)
  have hl0 : (0 : ℚ) < l := by linarith
  have pos : (0 : ℚ) < 1 - 1 / l := sub_pos.mpr ((div_lt_iff₀ hl0).mpr (by linarith))
  have hs : 0 ≤ (s₀ : ℚ) * (1 - 1 / l) := mul_nonneg (Nat.cast_nonneg _) pos.le
  rcases lt_trichotomy g b with lt | eq | gt
  · have h : (g : ℚ) < b := by exact_mod_cast lt
    exact ⟨by linarith, fun he => by linarith⟩
  · subst b
    refine ⟨by linarith, fun he => ⟨rfl, ?_⟩⟩
    by_contra hne
    have h : (0 : ℚ) < s₀ := by exact_mod_cast Nat.pos_of_ne_zero hne
    linarith [mul_pos h pos]
  · have h : (2 : ℚ) * g + 1 ≤ 2 * b + s₀ := by
      exact_mod_cast (show 2 * g + 1 ≤ 2 * b + s₀ by omega)
    let a : ℚ := 2 * g + 1 - 2 * b
    have ha : a ≤ s₀ := by unfold a; linarith
    have hdiv : a / l < 1 := (div_lt_iff₀ hl0).mpr (by
      unfold a
      linarith [Nat.cast_nonneg (α := ℚ) b])
    have small : (2 : ℚ) * g - 2 < 2 * b - 2 + a * (1 - 1 / l) := by
      rw [mul_sub, mul_one, mul_one_div]
      unfold a at *
      linarith
    have strict := small.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha pos.le))
    exact ⟨strict.le, fun h => (strict.ne h).elim⟩

theorem sec2_eq6_genus_bound_proof (g b s₀ l h n : ℕ) (hg : 2 ≤ g) (hl : 2 * g + 7 < l)
    (hconn : 2 * g ≤ 2 * b + (s₀ - 1))
    (hn : (n : ℚ) - 1 = (l : ℚ) ^ (2 * g) * (g - 1))
    (hh : 2 * (h : ℚ) - 2 = (l : ℚ) ^ (2 * g) * (2 * b - 2 + s₀ * (1 - 1 / (l : ℚ)))) :
    n ≤ h := by
  have hpar := (sec2_eq6_parenthesis_proof g b s₀ l hg hl hconn).1
  have hp := mul_le_mul_of_nonneg_left hpar (pow_nonneg (Nat.cast_nonneg l) (2 * g))
  have hq : (n : ℚ) ≤ h := by linarith
  exact_mod_cast hq

theorem sec2_hurwitz_degree_one_proof (n h d : ℕ) (hn : 2 ≤ n) (hnh : n ≤ h) (hd : 1 ≤ d)
    (hH : (d : ℤ) * (2 * h - 2) ≤ 2 * n - 2) : d = 1 := by
  by_contra hd1
  have h₂ : (2 : ℤ) ≤ d := by omega
  have h₃ : (0 : ℤ) < 2 * h - 2 := by omega
  nlinarith

theorem sec5_eq12_contradiction_proof (n₁ : ℕ) (a dG dW : ℤ) (hn : 264 < n₁) (ha : (n₁ : ℚ) / 6 ≤ a)
    (h₁ : 1 + dG ≤ dW) (h₂ : dW ≤ 2 + dG - a) : False := by
  have hn' : (264 : ℚ) < n₁ := by exact_mod_cast hn
  have ha' : (a : ℚ) ≤ 1 := by exact_mod_cast (show a ≤ 1 by omega)
  linarith

theorem sec11_kummer_genus_proof (gv r g' : ℕ) (hr : 2 ≤ r) (hstable : gv = 0 → 3 ≤ r)
    (hH : 2 * (g' : ℚ) - 2 = (4 : ℚ) ^ (r - 1) * (2 * gv - 2 + r * (1 - 1 / 4))) :
    (0 : ℚ) < 2 * gv - 2 + r * (1 - 1 / 4) ∧ 2 ≤ g' := by
  have hpos : (0 : ℚ) < 2 * gv - 2 + r * (1 - 1 / 4) := by
    have h : (3 : ℚ) ≤ 2 * gv + r := by exact_mod_cast (show 3 ≤ 2 * gv + r by omega)
    linarith [Nat.cast_nonneg (α := ℚ) gv]
  have h : (0 : ℚ) < 2 * g' - 2 := hH.symm ▸ mul_pos (pow_pos (by norm_num) _) hpos
  have hgt : (1 : ℚ) < g' := by linarith
  exact ⟨hpos, by exact_mod_cast hgt⟩

theorem sec11_raynaud_prime_proof (p M : ℕ) : ∃ l : ℕ, l.Prime ∧ l ≠ p ∧ (p - 1) * M ≤ l + 1 := by
  obtain ⟨l, hl, hp⟩ := Nat.exists_infinite_primes (p + (p - 1) * M + 1)
  exact ⟨l, hp, by omega, by omega⟩

theorem sec11_eq23_new_rank_proof (n l e₀ v₀ : ℤ) :
    (1 + n * l * e₀ - n * v₀) - (1 + n * e₀ - n * v₀) = n * (l - 1) * e₀ := by
  ring

end SectionConj
