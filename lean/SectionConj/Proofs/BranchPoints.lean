-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Polynomial.BigOperators

public section

open Polynomial

namespace SectionConj

theorem sec9_eq20_branch_points_proof {K : Type*} [Field K] [CharZero K] (t : K)
    (ht : ∀ i : ℕ, i < 7 → t ≠ i) :
    ((X - C t) * ∏ i ∈ Finset.range 7, (X - C (i : K))).natDegree = 8 ∧
      ((X - C t) * ∏ i ∈ Finset.range 7, (X - C (i : K))).Separable := by
  let a (i : ℕ) := if i = 7 then t else (i : K)
  have he : (X - C t) * ∏ i ∈ Finset.range 7, (X - C (i : K)) =
      ∏ i ∈ Finset.range 8, (X - C (a i)) := by
    rw [Finset.prod_range_succ (fun i => X - C (a i)) 7, mul_comm]
    have ha : a 7 = t := by simp [a]
    rw [ha]
    apply congrArg (· * (X - C t))
    exact Finset.prod_congr rfl (fun i hi => by
      rw [show a i = (i : K) from by simp [a, (Finset.mem_range.mp hi).ne]])
  rw [he, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range, separable_prod_X_sub_C_iff']
  refine ⟨rfl, ?_⟩
  intro i hi j hj hij
  rw [Finset.mem_range] at hi hj
  unfold a at hij
  split_ifs at hij with hi7 hj7 hj7
  · exact hi7.trans hj7.symm
  · exact (ht j (by omega) hij).elim
  · exact (ht i (by omega) hij.symm).elim
  · exact Nat.cast_injective (R := K) hij

end SectionConj
