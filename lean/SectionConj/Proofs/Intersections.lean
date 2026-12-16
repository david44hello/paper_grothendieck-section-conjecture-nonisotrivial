-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Tactic.IntervalCases

public section

namespace SectionConj

theorem sec2_two_strict_steps_proof {k L ι : Type*} [Field k] [Field L] [Algebra k L]
    (F : ι → IntermediateField k L)
    (hF : ∀ s : Finset ι, s.card ≤ 3 →
      FiniteDimensional (⨅ i ∈ s, F i : IntermediateField k L) L ∧
        Module.finrank (⨅ i ∈ s, F i : IntermediateField k L) L < 8) :
    ∃ s : Finset ι, s.card ≤ 2 ∧ (⨅ i ∈ s, F i) = (⨅ i, F i) ∧
      FiniteDimensional (⨅ i, F i : IntermediateField k L) L ∧
      Module.finrank (⨅ i, F i : IntermediateField k L) L < 8 := by
  classical
  let D (s : Finset ι) := ⨅ i ∈ s, F i
  suffices short : ∃ s : Finset ι, s.card ≤ 2 ∧ D s = ⨅ i, F i by
    obtain ⟨s, hs, he⟩ := short
    refine ⟨s, hs, he, ?_⟩
    rw [← he]
    exact hF s (by omega)
  by_contra! long
  have grow : ∀ n : ℕ, n ≤ 3 → ∃ s : Finset ι, s.card ≤ n ∧ 2 ^ n ≤ Module.finrank (D s) L := by
    intro n hn
    induction n with
    | zero =>
      have : FiniteDimensional (D ∅) L := (hF ∅ (by simp)).1
      exact ⟨∅, le_rfl, by rw [pow_zero]; exact Module.finrank_pos⟩
    | succ n ih =>
      obtain ⟨s, hs, hd⟩ := ih (by omega)
      have step : ∃ i, ¬ D s ≤ F i := by
        by_contra! h
        apply long s (by omega)
        exact le_antisymm (le_iInf h)
          (le_iInf fun i => le_iInf fun _ => iInf_le F i)
      obtain ⟨i, hi⟩ := step
      have hc : (insert i s).card ≤ n + 1 := (Finset.card_insert_le ..).trans (by omega)
      have strict : D (insert i s) < D s := by
        have sub (j) (hj : j ∈ insert i s) : D (insert i s) ≤ F j := iInf₂_le j hj
        apply lt_of_le_not_ge
        · exact le_iInf fun j => le_iInf fun hj => sub j (Finset.mem_insert_of_mem hj)
        · exact fun h => hi (h.trans (sub i (Finset.mem_insert_self ..)))
      have : FiniteDimensional (D (insert i s)) L := (hF _ (hc.trans hn)).1
      have hlt := IntermediateField.finrank_lt_of_gt strict
      obtain ⟨m, hm⟩ := IntermediateField.finrank_dvd_of_le_left strict.le
      have hm2 : 2 ≤ m := by
        rw [hm] at hlt
        by_contra! hm'
        interval_cases m <;> simp at hlt
      refine ⟨insert i s, hc, ?_⟩
      rw [pow_succ, hm]
      exact Nat.mul_le_mul hd hm2
  obtain ⟨s, hs, hd⟩ := grow 3 le_rfl
  exact (hF s hs).2.not_ge hd

end SectionConj
