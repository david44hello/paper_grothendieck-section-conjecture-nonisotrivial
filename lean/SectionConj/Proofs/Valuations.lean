-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic

public section

namespace SectionConj

theorem sec10_coarsening_proof {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (γ : Γ) (hγ : 0 < γ) :
    ∃ C : AddSubgroup Γ, (∀ δ, δ ∈ C ↔ ∃ n : ℕ, |δ| ≤ n • γ) ∧ γ ∈ C ∧
      (∀ x y, 0 ≤ x → x ≤ y → y ∈ C → x ∈ C) ∧
      ((¬ ∀ x : Γ, ∃ n : ℕ, x ≤ n • γ) → C ≠ ⊤) := by
  let C : AddSubgroup Γ :=
    { carrier := {δ | ∃ n : ℕ, |δ| ≤ n • γ}
      zero_mem' := ⟨0, by simp⟩
      neg_mem' := by
        rintro δ ⟨n, hn⟩
        exact ⟨n, by rwa [abs_neg]⟩
      add_mem' := by
        rintro x y ⟨m, hm⟩ ⟨n, hn⟩
        exact ⟨m + n, by rw [add_smul]; exact (abs_add_le x y).trans (add_le_add hm hn)⟩ }
  refine ⟨C, fun _ => Iff.rfl, ⟨1, by simp [abs_of_pos hγ]⟩, ?_, ?_⟩
  · rintro x y hx hxy ⟨n, hn⟩
    exact ⟨n, by rw [abs_of_nonneg hx]; exact hxy.trans ((le_abs_self y).trans hn)⟩
  · intro h htop
    apply h
    intro x
    obtain ⟨n, hn⟩ : x ∈ C := htop.symm ▸ AddSubgroup.mem_top x
    exact ⟨n, (le_abs_self x).trans hn⟩

theorem sec10_infinitesimals_proof {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (γ : Γ) (hγ : 0 < γ) (hcof : ∀ x : Γ, ∃ n : ℕ, x ≤ n • γ) :
    ∃ I : AddSubgroup Γ, (∀ δ, δ ∈ I ↔ ∀ n : ℕ, n • |δ| < γ) ∧
      (∀ x y, 0 ≤ x → x ≤ y → y ∈ I → x ∈ I) ∧
      (∀ x y, 0 < y → y ∉ I → ∃ n : ℕ, x < n • y) := by
  let I : AddSubgroup Γ :=
    { carrier := {δ | ∀ n : ℕ, n • |δ| < γ}
      zero_mem' := fun n => by simpa using hγ
      neg_mem' := fun {x} hx n => by rw [abs_neg]; exact hx n
      add_mem' := by
        intro x y hx hy n
        have h := nsmul_le_nsmul_right (abs_add_le x y) n
        rw [smul_add] at h
        rcases le_total (n • |x|) (n • |y|) with hxy | hyx
        · exact (h.trans (add_le_add hxy le_rfl)).trans_lt (by
            rw [← add_smul]; exact hy _)
        · exact (h.trans (add_le_add le_rfl hyx)).trans_lt (by
            rw [← add_smul]; exact hx _) }
  refine ⟨I, fun _ => Iff.rfl, ?_, ?_⟩
  · intro x y hx hxy hy n
    rw [abs_of_nonneg hx]
    exact (nsmul_le_nsmul_right (hxy.trans (le_abs_self y)) n).trans_lt (hy n)
  · intro x y hy hny
    change ¬ ∀ n : ℕ, n • |y| < γ at hny
    push Not at hny
    obtain ⟨n, hn⟩ := hny
    rw [abs_of_pos hy] at hn
    obtain ⟨m, hm⟩ := hcof x
    refine ⟨m * n + 1, ?_⟩
    rw [succ_nsmul, mul_smul]
    exact (hm.trans (nsmul_le_nsmul_right hn m)).trans_lt (lt_add_of_pos_right _ hy)

end SectionConj
