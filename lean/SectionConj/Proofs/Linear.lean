-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Lie.IdealOperations
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel

public section

namespace SectionConj

theorem sec3_weight_mismatch_proof {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (q : ℝ) (hq : 1 < q) (G : Module.End ℂ W)
    (hG : ∀ μ : ℂ, G.HasEigenvalue μ → ‖μ‖ ^ 2 = q) (φ : V →ₗ[ℂ] W)
    (hφ : ∀ v, G (φ v) = (q : ℂ) • φ v) : φ = 0 := by
  ext v
  change φ v = 0
  by_contra hn
  have he : G.HasEigenvector (q : ℂ) (φ v) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (hφ v), hn⟩
  have h := hG _ (Module.End.hasEigenvalue_of_hasEigenvector he)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < q)] at h
  nlinarith

theorem sec5_lie_perfect_proof {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    (U : LieIdeal k L) (hU : ⁅(⊤ : LieIdeal k L), U⁆ = U)
    (hquot : ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ ⊔ U = ⊤) :
    ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ = ⊤ := by
  have hle : U ≤ ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ := by
    rw [← hU]
    exact LieSubmodule.mono_lie le_rfl le_top
  rwa [sup_eq_left.mpr hle] at hquot

theorem sec12_fixed_lift_proof {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (φ : V →ₗ[k] V) (W : Submodule k V) [FiniteDimensional k W] (hW : ∀ w ∈ W, φ w ∈ W)
    (hinj : ∀ w ∈ W, φ w = w → w = 0) (hquot : ∀ v, φ v - v ∈ W) (v : V) :
    ∃ w ∈ W, φ (v - w) = v - w := by
  let T : W →ₗ[k] W := φ.restrict hW - LinearMap.id
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro w hw
    have h : φ w - w = 0 := congrArg Subtype.val hw
    exact Subtype.ext (hinj w w.property (sub_eq_zero.mp h))
  obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hi ⟨φ v - v, hquot v⟩
  have h : φ w - w = φ v - v := congrArg Subtype.val hw
  refine ⟨w, w.property, ?_⟩
  rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
  exact h.symm

end SectionConj
