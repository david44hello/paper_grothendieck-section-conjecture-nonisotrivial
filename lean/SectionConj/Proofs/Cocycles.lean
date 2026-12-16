-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Units
public import Mathlib.Data.Nat.GCD.Basic

public section

namespace SectionConj

theorem sec6_baer_difference_proof {A B : Type*} [AddCommGroup A] [AddCommGroup B] (κ : A →+ B)
    (c : B) (y₁ y₂ : A) : (κ y₁ - c) - (κ y₂ - c) = κ (y₁ - y₂) := by
  rw [map_sub, sub_sub_sub_cancel_right]

theorem sec7_finite_index_zero_proof {G B : Type*} [Group G] [AddCommGroup B] [IsAddTorsionFree B]
    (H : Subgroup G) [H.FiniteIndex] (f : Additive G →+ B) (hf : ∀ h ∈ H, f (Additive.ofMul h) = 0) :
    f = 0 := by
  ext x
  obtain ⟨n, hn, _, hx⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (H := H) (Subgroup.FiniteIndex.index_ne_zero) x
  have h := hf _ hx
  rw [ofMul_pow, map_nsmul, nsmul_eq_zero_iff_right hn.ne'] at h
  exact h

theorem sec7_coprime_hom_trivial_proof {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hcop : Nat.Coprime (Nat.card G) (Nat.card H)) (f : G →* H) : f = 1 := by
  ext x
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop
    ((orderOf_map_dvd f x).trans (orderOf_dvd_natCard x)) (orderOf_dvd_natCard _))

theorem sec8_sah_identity_proof {Γ V : Type*} [Group Γ] [AddCommGroup V] [DistribMulAction Γ V]
    (d : Γ → V) (hd : ∀ g h, d (g * h) = d g + g • d h) (lam σ : Γ) (hc : lam * σ = σ * lam) :
    lam • d σ - d σ = σ • d lam - d lam := by
  have h := congrArg d hc
  rw [hd, hd] at h
  rw [sub_eq_sub_iff_add_eq_add, add_comm (lam • d σ), add_comm (σ • d lam)]
  exact h

theorem sec8_sah_coboundary_proof {Γ k V : Type*} [Group Γ] [Field k] [AddCommGroup V] [Module k V]
    [DistribMulAction Γ V] [SMulCommClass Γ k V] (d : Γ → V)
    (hd : ∀ g h, d (g * h) = d g + g • d h) (lam : Γ) (hcent : ∀ σ, lam * σ = σ * lam) (c : k)
    (hc : c ≠ 1) (hscalar : ∀ v : V, lam • v = c • v) :
    ∃ v : V, ∀ σ, d σ = σ • v - v := by
  refine ⟨(c - 1)⁻¹ • d lam, fun σ => ?_⟩
  have h : (c - 1) • d σ = σ • d lam - d lam := by
    rw [sub_smul, one_smul, ← hscalar]
    exact sec8_sah_identity_proof d hd lam σ (hcent σ)
  rw [smul_comm σ, ← smul_sub, ← h, inv_smul_smul₀ (sub_ne_zero.mpr hc)]

theorem sec8_frattini_generation_proof {P : Type*} [Group P] [Finite P] (H : Subgroup P)
    (hH : H ⊔ frattini P = ⊤) : H = ⊤ := by
  exact frattini_nongenerating hH

end SectionConj
