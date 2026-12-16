-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.CosetCover
public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Topology.Algebra.ClopenNhdofOne

public section

namespace SectionConj

section


open scoped Pointwise

variable {Z G A B : Type*} [Finite Z] [Group G] [AddCommGroup A] [AddCommGroup B]
  [IsAddTorsionFree A] [IsAddTorsionFree B]

/-- A finite list of candidates with nested nonempty tests contains a candidate
passing every test. The bound is the largest of finitely many failure levels. -/
theorem nested_choice (test : ℕ → Z → Prop)
    (weaken : ∀ i j, i ≤ j → ∀ z, test j z → test i z)
    (each : ∀ j, ∃ z, test j z) : ∃ z, ∀ j, test j z := by
  classical
  by_contra! h
  choose failure hf using h
  obtain ⟨n, hn⟩ := (Set.finite_range failure).bddAbove
  obtain ⟨z, hz⟩ := each n
  exact hf z (weaken _ n (hn (Set.mem_range_self z)) z hz)

/-- A finite cover by joint kernels in a possibly noncommutative group forces
one pair of homomorphisms to vanish. Neumann's lemma replaces Haar measure. -/
theorem joint_kernel (f : Z → Additive G →+ A) (g : Z → Additive G →+ B)
    (cover : ∀ x, ∃ z, f z x = 0 ∧ g z x = 0) :
    ∃ z, ∀ x, f z x = 0 ∧ g z x = 0 := by
  classical
  let _ := Fintype.ofFinite Z
  let H (z : Z) := (f z).ker ⊓ (g z).ker
  have hcover : ⋃ z ∈ Finset.univ, (0 : Additive G) +ᵥ (H z : Set (Additive G)) = Set.univ := by
    simp only [zero_vadd]
    refine Set.iUnion₂_eq_univ_iff.mpr fun x => ?_
    obtain ⟨z, hf, hg⟩ := cover x
    exact ⟨z, Finset.mem_univ z, hf, hg⟩
  obtain ⟨z, _, hz⟩ := AddSubgroup.exists_finiteIndex_of_leftCoset_cover
    (g := fun _ => 0) (H := H) hcover
  refine ⟨z, fun x => ?_⟩
  obtain ⟨n, hn, _, hx⟩ := AddSubgroup.exists_nsmul_mem_of_index_ne_zero hz.index_ne_zero x
  change f z (n • x) = 0 ∧ g z (n • x) = 0 at hx
  simpa only [map_nsmul, nsmul_eq_zero_iff_right hn.ne'] using hx


end

section


variable {P G Z : Type*} [Group P] [Group G]

/-- A conjugator carrying one section image into the other can be corrected on
the right to lie in the geometric kernel. Then the sections agree elementwise. -/
theorem correct_conjugator (q : P →* G) (s t : G →* P)
    (hs : ∀ x, q (s x) = x) (ht : ∀ x, q (t x) = x)
    (g : P) (incl : ∀ x, g⁻¹ * t x * g ∈ s.range) :
    ∃ k ∈ q.ker, ∀ x, k⁻¹ * t x * k = s x := by
  refine ⟨g * (s (q g))⁻¹, ?_, fun x => ?_⟩
  · simp [MonoidHom.mem_ker, hs]
  obtain ⟨y, hy⟩ := incl x
  have hq := congrArg q hy
  simp only [map_mul, map_inv, hs, ht] at hq
  calc
    _ = s (q g) * (g⁻¹ * t x * g) * (s (q g))⁻¹ := by simp [mul_assoc]
    _ = s x := by rw [← hy, hq]; simp [mul_assoc]


end

theorem sec7_simultaneous_vanishing_proof {Z G A B : Type*} [Finite Z] [Group G] [AddCommGroup A]
    [AddCommGroup B] [IsAddTorsionFree A] [IsAddTorsionFree B] (r u : ℕ)
    (f : Z → Additive G →+ A) (g : Z → Additive G →+ B)
    (sepA : ∀ a : A, (∀ n : ℕ, ∃ b, a = r ^ n • b) → a = 0)
    (sepB : ∀ a : B, (∀ n : ℕ, ∃ b, a = u ^ n • b) → a = 0)
    (tests : ∀ (x : Additive G) (n : ℕ), ∃ z, (∃ a, f z x = r ^ n • a) ∧ ∃ b, g z x = u ^ n • b) :
    ∃ z, ∀ x : Additive G, f z x = 0 ∧ g z x = 0 := by
  apply joint_kernel
  intro x
  obtain ⟨z, hz⟩ := nested_choice (fun n z =>
    (∃ a, f z x = (r ^ n) • a) ∧ (∃ b, g z x = (u ^ n) • b)) (by
      rintro i j hij z ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      obtain ⟨k, hk⟩ := Nat.pow_dvd_pow r hij
      obtain ⟨l, hl⟩ := Nat.pow_dvd_pow u hij
      exact ⟨⟨k • a, by rw [ha, hk, mul_smul]⟩, ⟨l • b, by rw [hb, hl, mul_smul]⟩⟩)
    (tests x)
  exact ⟨z, sepA _ (fun n => (hz n).1), sepB _ (fun n => (hz n).2)⟩

theorem sec8_section_descent_proof {P G Z : Type*} [Group P] [Group G] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [ZeroDimensionalSpace P] [Finite Z]
    (q : P →* G) (s : G →* P) (t : Z → G →* P)
    (hs : ∀ x, q (s x) = x) (ht : ∀ z x, q (t z x) = x)
    (closed : IsClosed (s.range : Set P))
    (localPoint : ∀ U : OpenSubgroup P, s.range ≤ U.toSubgroup →
      ∃ z g, ∀ x, g⁻¹ * t z x * g ∈ U) :
    ∃ z, ∃ k ∈ q.ker, ∀ x, k⁻¹ * t z x * k = s x := by
  let _ : TopologicalSpace Z := ⊥
  let _ : DiscreteTopology Z := ⟨rfl⟩
  let I := {U : OpenSubgroup P // s.range ≤ U.toSubgroup}
  have : Nonempty I := ⟨⟨⊤, le_top⟩⟩
  let points (U : I) : Set (Z × P) := {w | ∀ x, w.2⁻¹ * t w.1 x * w.2 ∈ U.val}
  have hclosed (U : I) : IsClosed (points U) := by
    simp only [points, Set.ofPred_forall]
    refine isClosed_iInter fun x => ?_
    have hc : Continuous (fun z => t z x) := continuous_of_discreteTopology
    exact U.val.isClosed.preimage ((continuous_snd.inv.mul (hc.comp continuous_fst)).mul continuous_snd)
  have hdir : Directed (· ⊇ ·) points := by
    intro U V
    refine ⟨⟨U.val ⊓ V.val, le_inf U.property V.property⟩, ?_, ?_⟩
    · exact fun _ hw x => (hw x).1
    · exact fun _ hw x => (hw x).2
  have hne (U : I) : (points U).Nonempty := by
    obtain ⟨z, g, hz⟩ := localPoint U.val U.property
    exact ⟨(z, g), hz⟩
  obtain ⟨⟨z, g⟩, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    points hdir hne (fun U => (hclosed U).isCompact) hclosed
  refine ⟨z, correct_conjugator q s (t z) hs (ht z) g (fun x => ?_)⟩
  let H : ClosedSubgroup P := ⟨s.range, closed⟩
  change g⁻¹ * t z x * g ∈ H.toSubgroup
  rw [ProfiniteGrp.closedSubgroup_eq_sInf_open H]
  exact Subgroup.mem_sInf.mpr fun U hU => Set.mem_iInter.mp hg ⟨⟨U, hU.1⟩, hU.2⟩ x

end SectionConj
