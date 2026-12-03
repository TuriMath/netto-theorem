import Mathlib

/-!
# Countable compact chart cover, and a continuity lemma for inverses on compact sets
-/

open Metric Set

namespace TuriMath.Netto

universe u

/-- A second-countable charted space over `ℝ^m` is a countable union of compact sets, each
inside the source of a chart. -/
theorem exists_compact_chart_cover (m : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [SecondCountableTopology M] :
    ∃ (ι : Type u) (_ : Countable ι) (x : ι → M) (K : ι → Set M), (∀ i, IsCompact (K i)) ∧
      (∀ i, K i ⊆ (chartAt (EuclideanSpace ℝ (Fin m)) (x i)).source) ∧ ⋃ i, K i = univ := by
  set E := EuclideanSpace ℝ (Fin m)
  have hr : ∀ p : M, ∃ r : ℝ, 0 < r ∧ closedBall (chartAt E p p) r ⊆ (chartAt E p).target := by
    intro p
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (chartAt E p).open_target _
      ((chartAt E p).map_source (mem_chart_source E p))
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hb⟩
  choose r hr0 hrt using hr
  let O : M → Set M := fun p => (chartAt E p).symm '' ball (chartAt E p p) (r p)
  have hO : ∀ p, O p ∈ nhds p := by
    intro p
    refine IsOpen.mem_nhds ?_ ⟨chartAt E p p, mem_ball_self (hr0 p), ?_⟩
    · exact (chartAt E p).isOpen_image_symm_of_subset_target isOpen_ball
        (ball_subset_closedBall.trans (hrt p))
    · exact (chartAt E p).left_inv (mem_chart_source E p)
  obtain ⟨s, hs, hcov⟩ := countable_cover_nhds hO
  haveI : Countable s := hs.to_subtype
  refine ⟨s, inferInstance, fun i => i.1, fun i => (chartAt E i.1).symm '' closedBall (chartAt E i.1 i.1) (r i.1), ?_, ?_, ?_⟩
  · intro i
    exact (isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt E i.1).continuousOn_symm.mono (hrt i.1))
  · intro i
    rintro _ ⟨z, hz, rfl⟩
    exact (chartAt E i.1).map_target (hrt i.1 hz)
  · refine eq_univ_of_forall fun p => ?_
    have : p ∈ ⋃ q ∈ s, O q := by rw [hcov]; trivial
    simp only [mem_iUnion] at this ⊢
    obtain ⟨q, hq, hp⟩ := this
    exact ⟨⟨q, hq⟩, image_mono ball_subset_closedBall hp⟩

/-- A continuous injection restricted to a compact set has a continuous inverse on its image. -/
theorem continuousOn_invFun_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [Nonempty X] {f : X → Y} (hc : Continuous f) (hi : Function.Injective f) {K : Set X}
    (hK : IsCompact K) : ContinuousOn (Function.invFun f) (f '' K) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨f '' (C ∩ K), ?_, ?_⟩
  · exact ((hK.inter_left hC).image hc).isClosed
  · ext y
    constructor
    · rintro ⟨hyC, ⟨k, hk, rfl⟩⟩
      rw [mem_preimage, Function.leftInverse_invFun hi k] at hyC
      exact ⟨⟨k, ⟨hyC, hk⟩, rfl⟩, ⟨k, hk, rfl⟩⟩
    · rintro ⟨⟨k, ⟨hkC, hk⟩, rfl⟩, hy⟩
      refine ⟨?_, hy⟩
      rw [mem_preimage, Function.leftInverse_invFun hi k]; exact hkC

end TuriMath.Netto
