import Theorems.Netto.A
import Theorems.Netto.Lib.NoInjection
import Theorems.Netto.Lib.Cover

/-!
# Netto's theorem: proof

Both cases reduce to `no_injection_lower` (invariance of domain): no continuous injection from a
non-empty open subset of `ℝ^a` into `ℝ^b` with `b < a`.

* `m < n`: `M` is a countable union of compact sets `K i`; the images `f '' K i` are compact (so
  closed) and cover `N`; by Baire one has interior; there `f⁻¹` (continuous on `f '' K i`, since
  `K i` is compact) read in charts is a continuous injection of an open set of `ℝ^n` into `ℝ^m`.
* `n < m`: `N` is a countable union of compact chart sets `K j`; the sets `f⁻¹ '' K j` are closed
  and cover `M`; by Baire one has interior; there `f` read in charts is a continuous injection of
  an open set of `ℝ^m` into `ℝ^n`.
-/

open Metric Set

namespace TuriMath.Netto

universe u v

section
variable {m n : ℕ} {M : Type u} {N : Type v}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [T2Space M]
  [SecondCountableTopology M] [Nonempty M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [T2Space N]
  [SecondCountableTopology N] [Nonempty N]

theorem no_bij_lt (h : m < n) (f : M → N) (hc : Continuous f) (hb : Function.Bijective f) :
    False := by
  haveI : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) N
  obtain ⟨ι, _, x, K, hKc, hKs, hKU⟩ := exists_compact_chart_cover m M
  have hcl : ∀ i, IsClosed (f '' K i) := fun i => ((hKc i).image hc).isClosed
  have hU : ⋃ i, f '' K i = univ := by
    rw [← Set.image_iUnion, hKU, Set.image_univ, hb.2.range_eq]
  obtain ⟨i, y, hy⟩ := nonempty_interior_of_iUnion_of_closed hcl hU
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) y
  set c := chartAt (EuclideanSpace ℝ (Fin m)) (x i)
  set W := interior (f '' K i) ∩ φ.source with hW
  have hWo : IsOpen W := isOpen_interior.inter φ.open_source
  have hWs : W ⊆ φ.source := inter_subset_right
  have hyW : y ∈ W := ⟨hy, mem_chart_source _ y⟩
  have hUo : IsOpen (φ '' W) := φ.isOpen_image_of_subset_source hWo hWs
  have hfinv : ContinuousOn (Function.invFun f) (f '' K i) :=
    continuousOn_invFun_image hc hb.1 (hKc i)
  have hsurj := Function.rightInverse_invFun hb.2
  have hinj := Function.leftInverse_invFun hb.1
  have hWK : W ⊆ f '' K i := inter_subset_left.trans interior_subset
  have hmaps : MapsTo φ.symm (φ '' W) W := by
    rintro _ ⟨w, hw, rfl⟩
    show φ.symm (φ w) ∈ W
    rwa [φ.left_inv (hWs hw)]
  have hfK : ∀ z ∈ φ '' W, Function.invFun f (φ.symm z) ∈ K i := by
    intro z hz
    obtain ⟨k, hk, hkz⟩ := hWK (hmaps hz)
    rw [← hkz, hinj k]; exact hk
  refine no_injection_lower n m h (φ '' W) hUo ⟨_, mem_image_of_mem φ hyW⟩
    (fun z => c (Function.invFun f (φ.symm z))) ?_ ?_
  · refine (c.continuousOn.mono (hKs i)).comp ?_ (fun z hz => hfK z hz)
    refine (hfinv.comp (φ.continuousOn_symm.mono ?_) (fun z hz => hWK (hmaps hz)))
    rintro _ ⟨w, hw, rfl⟩
    exact φ.map_source (hWs hw)
  · intro z hz z' hz' hzz
    have h1 := c.injOn (hKs i (hfK z hz)) (hKs i (hfK z' hz')) hzz
    have h2 : φ.symm z = φ.symm z' := by
      rw [← hsurj (φ.symm z), ← hsurj (φ.symm z'), h1]
    have hzt : z ∈ φ.target := by
      obtain ⟨w, hw, rfl⟩ := hz; exact φ.map_source (hWs hw)
    have hzt' : z' ∈ φ.target := by
      obtain ⟨w, hw, rfl⟩ := hz'; exact φ.map_source (hWs hw)
    exact φ.symm.injOn hzt hzt' h2

theorem no_bij_gt (h : n < m) (f : M → N) (hc : Continuous f) (hb : Function.Bijective f) :
    False := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin m)) M
  obtain ⟨ι, _, x, K, hKc, hKs, hKU⟩ := exists_compact_chart_cover n N
  have hcl : ∀ i, IsClosed (f ⁻¹' K i) := fun i => (hKc i).isClosed.preimage hc
  have hU : ⋃ i, f ⁻¹' K i = univ := by rw [← Set.preimage_iUnion, hKU, Set.preimage_univ]
  obtain ⟨i, p, hp⟩ := nonempty_interior_of_iUnion_of_closed hcl hU
  set c := chartAt (EuclideanSpace ℝ (Fin m)) p
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) (x i)
  set W := interior (f ⁻¹' K i) ∩ c.source with hW
  have hWo : IsOpen W := isOpen_interior.inter c.open_source
  have hWs : W ⊆ c.source := inter_subset_right
  have hpW : p ∈ W := ⟨hp, mem_chart_source _ p⟩
  have hUo : IsOpen (c '' W) := c.isOpen_image_of_subset_source hWo hWs
  have hWK : ∀ w ∈ W, f w ∈ K i := fun w hw => (interior_subset hw.1 : w ∈ f ⁻¹' K i)
  have hmaps : MapsTo c.symm (c '' W) W := by
    rintro _ ⟨w, hw, rfl⟩
    show c.symm (c w) ∈ W
    rwa [c.left_inv (hWs hw)]
  have hzt : ∀ z ∈ c '' W, z ∈ c.target := by
    rintro _ ⟨w, hw, rfl⟩; exact c.map_source (hWs hw)
  refine no_injection_lower m n h (c '' W) hUo ⟨_, mem_image_of_mem c hpW⟩
    (fun z => φ (f (c.symm z))) ?_ ?_
  · refine (φ.continuousOn.mono (hKs i)).comp (hc.comp_continuousOn (c.continuousOn_symm.mono hzt))
      (fun z hz => hWK _ (hmaps hz))
  · intro z hz z' hz' hzz
    have h1 := φ.injOn (hKs i (hWK _ (hmaps hz))) (hKs i (hWK _ (hmaps hz'))) hzz
    exact c.symm.injOn (hzt z hz) (hzt z' hz') (hb.1 h1)
end

/-- **Netto's theorem.** -/
theorem main : A.Statement.{u, v} := by
  intro m n M N _ _ _ _ _ _ _ _ _ _ _ _ f hc hb
  by_contra hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact no_bij_lt h f hc hb
  · exact no_bij_gt h f hc hb

end TuriMath.Netto
