import Mathlib
import Theorems.Netto.Lib.InvarianceOfDomain

/-!
# No continuous injection from a higher-dimensional open set into a lower-dimensional space
-/

open Metric

namespace TuriMath.Netto

/-- Include `ℝ^b` into `ℝ^a` as the first `b` coordinates (the rest are zero). -/
noncomputable def incl (a b : ℕ) (z : EuclideanSpace ℝ (Fin b)) : EuclideanSpace ℝ (Fin a) :=
  (EuclideanSpace.equiv (Fin a) ℝ).symm (fun i => if h : i.val < b then z ⟨i.val, h⟩ else 0)

lemma incl_injective (a b : ℕ) (hba : b ≤ a) : Function.Injective (incl a b) := by
  intro z w h
  ext ⟨i, hi⟩
  have := congrFun (congrArg (EuclideanSpace.equiv (Fin a) ℝ) h) ⟨i, lt_of_lt_of_le hi hba⟩
  simpa [incl, hi] using this

lemma continuous_incl (a b : ℕ) : Continuous (incl a b) := by
  unfold incl
  refine (EuclideanSpace.equiv (Fin a) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  by_cases h : i.val < b
  · simp only [h, dif_pos]
    exact (continuous_apply _).comp (EuclideanSpace.equiv (Fin b) ℝ).continuous
  · simp only [h, dif_neg, not_false_eq_true]; exact continuous_const

/-- There is no continuous injection from a non-empty open subset of `ℝ^a` into `ℝ^b` when
`b < a`. -/
theorem no_injection_lower (a b : ℕ) (hba : b < a) (U : Set (EuclideanSpace ℝ (Fin a)))
    (hU : IsOpen U) (hne : U.Nonempty) (g : EuclideanSpace ℝ (Fin a) → EuclideanSpace ℝ (Fin b))
    (hc : ContinuousOn g U) (hi : Set.InjOn g U) : False := by
  set G : EuclideanSpace ℝ (Fin a) → EuclideanSpace ℝ (Fin a) := fun x => incl a b (g x)
  have hGc : ContinuousOn G U := (continuous_incl a b).comp_continuousOn hc
  have hGi : Set.InjOn G U := fun x hx y hy h => hi hx hy (incl_injective a b hba.le h)
  have hopen := invariance_of_domain a G U hU hGc hGi
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (G x) ⟨x, hx, rfl⟩
  set k : Fin a := ⟨b, hba⟩
  set p := EuclideanSpace.single k (ε / 2) + G x
  have hp : p ∈ G '' U := hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [p, add_sub_cancel_right]; rw [EuclideanSpace.single, PiLp.norm_single]
    rw [Real.norm_of_nonneg (by positivity)]; linarith)
  obtain ⟨y, -, hy⟩ := hp
  have h1 := congrFun (congrArg (EuclideanSpace.equiv (Fin a) ℝ) hy) k
  have h2 : G y k = 0 := by simp [G, incl, k]
  have h3 : G x k = 0 := by simp [G, incl, k]
  simp [p, h3, h2] at h1
  linarith

end TuriMath.Netto
