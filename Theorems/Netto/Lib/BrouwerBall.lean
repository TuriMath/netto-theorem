import Mathlib
import Theorems.Netto.Lib.Brouwer

/-!
# Brouwer's fixed point theorem for the closed unit ball of `ℝ^d`

Derived from Brouwer's theorem on the standard simplex (`Brouwer`, ported from LeanPool, itself
from Math_XMUM) by a retraction argument: the ball is the image of the simplex under an affine
map `ψ` with a continuous section `σ` over the ball.
-/

open Metric

namespace TuriMath.Netto

variable {d : ℕ}

/-- Affine map from the simplex coordinates onto `ℝ^d`. -/
noncomputable def simpToE (d : ℕ) (x : Fin (d + 1) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => (2 * d + 1) * x j.succ - 1)

/-- Barycentric section. -/
noncomputable def sectE (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) (1 - ∑ j : Fin d, (y j + 1) / (2 * d + 1)) (fun j => (y j + 1) / (2 * d + 1))

/-- Radial retraction onto the closed unit ball. -/
noncomputable def radRet (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / max 1 ‖y‖) • y

lemma continuous_radRet : Continuous (radRet (d := d)) := by
  unfold radRet
  have : ∀ y : EuclideanSpace ℝ (Fin d), max 1 ‖y‖ ≠ 0 := fun y =>
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  fun_prop (disch := exact this _)

lemma norm_radRet_le (y : EuclideanSpace ℝ (Fin d)) : ‖radRet y‖ ≤ 1 := by
  unfold radRet
  have h0 : 0 < max 1 ‖y‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [norm_smul, norm_div, norm_one, Real.norm_of_nonneg h0.le, one_div, inv_mul_le_iff₀ h0]
  simpa using le_max_right 1 ‖y‖

lemma radRet_of_norm_le {y : EuclideanSpace ℝ (Fin d)} (h : ‖y‖ ≤ 1) : radRet y = y := by
  unfold radRet
  rw [max_eq_left h]; simp

lemma continuous_simpToE : Continuous (simpToE d) := by
  unfold simpToE
  fun_prop

lemma continuous_sectE : Continuous (sectE d) := by
  unfold sectE
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; fun_prop
  · simp only [Fin.cons_succ]; fun_prop

lemma abs_coord_le (y : EuclideanSpace ℝ (Fin d)) (hy : ‖y‖ ≤ 1) (j : Fin d) : |y j| ≤ 1 := by
  have := PiLp.norm_apply_le y j
  rw [Real.norm_eq_abs] at this
  linarith

lemma sectE_mem {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ 1) :
    sectE d y ∈ stdSimplex ℝ (Fin (d + 1)) := by
  have hS : (0 : ℝ) < 2 * d + 1 := by positivity
  have hc : ∀ j : Fin d, 0 ≤ (y j + 1) / (2 * d + 1) := fun j =>
    div_nonneg (by linarith [(abs_le.1 (abs_coord_le y hy j)).1]) hS.le
  have hsum : ∑ j : Fin d, (y j + 1) / (2 * d + 1) ≤ 1 := by
    rw [← Finset.sum_div, div_le_one hS]
    have : ∀ j ∈ Finset.univ, y j + 1 ≤ (2 : ℝ) := fun j _ => by
      linarith [(abs_le.1 (abs_coord_le y hy j)).2]
    calc ∑ j : Fin d, (y j + 1) ≤ ∑ _j : Fin d, (2 : ℝ) := Finset.sum_le_sum this
      _ = 2 * d := by simp [mul_comm]
      _ ≤ 2 * d + 1 := by linarith
  refine ⟨fun i => ?_, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [sectE, Fin.cons_zero]; linarith
    · simp only [sectE, Fin.cons_succ]; exact hc j
  · rw [Fin.sum_univ_succ]
    simp [sectE]

lemma simpToE_sectE (y : EuclideanSpace ℝ (Fin d)) : simpToE d (sectE d y) = y := by
  have hS : (2 * d + 1 : ℝ) ≠ 0 := by positivity
  ext j
  simp [simpToE, sectE]
  field_simp
  ring

/-- **Brouwer's fixed point theorem for the closed unit ball of `ℝ^d`.** -/
theorem brouwer_ball (f : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → closedBall 0 1)
    (hf : Continuous f) : ∃ x, f x = x := by
  let F : stdSimplex ℝ (Fin (d + 1)) → stdSimplex ℝ (Fin (d + 1)) := fun x =>
    ⟨sectE d (f ⟨radRet (simpToE d x.1), by simpa using norm_radRet_le _⟩).1,
      sectE_mem (mem_closedBall_zero_iff.1 (f _).2)⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_sectE.comp (continuous_subtype_val.comp (hf.comp ?_))
    refine Continuous.subtype_mk ?_ _
    exact continuous_radRet.comp (continuous_simpToE.comp continuous_subtype_val)
  obtain ⟨x, hx⟩ := Brouwer (n := Nat.succPNat d) F hF
  set b := f ⟨radRet (simpToE d x.1), by simpa using norm_radRet_le _⟩ with hb
  have h1 : simpToE d x.1 = b.1 := by
    have := congrArg (fun z : stdSimplex ℝ (Fin (d + 1)) => simpToE d z.1) hx
    simpa [F, simpToE_sectE] using this.symm
  have hbn : ‖b.1‖ ≤ 1 := mem_closedBall_zero_iff.1 b.2
  have h2 : radRet (simpToE d x.1) = b.1 := by rw [h1, radRet_of_norm_le hbn]
  refine ⟨b, ?_⟩
  have : (⟨radRet (simpToE d x.1), by simpa using norm_radRet_le _⟩ : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) = b :=
    Subtype.ext h2
  calc f b = f ⟨radRet (simpToE d x.1), by simpa using norm_radRet_le _⟩ := by rw [this]
    _ = b := hb.symm

end TuriMath.Netto
