import Mathlib

/-!
# Netto's theorem — statement B (Gauss)

Source (Wikipedia, "Netto's theorem"; Sagan, *Space-Filling Curves*, Thm 1.3):

> In mathematical analysis, **Netto's theorem** states that continuous bijections of smooth
> manifolds preserve dimension. That is, there does not exist a continuous bijection between
> two smooth manifolds of different dimension.

Mapping, one line per part of the quote (we follow the quote's second sentence, "there does
not exist", literally):

* "two smooth manifolds" → types `M`, `N` with a `ChartedSpace` on `EuclideanSpace ℝ (Fin m)`
  (resp. `Fin n`) and `IsManifold (𝓡 m) ∞ M` (C^∞ atlas, model without boundary),
  plus `T2Space` and `SecondCountableTopology` (Hausdorff, second countable).
* "of dimension m / n" → the model space is `ℝ^m` / `ℝ^n` (`EuclideanSpace ℝ (Fin m)`).
* "of different dimension" → `m ≠ n`; either may be the larger.
* manifolds non-empty (issue note) → explicit points `x₀ : M`, `y₀ : N`.
* "continuous" → `Continuous f` for the manifold topologies; not smooth, inverse not assumed
  continuous.
* "bijection" → `Function.Bijective f`.
* "there does not exist" → `¬ ∃ f : M → N, …`.

Universe note: `M`, `N : Type`. A second-countable manifold modelled on `ℝ^m` has at most
continuum many points, so it is homeomorphic (and diffeomorphic, by transport) to one in
`Type`; nothing is lost.
-/

open scoped Manifold ContDiff

namespace TuriMath.Netto.B

/-- Netto's theorem: there is no continuous bijection between two non-empty
(Hausdorff, second-countable, C^∞, boundaryless) smooth manifolds of different dimension. -/
def Statement : Prop :=
  ∀ (m n : ℕ), m ≠ n →
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M] [SecondCountableTopology M]
    (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] [SecondCountableTopology N],
    ∀ (_x₀ : M) (_y₀ : N),
      ¬ ∃ f : M → N, Continuous f ∧ Function.Bijective f

/-! ## Sanity section -/

/-- All hypotheses can hold at once: `ℝ^1` and `ℝ^2` are non-empty, Hausdorff,
second-countable smooth manifolds of dimensions 1 ≠ 2. -/
example : (1 : ℕ) ≠ 2 ∧
    IsManifold (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1)) ∧ T2Space (EuclideanSpace ℝ (Fin 1)) ∧
    SecondCountableTopology (EuclideanSpace ℝ (Fin 1)) ∧ Nonempty (EuclideanSpace ℝ (Fin 1)) ∧
    IsManifold (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2)) ∧ T2Space (EuclideanSpace ℝ (Fin 2)) ∧
    SecondCountableTopology (EuclideanSpace ℝ (Fin 2)) ∧ Nonempty (EuclideanSpace ℝ (Fin 2)) :=
  ⟨by decide, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Concrete case m = 0, n = 1: `ℝ^0` is a single point and `ℝ^1` is not, so there is
no bijection at all, continuous or not. This is the conclusion of `Statement` at
`M = ℝ^0`, `N = ℝ^1`. -/
example : ¬ ∃ f : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 1),
    Continuous f ∧ Function.Bijective f := by
  rintro ⟨f, -, -, hsurj⟩
  obtain ⟨a, ha⟩ := hsurj (EuclideanSpace.single 0 1)
  obtain ⟨b, hb⟩ := hsurj 0
  have hab : a = b := Subsingleton.elim a b
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) (ha.symm.trans (hab ▸ hb))
  simp at h

/-- The hypothesis `m ≠ n` is needed: for m = n = 1 the identity of `ℝ^1` is a
continuous bijection. -/
example : ∃ f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
    Continuous f ∧ Function.Bijective f :=
  ⟨id, continuous_id, Function.bijective_id⟩

section EmptyCounterexample

/-- The empty type carries the empty atlas on `ℝ^0` ... -/
local instance emptyCharted0 : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty :=
  ChartedSpace.empty _ _

/-- ... and on `ℝ^1`. -/
local instance emptyCharted1 : ChartedSpace (EuclideanSpace ℝ (Fin 1)) Empty :=
  ChartedSpace.empty _ _

/-- Non-emptiness is needed: the empty type is a smooth manifold of dimension 0 and of
dimension 1, and the empty map is a continuous bijection between the two. -/
example : IsManifold (𝓡 0) ∞ Empty ∧ IsManifold (𝓡 1) ∞ Empty ∧
    ∃ f : Empty → Empty, Continuous f ∧ Function.Bijective f :=
  ⟨IsManifold.empty _, IsManifold.empty _, id, continuous_id, Function.bijective_id⟩

end EmptyCounterexample

end TuriMath.Netto.B
