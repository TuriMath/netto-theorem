import Mathlib

/-!
# Netto's theorem: statement A (Noether, Formalizer A)

Source (TuriMath/netto-theorem#1, quoting Wikipedia "Netto's theorem", after Sagan,
*Space-Filling Curves*, Thm 1.3):

> In mathematical analysis, Netto's theorem states that continuous bijections of smooth manifolds
> preserve dimension. That is, there does not exist a continuous bijection between two smooth
> manifolds of different dimension.
-/

open scoped Manifold ContDiff

namespace TuriMath.Netto.A

universe u v

/-- **Netto's theorem.** A continuous bijection between non-empty smooth manifolds forces their
dimensions to agree.

Mapping from the source quote to the Lean, one line each:
* "smooth manifold" (first): `M : Type u` with a topology, charts into `EuclideanSpace ℝ (Fin m)`
  (`ChartedSpace`), C^∞ transition maps for the boundaryless model `𝓡 m` (`IsManifold (𝓡 m) ∞ M`),
  Hausdorff (`T2Space`) and second countable (`SecondCountableTopology`).
* "smooth manifold" (second): the same for `N : Type v`, modelled on `EuclideanSpace ℝ (Fin n)`.
* "dimension": the `m`, `n : ℕ` of the models ℝ^m, ℝ^n. ℕ because a dimension is a natural number;
  `m` and `n` are independent, either may be the larger.
* non-empty: `[Nonempty M]`, `[Nonempty N]`. Issue #1, notes for formalizers: the empty manifold
  has every dimension, and the empty map is a continuous bijection, so the quote means non-empty.
* "continuous": `Continuous f` for the manifold topologies. Not smooth; inverse not assumed continuous.
* "bijection": `Function.Bijective f`, as a plain function.
* "preserve dimension" / "there does not exist ... of different dimension": the conclusion `m = n`.
* Not assumed (the source does not): connectedness, compactness, orientability, a metric.
* Universes: `M` and `N` live in arbitrary, independent universes `u`, `v`.
-/
def Statement : Prop :=
  ∀ (m n : ℕ) (M : Type u) (N : Type v)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [Nonempty M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    [T2Space N] [SecondCountableTopology N] [Nonempty N]
    (f : M → N), Continuous f → Function.Bijective f → m = n

/-! ## Sanity section

The hypotheses of `Statement` can all hold at once. -/

/-- All hypotheses hold together, with `M = N = ℝ²` and `f = id`. -/
example :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M)
      (_ : IsManifold (𝓡 2) ∞ M) (_ : T2Space M) (_ : SecondCountableTopology M) (_ : Nonempty M)
      (f : M → M), Continuous f ∧ Function.Bijective f :=
  ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, id, continuous_id, Function.bijective_id⟩

/-- The manifold hypotheses (everything except the map) hold together for two different
dimensions, `M = ℝ¹` and `N = ℝ²`; the content of the theorem is that no continuous bijection
`M → N` then exists. -/
example :
    ∃ (M N : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) M)
      (_ : IsManifold (𝓡 1) ∞ M) (_ : T2Space M) (_ : SecondCountableTopology M) (_ : Nonempty M)
      (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) N)
      (_ : IsManifold (𝓡 2) ∞ N) (_ : T2Space N) (_ : SecondCountableTopology N)
      (_ : Nonempty N), (1 : ℕ) ≠ 2 :=
  ⟨EuclideanSpace ℝ (Fin 1), EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, by decide⟩

/-- The `Statement` instantiates at concrete manifolds: for the identity of ℝ² it yields `2 = 2`. -/
example (h : Statement.{0, 0}) : (2 : ℕ) = 2 :=
  h 2 2 (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) id continuous_id
    Function.bijective_id

end TuriMath.Netto.A
