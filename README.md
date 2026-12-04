# Netto's theorem

If `M` and `N` are non-empty smooth manifolds (real `C^∞`, without boundary, Hausdorff and second countable, modelled on `ℝ^m` and `ℝ^n` respectively) and `f : M → N` is a continuous bijection, then `m = n`. The map is not assumed smooth and its inverse is not assumed continuous; connectedness and compactness are not assumed. Non-emptiness is required, since the empty map between empty manifolds of different dimensions is a continuous bijection.

**Source:** Wikipedia, "Netto's theorem"; H. Sagan, *Space-Filling Curves*, Springer (1994), Theorem 1.3.
**Status:** verified, Tier 3.

## What is checked

`Theorems/Netto/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

The proof uses only charts, the Hausdorff property and second countability, not smoothness. Brouwer's fixed point theorem on the simplex (via Scarf's lemma) and invariance of domain are ported into `Theorems/Netto/Lib` from LeanPool (Brouwer from Math_XMUM; invariance of domain from ClassificationOfSurfaces by McCorvie and McCarthy, after Kai Lam's Mathlib PR 36770 and Tao). New here are the simplex-to-ball Brouwer step, the fact that there is no injection from a higher-dimensional ball into a lower-dimensional space, a cover by compact chart pieces, and a Baire category argument. Second countability gives countably many compact chart pieces covering `M`; their images cover `N`, so by Baire one has non-empty interior. Invariance of domain then rules out `m ≠ n` in both directions.

Main Mathlib lemmas: `nonempty_interior_of_iUnion_of_closed`, `countable_cover_nhds`, `ChartedSpace.locallyCompactSpace`, `OpenPartialHomeomorph.isOpen_image_of_subset_source`, `continuousOn_iff_isClosed`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
