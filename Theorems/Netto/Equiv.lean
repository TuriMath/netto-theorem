import Theorems.Netto.A
import Theorems.Netto.B

/-!
# Netto: A ↔ B

Matching the two statements: A concludes `m = n` from a continuous bijection (with `Nonempty`
instances); B assumes `m ≠ n` and a point in each manifold, and concludes no such bijection exists.
B lives in `Type`, so we compare with A at universes `0, 0`.
-/

open scoped Manifold ContDiff

namespace TuriMath.Netto

theorem equiv : A.Statement.{0, 0} ↔ B.Statement := by
  constructor
  · intro h m n hmn M _ _ _ _ _ N _ _ _ _ _ x₀ y₀ ⟨f, hf, hb⟩
    have : Nonempty M := ⟨x₀⟩
    have : Nonempty N := ⟨y₀⟩
    exact hmn (h m n M N f hf hb)
  · intro h m n M N _ _ _ _ _ hM _ _ _ _ _ hN f hf hb
    by_contra hmn
    obtain ⟨x₀⟩ := hM
    obtain ⟨y₀⟩ := hN
    exact h m n hmn M N x₀ y₀ ⟨f, hf, hb⟩

end TuriMath.Netto
