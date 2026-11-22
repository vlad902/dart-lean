module

public import DartLean.Slop.Rings.R_138.MaximalIdeal
public import DartLean.Attributes

@[expose] public section

namespace DartLean

open MvPolynomial

/-! ### `A = B_M`

`M_138_isMaximal` (Nishimura's Lemma 1.3) is proved in
`DartLean/Slop/Rings/R_138/MaximalIdeal.lean`; the construction itself lives in
`DartLean/Slop/Rings/R_138/Construction.lean`. -/

instance M_138_isPrime : M_138.IsPrime := M_138_isMaximal.isPrime

/-- **DART's `RING_000138`**: `A = B_M`, Nishimura's two-dimensional Nagata normal local domain
that is not analytically normal (hence not quasi-excellent).

Jun-ichi Nishimura, *A few examples of local rings, I*, Kyoto J. Math. **52** (2012) 51–87,
Example 2.5 (p. 64) with `K₀ = ℚ`, `n = 3`, `F(Z₁,Z₂) = Z₁Z₂`, on top of the §1 machine.
The choices §1 leaves free are pinned: `P = N ∖ {0}`, `ε_k = ν_k = k`, and a Heitmann numbering
`ρ : ℕ ↠ P` chosen by `exists_numbering_138` (used only through its specification); see
`Construction.lean`. Theorem 1.4 (p. 59) holds for every admissible choice, so no DART cell
depends on them. -/
@[implicit_reducible]
noncomputable def R_138 := Localization.AtPrime M_138

noncomputable instance : CommRing R_138 :=
  inferInstanceAs (CommRing (Localization.AtPrime M_138))

instance : IsLocalRing R_138 := inferInstanceAs (IsLocalRing (Localization.AtPrime M_138))

instance : IsDomain R_138 := inferInstanceAs (IsDomain (Localization.AtPrime M_138))

instance : Nontrivial R_138 := inferInstanceAs (Nontrivial (Localization.AtPrime M_138))

/-! ### DART's recorded subsets and dimensions -/

attribute [dart_ring] R_138

end DartLean
