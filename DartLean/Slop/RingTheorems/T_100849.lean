module

public import DartLean.RingProperties.P_41.Def
public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.RingProperties.P_177.Def
public import DartLean.Slop.Regular.SemiArtinianSeparativeHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100849` — a semi-Artinian Dedekind-finite ring is stably finite

**Proof sketch.**
1. A right semi-Artinian ring is strongly separative, in particular separative: the monoid `V(R)`
   of isoclasses of finitely generated projective right modules satisfies
   `2x = x + y = 2y ⟹ x = y` (G. Baccella, *Exchange property and the natural preorder between
   simple modules over semi-Artinian rings*, J. Algebra **253** (2002) 133–166, Theorem 1.6).
2. A Dedekind-finite separative ring is stably finite (P. Ara, K. R. Goodearl, K. C. O'Meara,
   E. Pardo, *Separative cancellation for projective modules over exchange rings*, Israel J. Math.
   **105** (1998) 105–137, Proposition 2.3).  If `Rⁿ ≅ Rⁿ ⊕ C`, separative cancellation
   (AGOP Lemma 2.1) cancels `(n - 1)R`, so `R ≅ R ⊕ C`; then `R = eR ⊕ (1 - e)R` with `eR ≅ R`
   gives `yx = 1`, `xy = e`, and Dedekind finiteness forces `e = 1`, `C = 0`.

**Formalization.**  `DartLean/Slop/Regular/SemiArtinianSeparativeHelpers.lean` builds the monoid `V(R)` of
isoclasses of finitely generated projective left modules, proves it is a refinement monoid over an
exchange ring (Warfield's exchange argument; `End(A)` is exchange by a corner argument from
`Mₙ(R)`), proves AGOP Proposition 1.4 (isomorphisms modulo `I` lift up to summands in `V(I)`), and
runs Baccella's Loewy induction as a Zorn induction over left ideals `I` with `V(I)` separative.
The extension step is Brookfield's proof of AGOP Theorem 4.5
(`DartLean/Slop/Regular/SeparativeMonoidHelpers.lean`); the layer `K / I` is simple, so `P / I P` is
semisimple of finite length for `P = K P` and cancels (TauCeti's Krull–Schmidt cancellation).
`P_41` and `P_42` are symmetric, so the right-hand rule is the left-handed core applied to `Rᵐᵒᵖ`.

**Citation.**  `T_100849/CITE.yaml` (Baccella 2002, Theorem 1.6, DaRT's `PUB_000321`) and
`T_100849/CITE_2.yaml` (AGOP 1998, Proposition 2.3, `T_100849/PUB.yaml`). -/

namespace T100849

end T100849

/-- **`T_100849`**: semi-Artinian (right) ∧ Dedekind finite ⟹ stably finite. -/
@[dart_ring_theorem]
theorem T_100849 {R : Type u} [Ring R] (h : P_177.right R ∧ P_41 R) : P_42 R :=
  (SymmetricRingProperty.symmetric_iff R P_42).mpr
    (DartLean.SemiArtSep.isStablyFiniteRing_of_semiArtinian (R := Rᵐᵒᵖ) h.1
      ((SymmetricRingProperty.symmetric_iff R P_41).mp h.2))

/-- Mirror of `T_100849`: semi-Artinian (left) ∧ Dedekind finite ⟹ stably finite. -/
theorem T_100849_left {R : Type u} [Ring R] (h : P_177.left R ∧ P_41 R) : P_42 R :=
  DartLean.SemiArtSep.isStablyFiniteRing_of_semiArtinian h.1 h.2

end DartLean
