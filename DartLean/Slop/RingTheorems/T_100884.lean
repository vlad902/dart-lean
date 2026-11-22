module

public import DartLean.RingProperties.P_41.Def
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.Regular.BaerRegularDedekindFiniteHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100884` — Baer ∧ regular ∧ Dedekind finite ⟹ simple-injective (both sides)

Unit regular rings are regular and Dedekind finite, so this contains Baer ∧ unit regular ⟹
simple-injective.

**Proof.**  The project's own proof (no source found; see `T_100883`).  Let `f : T → R` be
left-linear on a left ideal `T` with simple image.  By regularity the image is `R e` with `e`
idempotent and `R e` minimal.  `BaerRegularDF.exists_central_semisimple` (the engine of
`T_100883`) gives a central idempotent `c` with `R e ⊆ R c` and `R c` a semisimple left module.
Then `A = T ∩ R c` has a complement `B` inside `R c`, so `A ⊕ (B ⊕ R(1 - c)) = R`; define `g` as
`f` on `A` and `0` on `B ⊕ R(1 - c)`.  For `t ∈ T`, `t = c t + (1 - c) t` with `c t ∈ A` and
`(1 - c) t = t (1 - c) ∈ R (1 - c)`, so `g t = f (c t) = c f(t) = f(t)` since `f(t) ∈ R e ⊆ R c`
(`BaerRegularDF.exists_extension`).  The right-hand version is the left one for `Rᵐᵒᵖ`, all three
hypotheses being two-sided. -/

variable {R : Type u} [Ring R]

/-- **`T_100884`** (DaRT row `0:7 ∧ 0:14 ∧ 0:41 ⟹ 2:107`): a Baer, von Neumann regular,
Dedekind-finite ring is left simple-injective. -/
@[dart_ring_theorem]
theorem T_100884 : P_7 R ∧ P_14 R ∧ P_41 R → P_107.left R := by
  rintro ⟨h7, h14, h41⟩ T f hs
  have : IsDedekindFiniteMonoid R := h41
  exact BaerRegularDF.exists_extension h14
    (fun S => (P7.isCompl_iff_eq_span _).mp (h7 S)) T f hs

/-- The mirror (`0:7 ∧ 0:14 ∧ 0:41 ⟹ 3:107`), applied by the engine since the row is
`symmetric: false`. -/
theorem T_100884_right : P_7 R ∧ P_14 R ∧ P_41 R → P_107.right R := by
  rw [SymmetricRingProperty.symmetric_iff' R P_7, SymmetricRingProperty.symmetric_iff' R P_14,
    SymmetricRingProperty.symmetric_iff' R P_41]
  exact T_100884 (R := Rᵐᵒᵖ)

end DartLean
