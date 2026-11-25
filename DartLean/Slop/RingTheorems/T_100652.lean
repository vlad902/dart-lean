module

public import DartLean.Slop.Injectivity.InjectiveDirectlyFiniteStablyFinite
public import DartLean.RingProperties.P_41.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100652` — right quasi-continuous ∧ Dedekind finite ⟹ stably finite

**Citation** (`T_100652/CITE.yaml`, local `PUB.yaml`): S. H. Mohamed, B. J. Müller,
*Continuous and Discrete Modules*, LMS Lecture Note Series 147, CUP (1990), Lemma 2.28 (2):
a quasi-continuous module is directly finite iff its injective hull is (also G. F. Birkenmeier,
J. K. Park, S. T. Rizvi, *Extensions of Rings and Modules*, Birkhäuser (2013),
Lemma 2.2.10 (ii)).  The passage "directly finite injective hull ⟹ stably finite" is a
standard argument (K. R. Goodearl, *Ring Theory: Nonsingular Rings and Modules*, Marcel
Dekker (1976), Cor. 6.21 with Lemma 6.9).

**Proof** (left-handed, `T_100652_left`).  Let `E` be the injective hull of `_R R`.
1. `E` is directly finite (Mohamed–Müller 2.28 (2), `QuasiContIC.modDF_hull`).
2. A directly finite injective hull of `_R R` makes `R` stably finite
   (`InjectiveStablyFinite.isStablyFiniteRing_of_modDF`, in
   `Slop/Injectivity/InjectiveDirectlyFiniteStablyFinite.lean`: `End E ⧸ J` is unit-regular,
   so `End(Eⁿ) ≅ Mₙ(End E)` is Dedekind finite, and `A B = 1` in `Mₙ(R)` lifts to `Eⁿ`).
-/

namespace QCStablyFinite

open QuasiContIC InjectiveStablyFinite

variable {R : Type u} [Ring R]

/-- **T_100652, left-handed core.** -/
theorem isStablyFiniteRing (h : P_109.left R) (hdf : IsDedekindFiniteMonoid R) :
    IsStablyFiniteRing R := by
  obtain ⟨E, _, _, ι, hhull⟩ := exists_isInjectiveHull (R := R) R
  exact isStablyFiniteRing_of_modDF hhull (modDF_hull (isQC_of_P_109 h)
    (modDF_of_isDedekindFiniteMonoid hdf) ι hhull.injective_map hhull.injective_module
    hhull.essential_range)

end QCStablyFinite

variable {R : Type u} [Ring R]

/-- **T_100652, left-handed version** (`2:109 ∧ 0:41 ⟹ 0:42`). -/
theorem T_100652_left : P_109.left R ∧ P_41 R → P_42 R :=
  fun ⟨h, hdf⟩ => QCStablyFinite.isStablyFiniteRing h hdf

/-- **T_100652** (matching `T_100652/LOG.yaml`, side codes `3:109 ∧ 0:41 ⟹ 0:42`):
*right quasi-continuous ∧ Dedekind finite ⟹ stably finite.* -/
@[dart_ring_theorem]
theorem T_100652 : P_109.right R ∧ P_41 R → P_42 R := fun ⟨h, hdf⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_42).mpr
    (T_100652_left (R := Rᵐᵒᵖ) ⟨h, (SymmetricRingProperty.symmetric_iff R P_41).mp hdf⟩)

end DartLean
