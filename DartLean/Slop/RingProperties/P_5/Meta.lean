module

public import DartLean.Slop.NCAdicCompletion.Engines
public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.Products.Center
public import DartLean.Slop.Matrix.Morita
public import Mathlib.RingTheory.SimpleRing.Field
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

universe u

namespace DartLean

/-- **Matrix rings.** Direct, no Morita theory: Mathlib already has the instance
`IsSemisimpleRing (Matrix n n R)` for `[IsSemisimpleRing R]` (in
`Mathlib/RingTheory/SimpleModule/WedderburnArtin.lean`, obtained from Wedderburn–Artin). -/
@[dart_metaproperty]
theorem MP_2_P_5 : MP_2 P_5 := by
  dsimp [MP_2, P_5, RingProperty.left]
  intro R _ n hn h
  infer_instance

@[dart_metaproperty]
theorem MP_4_P_5 : MP_4 P_5 := by
  dsimp [MP_4, P_5]
  intro R _ I _ h
  exact RingHom.isSemisimpleRing_of_surjective I.ringCon.mk' I.ringCon.mk'_surjective

@[dart_metaproperty]
theorem MP_5_P_5 : MP_5 P_5 := by
  dsimp [MP_5, P_5]
  intro ι _ _ R _ hi
  infer_instance

/-- **The corner `eRe` for an arbitrary idempotent.** No fullness hypothesis is needed: `eRe` is
anti-isomorphic to `End_R(Re)` (`Corner.equivEndOp`, which never uses fullness), the endomorphism
ring of a submodule of the semisimple module `R`, hence semisimple; and semisimplicity passes to
the opposite ring. The degenerate case `e = 0` is not an obstruction: `End_R(0)` is the zero ring,
which is semisimple.

DART records only `METAPROP_000008` (the full-idempotent case) for `PROP_000005`; this is the
stronger, unconditional statement. -/
@[dart_metaproperty]
theorem MP_7_P_5 : MP_7 P_5 := by
  dsimp [MP_7, P_5]
  intro R _ e idem h
  have : IsSemisimpleRing (Module.End R ↥(Ideal.span ({e} : Set R))) :=
    IsSemisimpleRing.moduleEnd R _
  have : IsSemisimpleRing (Module.End R ↥(Ideal.span ({e} : Set R)))ᵐᵒᵖ :=
    isSemisimpleRing_mulOpposite_iff.mpr this
  exact (Corner.equivEndOp idem).symm.isSemisimpleRing

/-- **The full-idempotent corner.** A free specialization of `MP_7_P_5` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is simply not needed. -/
@[dart_metaproperty]
theorem MP_8_P_5 : MP_8 P_5 := MP_8_of_MP_7 MP_7_P_5

/-- **Morita invariance.** Free from `MP_2_P_5`/`MP_8_P_5` via `DartLean.Morita`'s generic
`MP_1_of_MP_2_and_MP_8` bridge (Lam's Theorem 18.33: every ring Morita equivalent to `R` is a
full-idempotent corner of a matrix ring over `R`). -/
@[dart_metaproperty]
theorem MP_1_P_5 : MP_1 P_5 := MP_1_of_MP_2_and_MP_8 MP_2_P_5 MP_8_P_5

@[dart_metaproperty]
theorem MP_10_P_5 : MP_10 P_5 := by
  dsimp [MP_10, P_5, RingProperty.left]
  intro R _ h
  obtain ⟨n, D, d, hD, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing R
  have : ∀ i, IsSemisimpleRing ↥(Subring.center (Matrix (Fin (d i)) (Fin (d i)) (D i))) := by
    intro i
    let _ := hD i
    have : Nonempty (Fin (d i)) := ⟨⟨0, Nat.pos_of_ne_zero (hd i).out⟩⟩
    have : IsSimpleRing (Matrix (Fin (d i)) (Fin (d i)) (D i)) := IsSimpleRing.matrix _ _
    have hfield : IsField ↥(Subring.center (Matrix (Fin (d i)) (Fin (d i)) (D i))) :=
      IsSimpleRing.isField_center _
    let _ := hfield.toField
    infer_instance
  have : IsSemisimpleRing ↥(Subring.center (∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i))) :=
    (centerPiRingEquiv fun i => Matrix (Fin (d i)) (Fin (d i)) (D i)).symm.isSemisimpleRing
  exact (Subring.centerCongr e).symm.isSemisimpleRing

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000005`).

A commutative semisimple ring is a finite product of fields, and every localization of it is the
sub-product supported on the factors not killed by `S` — in particular semisimple again.  The Lean
proof avoids the structure theorem entirely: semisimple ⟹ Artinian, and
`IsArtinianRing.localization_surjective` says the structure map `R → Localization S` is
**surjective** for an Artinian `R` (the chain `(s) ⊇ (s²) ⊇ ⋯` stabilizes, so `s⁻¹` is already
polynomial in `s`), after which `RingHom.isSemisimpleRing_of_surjective` finishes.  So this is
`MP_4_P_5` in disguise, exactly as for the regular family (`P_12`/`P_13`/`P_14`).
Lam, *A First Course in Noncommutative Rings*, GTM 131, §3; Atiyah–Macdonald, Ch. 8. -/
@[dart_metaproperty]
theorem MP_9_P_5 : MP_9 P_5 := by
  dsimp [MP_9, RingProperty.left]
  intro R _ S _ h
  have hss : IsSemisimpleRing R := h
  have : IsArtinianRing R := inferInstance
  exact RingHom.isSemisimpleRing_of_surjective (algebraMap R (Localization S))
    (IsArtinianRing.localization_surjective S (Localization S))

/-! ### `MP_13` (adic completion) is **TRUE** for `P_5` -/

/-- **`MP_13` is TRUE for `P_5` (semisimple).**  DART-unrecorded.  In a semisimple ring
`Rx = Re` for an idempotent `e`, so the ring is von Neumann regular, every two-sided ideal is
idempotent and the completion is `R ⧸ I` (`MP_13_of_MP_4_of_vnr`), again semisimple
(`MP_4_P_5`). -/
@[dart_metaproperty]
theorem MP_13_P_5 : MP_13 P_5 :=
  DartLean.MP_13_of_MP_4_of_vnr MP_4_P_5 fun {A} _ hA x => by
    have : IsSemisimpleRing A := hA
    obtain ⟨e, he, hxe⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {x})
    have hx : x ∈ Ideal.span {e} := hxe ▸ Ideal.mem_span_singleton_self x
    have hex : e ∈ Ideal.span {x} := hxe ▸ Ideal.mem_span_singleton_self e
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hx
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hex
    refine ⟨b, ?_⟩
    calc x = a * e := ha.symm
      _ = a * (e * e) := by rw [he.eq]
      _ = x * b * x := by rw [← mul_assoc, ha, ← hb, ← mul_assoc]

end DartLean
