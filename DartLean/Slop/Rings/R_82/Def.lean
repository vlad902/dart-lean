module

public import DartLean.Slop.Rings.R_81.Def

@[expose] public section

namespace DartLean

universe u

/-! # DART `RING_000082`: Bergman's non-unit-regular subring

`RING_000081` and `RING_000082` share one construction (their expanded-details pages differ only
in `R_82`'s added requirement that `F` have characteristic 0): in Goodearl's Construction 3 (see
`DartLean/Slop/Regular/GoodearlBergman.lean` and `Slop/Rings/R_81/Def.lean`), `R = R₁ ∩ R₂` is `R₈₂` and
`Q = R + J` is `R₈₁`.

So `R_82.Param` is `R_81.Param` plus `CharZero F`, and `R_82 prm` is built over the same field as
`R_81 prm.toR_81`; nothing unfolds it to the witness `ℚ`.  That makes DaRT's statement "`Q = R + J`
is a subring of `R₂`, and `Q` is `R₈₁` and `R` is `R₈₂`" literally true here: `R_82_le_R_81`
below.  Characteristic 0 is used only for `RING_000173 = ℚ + FM_ω(ℚ)` being a subring (`RR_76`). -/

/-- DaRT's free parameter for `RING_000082`: a field `F` of characteristic 0. -/
structure R_82.Param where
  /-- The base field. -/
  F : Type u
  [field : Field F]
  [charZero : CharZero F]

attribute [instance] R_82.Param.field R_82.Param.charZero

/-- Vacuity guard: an empty `Param` would make every cell about `R_82` vacuously true.  The
witness is `ℚ`, lifted into `Type u`. -/
instance R_82.Param.nonempty : Nonempty R_82.Param.{u} :=
  ⟨{ F := ULift.{u} ℚ, charZero := RingHom.charZero (ULift.ringEquiv (R := ℚ)).toRingHom }⟩

/-- The base field `F`. -/
abbrev F_82 (prm : R_82.Param.{u}) : Type u := prm.F

/-- The `RING_000081` parameter over the same field. -/
abbrev R_82.Param.toR_81 (prm : R_82.Param.{u}) : R_81.Param.{u} := { F := prm.F }

/-- **DART `RING_000082`**: Bergman's non-unit-regular subring, Goodearl's `R = R₁ ∩ R₂`. -/
@[implicit_reducible]
noncomputable def R_82 (prm : R_82.Param.{u}) : Type u := ↥(GoodearlBergman.Rsub (F_82 prm))

noncomputable instance (prm : R_82.Param.{u}) : Ring (R_82 prm) :=
  inferInstanceAs (Ring ↥(GoodearlBergman.Rsub (F_82 prm)))

instance (prm : R_82.Param.{u}) : Nontrivial (R_82 prm) :=
  inferInstanceAs (Nontrivial ↥(GoodearlBergman.Rsub (F_82 prm)))

/-- `RING_000082` is a subring of `RING_000081`, as DaRT states. -/
theorem R_82_le_R_81 (prm : R_82.Param.{u}) :
    GoodearlBergman.Rsub (F_82 prm) ≤ GoodearlBergman.Qsub (F_81 prm.toR_81) :=
  GoodearlBergman.Rsub_le_Qsub

attribute [dart_ring] R_82

end DartLean
