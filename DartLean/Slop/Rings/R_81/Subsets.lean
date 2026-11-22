module

public import DartLean.Slop.Rings.R_81.Properties
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Rings.R_81.Socle
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

namespace DartLean

/-- **DART's `SUBSET_000001`** (Jacobson radical) for `RING_000081`: `{0}`.

A von Neumann regular ring is semiprimitive (`jacobson_eq_bot_of_isVonNeumannRegular`), and
`RING_000081` is von Neumann regular (`P_14_R_81`) — indeed unit-regular, which is DaRT's own
route to this cell. -/
@[dart_ring_fact]
theorem R_81_jacobson_eq (prm : R_81.Param.{u}) : Ring.jacobson (R_81 prm) = ⊥ :=
  jacobson_eq_bot_of_isVonNeumannRegular (P_14_R_81 prm)

/-- `R_81` is von Neumann regular, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_81_zeroDivisors_eq (prm : R_81.Param) :
    zeroDivisors (R_81 prm) = (units (R_81 prm))ᶜ :=
  zeroDivisors_eq_compl_units_of_vnr (P_14_R_81 prm)

/-- **Idempotents**: `R_81` is a ring of operators, and its idempotents are the projections (onto a
submodule along a complement) that it contains. -/
theorem R_81_mem_idempotents_iff (prm : R_81.Param.{u}) (x : (R_81 prm)) :
    x ∈ idempotents (R_81 prm) ↔
      ∃ (p q : Submodule (F_81 prm) (GoodearlBergman.K (F_81 prm))) (h : IsCompl p q),
        ((show ↥(GoodearlBergman.Qsub (F_81 prm)) from x) : GoodearlBergman.E (F_81 prm)) = p.projection q h :=
  subring_isIdempotentElem_iff_exists_projection _ (show ↥(GoodearlBergman.Qsub (F_81 prm)) from x)

/-- `idempotents (R_81 prm)` as a set (`R_81_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_81_idempotents_eq (prm : R_81.Param.{u}) :
    (idempotents (R_81 prm) : Set ((R_81 prm))) =
      {x : (R_81 prm) | ∃ (p q : Submodule (F_81 prm) (GoodearlBergman.K (F_81 prm)))
        (h : IsCompl p q),
        ((show ↥(GoodearlBergman.Qsub (F_81 prm)) from x) : GoodearlBergman.E (F_81 prm)) =
        p.projection q h} :=
  Set.ext fun y => R_81_mem_idempotents_iff (x := y)

/-- **Units** (`SUBSET_000002`): `R_81` is a von Neumann regular ring of operators on `K`, so its
units are exactly the operators that are bijective (`subring_isUnit_iff_bijective_of_regular`). -/
theorem R_81_mem_units_iff (prm : R_81.Param.{u}) (x : R_81 prm) :
    x ∈ units (R_81 prm) ↔
      Function.Bijective ((show ↥(GoodearlBergman.Qsub (F_81 prm)) from x) :
        GoodearlBergman.E (F_81 prm)) :=
  subring_isUnit_iff_bijective_of_regular (GoodearlBergman.Qsub (F_81 prm)) (P_14_R_81 prm x)

/-- `units (R_81 prm)` as a set (`R_81_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_81_units_eq (prm : R_81.Param.{u}) :
    (units (R_81 prm) : Set (R_81 prm)) =
      {x : R_81 prm | Function.Bijective
        ((show ↥(GoodearlBergman.Qsub (F_81 prm)) from x) : GoodearlBergman.E (F_81 prm))} :=
  Set.ext fun y => R_81_mem_units_iff (x := y)

open R_81 in
/-- `Ring.socle (R_81 prm)` as a set (`R_81_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_81_socle_eq (prm : R_81.Param.{u}) :
    (Ring.socle (R_81 prm) : Set (R_81 prm)) =
      {x : R_81 prm | (LinearMap.range (toEnd prm x)).FG} :=
  Set.ext fun y => R_81_mem_socle_iff (x := y)

open R_81 in
/-- `Ring.socle (R_81 prm)ᵐᵒᵖ` as a set (`R_81_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_81_socle_op_eq (prm : R_81.Param.{u}) :
    (Ring.socle (R_81 prm)ᵐᵒᵖ : Set ((R_81 prm)ᵐᵒᵖ)) =
      {x : (R_81 prm)ᵐᵒᵖ | (LinearMap.range (toEnd prm x.unop)).FG} :=
  Set.ext fun y => R_81_mem_socle_op_iff (x := y)

end DartLean
