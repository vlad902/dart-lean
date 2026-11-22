module

public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Rings.R_82.Properties
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

namespace DartLean

/-- **DART's `SUBSET_000001`** (Jacobson radical) for `RING_000082`: `{0}`.

A von Neumann regular ring is semiprimitive (`jacobson_eq_bot_of_isVonNeumannRegular`), and
`RING_000082` is von Neumann regular (`P_14_R_82`, Goodearl, *Von Neumann Regular Rings*,
Example 5.12) — which is exactly how DaRT's own rule base derives this cell. -/
@[dart_ring_fact]
theorem R_82_jacobson_eq (prm : R_82.Param.{u}) : Ring.jacobson (R_82 prm) = ⊥ :=
  jacobson_eq_bot_of_isVonNeumannRegular (P_14_R_82 prm)

/-- `R_82` is von Neumann regular, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_82_zeroDivisors_eq (prm : R_82.Param) :
    zeroDivisors (R_82 prm) = (units (R_82 prm))ᶜ :=
  zeroDivisors_eq_compl_units_of_vnr (P_14_R_82 prm)

/-- **Idempotents**: `R_82` is a ring of operators, and its idempotents are the projections (onto a
submodule along a complement) that it contains. -/
theorem R_82_mem_idempotents_iff (prm : R_82.Param.{u}) (x : (R_82 prm)) :
    x ∈ idempotents (R_82 prm) ↔
      ∃ (p q : Submodule (F_82 prm) (GoodearlBergman.K (F_82 prm))) (h : IsCompl p q),
        ((show ↥(GoodearlBergman.Rsub (F_82 prm)) from x) : GoodearlBergman.E (F_82 prm)) = p.projection q h :=
  subring_isIdempotentElem_iff_exists_projection _ (show ↥(GoodearlBergman.Rsub (F_82 prm)) from x)

/-- `idempotents (R_82 prm)` as a set (`R_82_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_82_idempotents_eq (prm : R_82.Param.{u}) :
    (idempotents (R_82 prm) : Set ((R_82 prm))) =
      {x : (R_82 prm) | ∃ (p q : Submodule (F_82 prm) (GoodearlBergman.K (F_82 prm)))
        (h : IsCompl p q),
        ((show ↥(GoodearlBergman.Rsub (F_82 prm)) from x) : GoodearlBergman.E (F_82 prm)) =
        p.projection q h} :=
  Set.ext fun y => R_82_mem_idempotents_iff (x := y)

/-- **Units** (`SUBSET_000002`): `R_82` is a von Neumann regular ring of operators on `K`, so its
units are exactly the operators that are bijective (`subring_isUnit_iff_bijective_of_regular`). -/
theorem R_82_mem_units_iff (prm : R_82.Param.{u}) (x : R_82 prm) :
    x ∈ units (R_82 prm) ↔
      Function.Bijective ((show ↥(GoodearlBergman.Rsub (F_82 prm)) from x) :
        GoodearlBergman.E (F_82 prm)) :=
  subring_isUnit_iff_bijective_of_regular (GoodearlBergman.Rsub (F_82 prm)) (P_14_R_82 prm x)

/-- `units (R_82 prm)` as a set (`R_82_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_82_units_eq (prm : R_82.Param.{u}) :
    (units (R_82 prm) : Set (R_82 prm)) =
      {x : R_82 prm | Function.Bijective
        ((show ↥(GoodearlBergman.Rsub (F_82 prm)) from x) : GoodearlBergman.E (F_82 prm))} :=
  Set.ext fun y => R_82_mem_units_iff (x := y)

open GoodearlBergman in
/-- `Ring.socle (R_82 prm)` as a set (`R_82_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_82_socle_eq (prm : R_82.Param.{u}) :
    (Ring.socle (R_82 prm) : Set (R_82 prm)) = {x : R_82 prm | psiR (F_82 prm) x = 0} :=
  Set.ext fun y => R_82_mem_socle_iff (x := y)

open GoodearlBergman in
/-- `Ring.socle (R_82 prm)ᵐᵒᵖ` as a set (`R_82_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_82_socle_op_eq (prm : R_82.Param.{u}) :
    (Ring.socle (R_82 prm)ᵐᵒᵖ : Set ((R_82 prm)ᵐᵒᵖ)) =
      {x : (R_82 prm)ᵐᵒᵖ | psiR (F_82 prm) x.unop = 0} :=
  Set.ext fun y => R_82_mem_socle_op_iff (x := y)

end DartLean
