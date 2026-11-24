module

public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Rings.R_82.Properties
public import DartLean.Slop.Rings.R_81.Subsets
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

namespace DartLean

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

/-- **Nilpotents**: `x ∈ R_82` is nilpotent iff its image in `R_81` (of which `R_82` is a subring)
has zero symbol `psiQ` and the characteristic polynomial of its restriction to its (finite-dimensional)
range is `X ^ dim`. -/
@[dart_ring_fact]
theorem R_82_nilpotents_eq (prm : R_82.Param.{u}) :
    (nilpotents (R_82 prm) : Set (R_82 prm)) =
      {x : R_82 prm | R_81.RangeCharpolyNil prm.toR_81
        (Subring.inclusion (R_82_le_R_81 prm) (show ↥(GoodearlBergman.Rsub (F_82 prm)) from x))} := by
  ext x
  have hinj := Subring.inclusion_injective (R_82_le_R_81 prm)
  change IsNilpotent x ↔ R_81.RangeCharpolyNil prm.toR_81 _
  rw [← R_81.isNilpotent_iff_rangeCharpolyNil]
  constructor
  · exact fun h => IsNilpotent.map (show IsNilpotent (show ↥(GoodearlBergman.Rsub (F_82 prm)) from x) from h)
      (Subring.inclusion (R_82_le_R_81 prm))
  · rintro ⟨n, hn⟩
    exact ⟨n, hinj (by rw [map_pow, hn, map_zero])⟩

end DartLean
