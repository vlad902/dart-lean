module

public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Rings.R_83.Socle
public import DartLean.Slop.EventuallyToeplitz.SterSUnits
public import DartLean.Slop.EventuallyToeplitz.SterSNilpotents

@[expose] public section

namespace DartLean

universe u

/-- **Idempotents**: `R_83` is a ring of operators, and its idempotents are the projections (onto a
submodule along a complement) that it contains. -/
theorem R_83_mem_idempotents_iff (prm : R_83.Param.{u}) (x : (R_83 prm)) :
    x ∈ idempotents (R_83 prm) ↔
      ∃ (p q : Submodule ((R_83.C (F_83 prm) (F'_83 prm))ᵐᵒᵖ) (SterS.W (R_83.C (F_83 prm) (F'_83 prm)))) (h : IsCompl p q),
        ((show ↥(SterS.sub (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm)) from x) : SterS.E (R_83.C (F_83 prm) (F'_83 prm))) = p.projection q h :=
  subring_isIdempotentElem_iff_exists_projection _ (show ↥(SterS.sub (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm)) from x)

/-- `idempotents (R_83 prm)` as a set (`R_83_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_83_idempotents_eq (prm : R_83.Param.{u}) :
    (idempotents (R_83 prm) : Set ((R_83 prm))) =
      {x : (R_83 prm) | ∃
        (p q : Submodule ((R_83.C (F_83 prm) (F'_83 prm))ᵐᵒᵖ)
        (SterS.W (R_83.C (F_83 prm) (F'_83 prm)))) (h : IsCompl p q),
        ((show ↥(SterS.sub (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm)) from x) : SterS.E
        (R_83.C (F_83 prm) (F'_83 prm))) = p.projection q h} :=
  Set.ext fun y => R_83_mem_idempotents_iff (x := y)

/-- **Zero divisors** (`SUBSET_000009`): a column-finite matrix `x ∈ R_83 = S(C, F)` is a zero
divisor iff it kills a nonzero column vector `c ∈ C^(ℕ)`, or a nonzero row vector `r ∈ C^ℕ` kills it
(`∑ₖ rₖ xₖⱼ = 0` for every `j`). -/
theorem R_83_mem_zeroDivisors_iff (prm : R_83.Param.{u}) (x : R_83 prm) :
    x ∈ zeroDivisors (R_83 prm) ↔
      (∃ c : SterS.W (R_83.C (F_83 prm) (F'_83 prm)), c ≠ 0 ∧
          ((show ↥(SterS.sub (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm)) from x) :
            SterS.E (R_83.C (F_83 prm) (F'_83 prm))) c = 0) ∨
        ∃ r : ℕ → R_83.C (F_83 prm) (F'_83 prm), r ≠ 0 ∧ ∀ j,
          ∑ k ∈ (((show ↥(SterS.sub (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm)) from x) :
              SterS.E (R_83.C (F_83 prm) (F'_83 prm))) (SterS.e j)).support,
            r k * SterS.entry ((show ↥(SterS.sub (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm)) from x) :
              SterS.E (R_83.C (F_83 prm) (F'_83 prm))) k j = 0 :=
  SterS.mem_zeroDivisors_sub_iff (F_83 prm) _

/-- `zeroDivisors (R_83 prm)` as a set (`R_83_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_83_zeroDivisors_eq (prm : R_83.Param.{u}) :
    (zeroDivisors (R_83 prm) : Set (R_83 prm)) =
      {x : R_83 prm |
        (∃ c : SterS.W (R_83.C (F_83 prm) (F'_83 prm)), c ≠ 0 ∧
        ((show ↥(SterS.sub (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm)) from x) : SterS.E
        (R_83.C (F_83 prm) (F'_83 prm))) c = 0) ∨ ∃ r : ℕ → R_83.C (F_83 prm) (F'_83 prm), r ≠ 0 ∧ ∀
        j, ∑ k ∈
        (((show ↥(SterS.sub (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm)) from x) : SterS.E
        (R_83.C (F_83 prm) (F'_83 prm))) (SterS.e j)).support, r k * SterS.entry
        ((show ↥(SterS.sub (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm)) from x) : SterS.E
        (R_83.C (F_83 prm) (F'_83 prm))) k j = 0} :=
  Set.ext fun y => R_83_mem_zeroDivisors_iff (x := y)

/-- **Units** (`SUBSET_000002`): `R_83 = S(C, F)` is inverse-closed in the column-finite matrices,
so its units are exactly the matrices that are bijective as operators on `C^(ℕ)`. -/
theorem R_83_mem_units_iff (prm : R_83.Param.{u}) (x : R_83 prm) :
    x ∈ units (R_83 prm) ↔
      Function.Bijective ((show ↥(SterS.sub (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm)) from x) :
        SterS.E (R_83.C (F_83 prm) (F'_83 prm))) :=
  SterS.isUnit_sub_iff (F_83 prm) _

/-- `units (R_83 prm)` as a set (`R_83_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_83_units_eq (prm : R_83.Param.{u}) :
    (units (R_83 prm) : Set (R_83 prm)) =
      {x : R_83 prm | Function.Bijective
        ((show ↥(SterS.sub (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm)) from x) : SterS.E
        (R_83.C (F_83 prm) (F'_83 prm)))} :=
  Set.ext fun y => R_83_mem_units_iff (x := y)

/-- **Nilpotents** (`SUBSET_000003`): a matrix `x ∈ R_83 = S(C, F)` is nilpotent iff its rows vanish
past some `N` (equivalently its symbol in `F((X))` is `0`) and its top-left `N × N` block is a
nilpotent matrix over `C`. -/
theorem R_83_mem_nilpotents_iff (prm : R_83.Param.{u}) (x : R_83 prm) :
    x ∈ nilpotents (R_83 prm) ↔
      ∃ N, SterS.RowsVanish N ((show ↥(SterS.sub (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm)) from x) :
          SterS.E (R_83.C (F_83 prm) (F'_83 prm))) ∧
        IsNilpotent (SterS.blk N ((show ↥(SterS.sub (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm))
          from x) : SterS.E (R_83.C (F_83 prm) (F'_83 prm)))) :=
  SterS.isNilpotent_sub_iff (F_83 prm) _

/-- `nilpotents (R_83 prm)` as a set (`R_83_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_83_nilpotents_eq (prm : R_83.Param.{u}) :
    (nilpotents (R_83 prm) : Set (R_83 prm)) =
      {x : R_83 prm | ∃ N, SterS.RowsVanish N
        ((show ↥(SterS.sub (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm)) from x) : SterS.E
        (R_83.C (F_83 prm) (F'_83 prm))) ∧ IsNilpotent
        (SterS.blk N
        ((show ↥(SterS.sub (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm)) from x) : SterS.E
        (R_83.C (F_83 prm) (F'_83 prm))))} :=
  Set.ext fun y => R_83_mem_nilpotents_iff (x := y)

/-- `Ring.socle (R_83 prm)` as a set (`R_83_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_83_socle_eq (prm : R_83.Param.{u}) :
    (Ring.socle (R_83 prm) : Set (R_83 prm)) =
      {x : R_83 prm | ∃ n, SterS.RowsVanish n (x : R_83.SterSMU.SC (F_83 prm) (F'_83 prm)).val ∧ ∃ W :
        Submodule (F_83 prm) (R_83.V (F'_83 prm)), W.FG ∧ ∀ i j v, R_83.cEnd
        (SterS.entry (x : R_83.SterSMU.SC (F_83 prm) (F'_83 prm)).val i j) v ∈ W} :=
  Set.ext fun y => R_83_mem_socle_iff (x := y)

/-- `Ring.socle (R_83 prm)ᵐᵒᵖ` as a set (`R_83_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_83_socle_op_eq (prm : R_83.Param.{u}) :
    (Ring.socle (R_83 prm)ᵐᵒᵖ : Set ((R_83 prm)ᵐᵒᵖ)) =
      {x : (R_83 prm)ᵐᵒᵖ | ∃ n, SterS.RowsVanish n (x.unop : R_83.SterSMU.SC (F_83 prm) (F'_83 prm)).val ∧
        ∃ W : Submodule (F_83 prm) (R_83.V (F'_83 prm)), W.FG ∧ ∀ i j v, R_83.cEnd
        (SterS.entry (x.unop : R_83.SterSMU.SC (F_83 prm) (F'_83 prm)).val i j) v ∈ W} :=
  Set.ext fun y => R_83_mem_socle_op_iff (x := y)

end DartLean
