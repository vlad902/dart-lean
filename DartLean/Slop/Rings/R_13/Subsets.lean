module

public import DartLean.Slop.Rings.R_13.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Triangular.UpperTriUnits
public import DartLean.Slop.Triangular.UpperTriSocle
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-- **Nilpotents** of the upper triangular matrix ring: the matrices with zero diagonal (strictly
upper triangular matrices). -/
theorem R_13_mem_nilpotents_iff (prm : R_13.Param) (x : R_13 prm) :
    x ∈ nilpotents (R_13 prm) ↔ ∀ i, (x : UpperTri.UT prm.n prm.F).val i i = 0 := by
  have h : IsNilpotent x ↔ UpperTri.diagHom prm.n prm.F x = 0 :=
    UpperTri.isNilpotent_iff_diagHom_eq_zero
  refine h.trans ?_
  rw [funext_iff]
  rfl

@[dart_ring_fact]
theorem R_13_units_eq (prm : R_13.Param) :
    units (R_13 prm) = {x | ∀ i, (x : UpperTri.UT prm.n prm.F).val i i ≠ 0} := by
  ext x
  exact UpperTri.isUnit_iff (show UpperTri.UT prm.n prm.F from x)

@[dart_ring_fact]
theorem R_13_zeroDivisors_eq (prm : R_13.Param) :
    zeroDivisors (R_13 prm) = {x | ∃ i, (x : UpperTri.UT prm.n prm.F).val i i = 0} := by
  have : IsArtinianRing (R_13 prm) := UpperTri.isArtinianRing_UT prm.n prm.F
  rw [zeroDivisors_eq_compl_units_of_artinian, R_13_units_eq]
  ext x
  exact not_forall_not

/-- **The Jacobson radical** of `T_n(F_q)`: the strictly upper triangular matrices. -/
theorem R_13_mem_jacobson_iff (prm : R_13.Param) (x : R_13 prm) :
    x ∈ Ring.jacobson (R_13 prm) ↔ ∀ i, (x : UpperTri.UT prm.n prm.F).val i i = 0 :=
  UpperTri.mem_jacobson_iff (show UpperTri.UT prm.n prm.F from x)

/-- **The prime radical** (`SUBSET_000011`) of `T_n`: the strictly upper triangular matrices. -/
theorem R_13_mem_primeRadical_iff (prm : R_13.Param) (x : R_13 prm) :
    x ∈ primeRadical (R_13 prm) ↔ ∀ i, (x : UpperTri.UT prm.n prm.F).val i i = 0 :=
  UpperTri.mem_primeRadical_iff (show UpperTri.UT prm.n prm.F from x)

/-- `primeRadical (R_13 prm)` as a set (`R_13_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_13_primeRadical_eq (prm : R_13.Param) :
    (primeRadical (R_13 prm) : Set (R_13 prm)) =
      {x : R_13 prm | ∀ i, (x : UpperTri.UT prm.n prm.F).val i i = 0} :=
  Set.ext fun y => R_13_mem_primeRadical_iff (x := y)

/-- **`SUB_8`**: the left socle of `T_n` is the set of matrices supported on the first row. -/
theorem R_13_mem_socle_iff (prm : R_13.Param) (x : R_13 prm) :
    x ∈ Ring.socle (R_13 prm) ↔
      ∀ i j : Fin prm.n, 0 < (i : ℕ) → (x : UpperTri.UT prm.n prm.F).val i j = 0 :=
  UpperTri.mem_socle_iff (show UpperTri.UT prm.n prm.F from x)

/-- `Ring.socle (R_13 prm)` as a set (`R_13_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_13_socle_eq (prm : R_13.Param) :
    (Ring.socle (R_13 prm) : Set (R_13 prm)) =
      {x : R_13 prm | ∀ i j : Fin prm.n, 0 < (i : ℕ) → (x : UpperTri.UT prm.n prm.F).val i j =
        0} :=
  Set.ext fun y => R_13_mem_socle_iff (x := y)

/-- **`SUB_7`**: the right socle of `T_n` is the set of matrices supported on the last column. -/
theorem R_13_mem_socle_op_iff (prm : R_13.Param) (x : (R_13 prm)ᵐᵒᵖ) :
    x ∈ Ring.socle (R_13 prm)ᵐᵒᵖ ↔
      ∀ i j : Fin prm.n, (j : ℕ) + 1 < prm.n → (x.unop : UpperTri.UT prm.n prm.F).val i j = 0 := by
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  exact UpperTri.op_mem_socle_iff (show UpperTri.UT prm.n prm.F from x)

/-- `Ring.socle (R_13 prm)ᵐᵒᵖ` as a set (`R_13_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_13_socle_op_eq (prm : R_13.Param) :
    (Ring.socle (R_13 prm)ᵐᵒᵖ : Set ((R_13 prm)ᵐᵒᵖ)) =
      {x : (R_13 prm)ᵐᵒᵖ | ∀ i j : Fin prm.n, (j : ℕ) + 1 < prm.n →
        (x.unop : UpperTri.UT prm.n prm.F).val i j = 0} :=
  Set.ext fun y => R_13_mem_socle_op_iff (x := y)

/-- The diagonal matrix with diagonal `d`, as an element of `R_13 prm`. -/
def diag13 (prm : R_13.Param) (d : Fin prm.n → prm.F) : R_13 prm := UpperTri.diagUT d

/-- **Idempotents** of `T_n(F_q)`: exactly the conjugates `u * diag13 prm d * u⁻¹`, `u` a unit, of the
diagonal matrices `diag13 prm d` with `0`/`1` diagonal entries `d`. -/
theorem R_13_mem_idempotents_iff (prm : R_13.Param) (x : R_13 prm) :
    x ∈ idempotents (R_13 prm) ↔
      ∃ (u : (R_13 prm)ˣ) (d : Fin prm.n → prm.F), (∀ i, d i = 0 ∨ d i = 1) ∧
        x = ↑u * diag13 prm d * ↑u⁻¹ :=
  UpperTri.isIdempotentElem_iff_exists_unit_conj_diagUT (K := prm.F) x

/-- `idempotents (R_13 prm)` as a set (`R_13_mem_idempotents_iff`): the unit conjugates of the
diagonal `0`/`1` matrices. -/
@[dart_ring_fact]
theorem R_13_idempotents_eq (prm : R_13.Param) :
    (idempotents (R_13 prm) : Set (R_13 prm)) =
      {x : R_13 prm | ∃ (u : (R_13 prm)ˣ) (d : Fin prm.n → prm.F), (∀ i, d i = 0 ∨ d i = 1) ∧
        x = ↑u * diag13 prm d * ↑u⁻¹} :=
  Set.ext fun y => R_13_mem_idempotents_iff (x := y)

end DartLean
