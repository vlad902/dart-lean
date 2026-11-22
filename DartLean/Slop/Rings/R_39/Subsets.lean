module

public import DartLean.Slop.Rings.R_39.Def
public import DartLean.Slop.Rings.R_78.Subsets

@[expose] public section

namespace DartLean

section

variable {prm : R_39.Param}

/-- **Nilpotents** of the triangular ring: the matrices with vanishing diagonal (strictly upper
triangular), since the diagonal is reduced. -/
@[dart_ring_fact]
theorem R_39_nilpotents_eq (prm : R_39.Param) :
    nilpotents ((R_39 prm)) = {x | TrivSqZeroExt.fst x = 0} := by
  have : (I_39 prm).IsMaximal := I_39_isMaximal
  have : IsDomain (A_39 prm) := Ideal.Quotient.isDomain (I_39 prm)
  exact nilpotents_trivSqZeroExt_of_isReduced (R := (A_39 prm) × S_39) (M := TriBimod (A_39 prm) S_39 (R_39N prm))

/-- **The prime radical** (`SUBSET_000011`): the elements with vanishing diagonal, since the
diagonal is reduced and the off-diagonal part is a nilpotent ideal. -/
theorem R_39_mem_primeRadical_iff (x : (R_39 prm)) :
    x ∈ primeRadical (R_39 prm) ↔ TrivSqZeroExt.fst x = 0 := by
  have : (I_39 prm).IsMaximal := I_39_isMaximal
  have : IsDomain (A_39 prm) := Ideal.Quotient.isDomain (I_39 prm)
  exact TrivSqZeroExt.mem_primeRadical_iff_of_isReduced (R := (A_39 prm) × S_39) (M := TriBimod (A_39 prm) S_39 (R_39N prm)) (x := x)

/-- `primeRadical (R_39 prm)` as a set (`R_39_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_39_primeRadical_eq :
    (primeRadical (R_39 prm) : Set ((R_39 prm))) = {x : (R_39 prm) | TrivSqZeroExt.fst x = 0} :=
  Set.ext fun y => R_39_mem_primeRadical_iff (x := y)

/-- The units of Chase's ring are the matrices with diagonal `1` (both diagonal corners `S/I ≅ F₂`
and `S = ∏ F₂` are Boolean). -/
theorem R_39_mem_units_iff (x : (R_39 prm)) : x ∈ units (R_39 prm) ↔ x.fst = 1 := by
  have hS : ∀ s : S_39, s * s = s := fun s => funext fun i => by
    have key : ∀ a : ZMod 2, a * a = a := by decide
    exact key (s i)
  have hA : ∀ a : (A_39 prm), a * a = a := fun a => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_mul, hS]
  have uS : ∀ s : S_39, IsUnit s ↔ s = 1 := fun s => Set.ext_iff.mp (units_eq_of_boolean hS) s
  have uA : ∀ a : (A_39 prm), IsUnit a ↔ a = 1 := fun a => Set.ext_iff.mp (units_eq_of_boolean hA) a
  refine (Triangular.isUnit_iff_diag (A := (A_39 prm)) (B := S_39) (N := (R_39N prm)) (x := x)).trans ?_
  rw [Prod.ext_iff]
  exact and_congr (uA _) (uS _)

/-- `units (R_39 prm)` as a set (`R_39_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_39_units_eq :
    (units (R_39 prm) : Set ((R_39 prm))) = {x : (R_39 prm) | x.fst = 1} :=
  Set.ext fun y => R_39_mem_units_iff (x := y)

/-- **Zero divisors**: both diagonal corners are Boolean, so the zero divisors are exactly the
non-units, i.e. the matrices whose diagonal is not `1`. -/
theorem R_39_mem_zeroDivisors_iff (x : (R_39 prm)) : x ∈ zeroDivisors (R_39 prm) ↔ x.fst ≠ 1 := by
  have hS : ∀ s : S_39, s * s = s := fun s => funext fun i => by
    have key : ∀ a : ZMod 2, a * a = a := by decide
    exact key (s i)
  have hA : ∀ a : (A_39 prm), a * a = a := fun a => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_mul, hS]
  have h := triangular_zeroDivisors_eq_compl_units_of_boolean (A := (A_39 prm)) (B := S_39) (N := (R_39N prm))
    hA hS
  change x ∈ zeroDivisors (Triangular (A_39 prm) S_39 (R_39N prm)) ↔ _
  rw [h, Set.mem_compl_iff]
  exact not_congr (R_39_mem_units_iff x)

/-- `zeroDivisors (R_39 prm)` as a set (`R_39_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_39_zeroDivisors_eq :
    (zeroDivisors (R_39 prm) : Set ((R_39 prm))) = {x : (R_39 prm) | x.fst ≠ 1} :=
  Set.ext fun y => R_39_mem_zeroDivisors_iff (x := y)

/-- **Idempotents**: both diagonal corners are Boolean, so `[[a, n], [0, b]]` is idempotent iff
`n = a • n + n • b`. -/
theorem R_39_mem_idempotents_iff (x : (R_39 prm)) :
    x ∈ idempotents (R_39 prm) ↔
      x.snd.val = x.fst.1 • x.snd.val + (MulOpposite.op x.fst.2 : S_39ᵐᵒᵖ) • x.snd.val := by
  have hS : ∀ s : S_39, s * s = s := fun s => funext fun i => by
    have key : ∀ a : ZMod 2, a * a = a := by decide
    exact key (s i)
  have hA : ∀ a : (A_39 prm), a * a = a := fun a => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_mul, hS]
  exact triangular_isIdempotentElem_iff_of_boolean (A := (A_39 prm)) (B := S_39) (N := (R_39N prm))
    hA hS x

/-- `idempotents (R_39 prm)` as a set (`R_39_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_39_idempotents_eq :
    (idempotents (R_39 prm) : Set ((R_39 prm))) =
      {x : (R_39 prm) | x.snd.val = x.fst.1 • x.snd.val + (MulOpposite.op x.fst.2 : S_39ᵐᵒᵖ) •
        x.snd.val} :=
  Set.ext fun y => R_39_mem_idempotents_iff (x := y)

end

section

variable {prm : R_39.Param}

open MulOpposite

/-! ## The socles of `RING_000039` (`SUB_7`, `SUB_8`)

`R_39ᵐᵒᵖ ≅ R_78` by transposition (`R_39.opEquivR78`), so the socles of Chase's ring
`[[S/I, S/I], [0, S]]` are those of Page's ring `R_78` with the diagonal entries swapped:
the left socle of `R_39` is the right socle of `R_78`, and vice versa. -/

/-- **`SUB_7` (right socle) for `RING_000039`**: `[[0, S/I], [0, ⊕F₂]]`. -/
theorem R_39_mem_socle_op_iff (x : (R_39 prm)ᵐᵒᵖ) :
    x ∈ Ring.socle (R_39 prm)ᵐᵒᵖ ↔ {i | x.unop.fst.2 i ≠ 0}.Finite ∧ x.unop.fst.1 = 0 := by
  rw [mem_socle_congr R_39.opEquivR78.symm, RingEquiv.symm_symm, R_78_mem_socle_iff]
  change {i | (R_39.toR78 x).fst.1 i ≠ 0}.Finite ∧ (R_39.toR78 x).fst.2 = 0 ↔ _
  simp [R_39.toR78]

/-- `Ring.socle (R_39 prm)ᵐᵒᵖ` as a set (`R_39_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_39_socle_op_eq :
    (Ring.socle (R_39 prm)ᵐᵒᵖ : Set ((R_39 prm)ᵐᵒᵖ)) =
      {x : (R_39 prm)ᵐᵒᵖ | {i | x.unop.fst.2 i ≠ 0}.Finite ∧ x.unop.fst.1 = 0} :=
  Set.ext fun y => R_39_mem_socle_op_iff (x := y)

/-- **`SUB_8` (left socle) for `RING_000039`**: `[[S/I, S/I], [0, ⊕F₂]]`, i.e. the elements whose
`S`-entry is finitely supported. -/
theorem R_39_mem_socle_iff (x : (R_39 prm)) :
    x ∈ Ring.socle (R_39 prm) ↔ {i | x.fst.2 i ≠ 0}.Finite := by
  let ψ : (R_39 prm) ≃+* (R_78 prm)ᵐᵒᵖ := (RingEquiv.opOp (R_39 prm)).trans (RingEquiv.op R_39.opEquivR78)
  rw [mem_socle_congr ψ.symm, RingEquiv.symm_symm, R_78_mem_socle_op_iff]
  change {i | (R_39.toR78 (op x)).fst.1 i ≠ 0}.Finite ↔ _
  simp [R_39.toR78]

/-- `Ring.socle (R_39 prm)` as a set (`R_39_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_39_socle_eq :
    (Ring.socle (R_39 prm) : Set ((R_39 prm))) = {x : (R_39 prm) | {i | x.fst.2 i ≠ 0}.Finite} :=
  Set.ext fun y => R_39_mem_socle_iff (x := y)

/-- **`SUB_5` (right singular ideal) for `RING_000039`**: the strictly upper triangular matrices,
transported from the left singular ideal of `R_78 ≅ R_39ᵐᵒᵖ` (`R_78_singularIdeal_eq`). -/
theorem R_39_mem_singularIdeal_op_iff (x : (R_39 prm)ᵐᵒᵖ) :
    x ∈ singularIdeal (R_39 prm)ᵐᵒᵖ ↔ x.unop.fst = 0 := by
  rw [mem_singularIdeal_congr R_39.opEquivR78.symm, RingEquiv.symm_symm, ← SetLike.mem_coe,
    (R_78_singularIdeal_eq prm)]
  change (R_39.toR78 x).fst = 0 ↔ _
  simp [R_39.toR78, Prod.ext_iff, and_comm]

/-- `singularIdeal (R_39 prm)ᵐᵒᵖ` as a set (`R_39_mem_singularIdeal_op_iff`). -/
@[dart_ring_fact]
theorem R_39_singularIdeal_op_eq :
    (singularIdeal (R_39 prm)ᵐᵒᵖ : Set ((R_39 prm)ᵐᵒᵖ)) = {x : (R_39 prm)ᵐᵒᵖ | x.unop.fst = 0} :=
  Set.ext fun y => R_39_mem_singularIdeal_op_iff (x := y)

end

end DartLean
