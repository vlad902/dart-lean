module

public import DartLean.Slop.Rings.R_19.Def
public import DartLean.Slop.Rings.R_19.Socle
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import DartLean.Slop.Triangular.TriangularIdempotents
public import DartLean.Slop.Triangular.TriangularZeroDivisors
public import DartLean.Slop.Products.IdempotentsPi
public import DartLean.Slop.RingTheorems.T_100448
public import DartLean.Slop.Rings.R_19.P_21

@[expose] public section

namespace DartLean

/-- The same subset as an equality of sets. -/
@[dart_ring_fact]
theorem R_19_jacobson_eq : (Ring.jacobson R_19 : Set R_19) = {x | ∃ q : ℚ, x = R_19.mk 0 0 q} :=
  Set.ext fun _ => R_19_mem_jacobson_iff_mk

/-- The prime radical of `R_19`: its Jacobson radical, which is nilpotent (`T_100448`). -/
@[dart_ring_fact]
theorem R_19_primeRadical_eq :
    (primeRadical R_19 : Set R_19) = {x | ∃ q : ℚ, x = R_19.mk 0 0 q} :=
  (T_100448 P_21_R_19).symm.trans R_19_jacobson_eq

/-- **DART's `SUBSET_000007` for `RING_000019`**: the right socle is `[[0, ℚ], [0, ℚ]]`, i.e. the
set of matrices whose `ℤ`-entry vanishes. -/
@[dart_ring_fact]
theorem R_19_socle_op_eq :
    (Ring.socle R_19ᵐᵒᵖ : Set R_19ᵐᵒᵖ) = {X | X.unop.fst.1 = 0} := by
  have hxOff : Ideal.span ({R_19.xOff} : Set R_19ᵐᵒᵖ) ≤ Ring.socle R_19ᵐᵒᵖ :=
    TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr R_19.isAtom_span_xOff)
  have hxDiag : Ideal.span ({R_19.xDiag} : Set R_19ᵐᵒᵖ) ≤ Ring.socle R_19ᵐᵒᵖ :=
    TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr R_19.isAtom_span_xDiag)
  ext X
  rw [SetLike.mem_coe]
  change X ∈ Ring.socle R_19ᵐᵒᵖ ↔ X.unop.fst.1 = 0
  constructor
  · intro hX
    have h := Triangular.smul_eq_zero_of_mem_socle_op (A := ℤ) (B := ℚ) (N := R_19N) hX
      (R_19N.of 1)
    have h2 : (X.unop.fst.1 : ℤ) • (1 : ℚ) = 0 := h
    rw [zsmul_eq_mul, mul_one] at h2
    exact_mod_cast h2
  · intro hX
    have hXeq : R_19.mk 0 X.unop.fst.2 X.unop.entry = X.unop := by
      have h := R_19.mk_fst_entry X.unop
      rwa [hX] at h
    have hsplit : X = MulOpposite.op (R_19.mk 0 X.unop.fst.2 0)
        + MulOpposite.op (R_19.mk 0 0 X.unop.entry) := by
      rw [← MulOpposite.op_add, R_19.mk_add_mk, add_zero, add_zero, zero_add, hXeq,
        MulOpposite.op_unop]
    rw [hsplit]
    exact Submodule.add_mem _ (hxDiag (R_19.mem_span_xDiag.mpr ⟨_, rfl⟩))
      (hxOff (R_19.mem_span_xOff.mpr ⟨_, rfl⟩))

/-- **DART's `SUBSET_000008` for `RING_000019`**: the left socle is `{0}`. -/
@[dart_ring_fact]
theorem R_19_socle_eq : Ring.socle R_19 = ⊥ := by
  rw [socle_eq_sSup_atoms,
    show {p : Ideal R_19 | IsAtom p} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr R_19_not_isAtom,
    sSup_empty]

/-- **Nilpotents** of the triangular ring: the matrices with vanishing diagonal (strictly upper
triangular), since the diagonal is reduced. -/
@[dart_ring_fact]
theorem R_19_nilpotents_eq :
    nilpotents (R_19) = {x | TrivSqZeroExt.fst x = 0} :=
  nilpotents_trivSqZeroExt_of_isReduced (R := ℤ × ℚ) (M := TriBimod ℤ ℚ R_19N)

/-- **Idempotents** of the triangular ring: `[[0,0],[0,0]]`, `[[1,0],[0,1]]` (with vanishing
off-diagonal entry), and the matrices `[[1,n],[0,0]]`, `[[0,n],[0,1]]` with arbitrary `n`. -/
theorem R_19_mem_idempotents_iff (x : R_19) :
    x ∈ idempotents R_19 ↔
      ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 0 ∧ (TrivSqZeroExt.snd x).val = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 1 ∧ (TrivSqZeroExt.snd x).val = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 1) :=
  Triangular.isIdempotentElem_iff_of_trivial_idempotents (A := ℤ) (B := ℚ) (N := R_19N)
    (fun _ => isIdempotentElem_iff_of_noZeroDivisors.mp) (fun _ => isIdempotentElem_iff_of_noZeroDivisors.mp) x

/-- `idempotents R_19` as a set (`R_19_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_19_idempotents_eq :
    (idempotents R_19 : Set R_19) =
      {x : R_19 |
        ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 0 ∧ (TrivSqZeroExt.snd x).val = 0)
        ∨ ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 1 ∧ (TrivSqZeroExt.snd x).val =
        0) ∨ ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 1)} :=
  Set.ext fun y => R_19_mem_idempotents_iff (x := y)

@[dart_ring_fact]
theorem R_19_units_eq : units R_19 = {x | ((TrivSqZeroExt.fst x).1 = 1 ∨ (TrivSqZeroExt.fst x).1 = -1) ∧ (TrivSqZeroExt.fst x).2 ≠ 0} := by
  ext x
  exact (TrivSqZeroExt.isUnit_iff_isUnit_fst (x := x)).trans
    (Prod.isUnit_iff.trans (and_congr Int.isUnit_iff isUnit_iff_ne_zero))

@[dart_ring_fact]
theorem R_19_zeroDivisors_eq :
    zeroDivisors R_19 = {x | (TrivSqZeroExt.fst x).1 = 0 ∨ (TrivSqZeroExt.fst x).2 = 0} := by
  ext x
  refine (Triangular.mem_zeroDivisors_iff (A := ℤ) (B := ℚ) (N := R_19N) x).trans ?_
  constructor
  · rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩)
    · left
      have h0 : (x.fst.1 : ℤ) • R_19N.val n = 0 := h
      rw [zsmul_eq_mul] at h0
      have hn' : R_19N.val n ≠ 0 := hn
      exact_mod_cast (mul_eq_zero.mp h0).resolve_right hn'
    · right
      have h0 : R_19N.val n * x.fst.2 = 0 := h
      have hn' : R_19N.val n ≠ 0 := hn
      exact (mul_eq_zero.mp h0).resolve_left hn'
  · rintro (h | h)
    · left
      refine ⟨R_19N.of 1, fun h' => one_ne_zero (R_19N.of_eq_zero_iff.mp h'), ?_⟩
      change (x.fst.1 : ℤ) • (1 : ℚ) = 0
      rw [h]; simp
    · right
      refine ⟨R_19N.of 1, fun h' => one_ne_zero (R_19N.of_eq_zero_iff.mp h'), ?_⟩
      change (1 : ℚ) * x.fst.2 = 0
      rw [h]; simp

end DartLean
