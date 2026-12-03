module

public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Endomorphism.MatrixNilpotentCharpoly
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Rings.R_70.Properties
public import DartLean.Slop.Rings.R_70.Socle
public import DartLean.Slop.RingTheorems.T_189
public import DartLean.Slop.RingTheorems.T_593
public import DartLean.Slop.Socle.SocleSingularConstructions
public import DartLean.Slop.EventuallyToeplitz.SterSRegular
public import DartLean.Slop.EventuallyToeplitz.SterSSymbol
public import DartLean.Slop.EventuallyToeplitz.SterSUnits
public import DartLean.Slop.EventuallyToeplitz.SterSNilpotents

@[expose] public section

open Finsupp

namespace DartLean

/-! ### The surjection `R_70 → ℚ((t))`

`R_70` maps onto the field `ℚ((t))`: it is Šter's `S(ℚ, ℚ)` (`SterS.endEquiv` identifies the two
models of the column-finite matrices), and Šter's symbol `ψ : S(ℚ, ℚ) → ℚ((t))` is a ring
homomorphism (`SterS.symbol`). -/

namespace R70

/-- `R_70sub F` is Šter's `S(F, F)`. -/
noncomputable def toSterS (F : Type*) [Field F] : ↥(R_70sub F) →+* ↥(SterS.sub F F) where
  toFun x := ⟨SterS.endEquiv x.val, SterS.mem_sub_self_iff.2 (SterS.isToeplitzTail_endEquiv.2 x.property)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The surjection `R_70 → ℚ((t))`. -/
noncomputable def psi : R_70 →+* LaurentSeries ℚ := (SterS.symbol ℚ ℚ).comp (toSterS ℚ)

end R70

/-- `R_70` is von Neumann regular, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_70_zeroDivisors_eq : zeroDivisors R_70 = (units R_70)ᶜ :=
  zeroDivisors_eq_compl_units_of_vnr P_14_R_70

/-- **Idempotents**: `R_70` is a ring of operators, and its idempotents are the projections (onto a
submodule along a complement) that it contains. -/
theorem R_70_mem_idempotents_iff (x : R_70) :
    x ∈ idempotents R_70 ↔
      ∃ (p q : Submodule (ℚ) (V_70 ℚ)) (h : IsCompl p q),
        (Subtype.val x : E_70 ℚ) = p.projection q h :=
  subring_isIdempotentElem_iff_exists_projection _ (x : ↥(R_70sub ℚ))

/-- `idempotents R_70` as a set (`R_70_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_70_idempotents_eq :
    (idempotents R_70 : Set R_70) =
      {x : R_70 | ∃ (p q : Submodule (ℚ) (V_70 ℚ)) (h : IsCompl p q),
        (Subtype.val x : E_70 ℚ) = p.projection q h} :=
  Set.ext fun y => R_70_mem_idempotents_iff (x := y)

/-- `R_70` is not semisimple: the diagonal matrix units are an infinite family of nonzero
orthogonal idempotents, which a semisimple (hence semilocal) ring cannot carry (`T_189`, `T_593`). -/
theorem R_70_not_isSemisimpleRing : ¬ IsSemisimpleRing R_70 := by
  intro h
  refine (T_593 (T_189.mp h).1 : P_39 R_70) ⟨fun n => R_70.matrixUnit n n, ?_, fun n =>
    R_70.matrixUnit_ne_zero n n⟩
  exact
    { idem := fun n => by
        change R_70.matrixUnit n n * R_70.matrixUnit n n = R_70.matrixUnit n n
        rw [R_70.matrixUnit_mul, ite_eq_left rfl]
      ortho := fun i j hij => by
        change R_70.matrixUnit i i * R_70.matrixUnit j j = 0
        rw [R_70.matrixUnit_mul, ite_eq_right hij] }

/-- **`SUB_8`**: the left socle of Bergman's ring `R_70` is the ideal of finite-rank elements
(only finitely many nonzero rows).  They lie in the socle (`R70.mem_soc`), and every other element
is invertible modulo them (`R_70 / I = ℚ((t))` is a field), so a larger socle would contain `1`. -/
theorem R_70_mem_socle_iff (x : R_70) : x ∈ Ring.socle R_70 ↔ R70.FinRk x :=
  mem_socle_iff_of_exists_mul_sub_one
    (fun _ hy => (socle_eq_sSup_atoms R_70).symm ▸ R70.mem_soc hy)
    (fun _ hy => R70.exists_left_inv hy) R_70_not_isSemisimpleRing x

/-- `Ring.socle R_70` as a set (`R_70_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_70_socle_eq :
    (Ring.socle R_70 : Set R_70) = {x : R_70 | R70.FinRk x} :=
  Set.ext fun y => R_70_mem_socle_iff (x := y)

/-- **`SUB_7`**: the right socle of `R_70` is also the ideal of finite-rank elements. -/
theorem R_70_mem_socle_op_iff (x : R_70ᵐᵒᵖ) : x ∈ Ring.socle R_70ᵐᵒᵖ ↔ R70.FinRk x.unop := by
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  exact op_mem_socle_iff_of_exists_mul_sub_one
    (fun _ hy => (socle_eq_sSup_atoms R_70ᵐᵒᵖ).symm ▸ R70.mem_soc_op (x := MulOpposite.op _) hy)
    (fun _ hy => R70.exists_right_inv hy) R_70_not_isSemisimpleRing x

/-- `R_70sub F` *is* Šter's `S(F, F)`: `R70.toSterS` is the identity on underlying maps, so it is a
ring isomorphism. -/
noncomputable def R70.sterEquiv (F : Type*) [Field F] : ↥(R_70sub F) ≃+* ↥(SterS.sub F F) :=
  { R70.toSterS F with
    invFun := fun y => ⟨SterS.toEnd y.val, mem_R_70sub.2
      (show Toeplitz_70 (SterS.toEnd y.val) from SterS.mem_sub_self_iff.1 y.property)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- **Units** (`SUBSET_000002`): `R_70 = S(ℚ, ℚ)` is inverse-closed in the column-finite matrices
(`SterS.isUnit_sub_iff`), so its units are exactly the matrices bijective as operators on
`ℚ^(ℕ)`. -/
theorem R_70_mem_units_iff (x : R_70) :
    x ∈ units R_70 ↔ Function.Bijective (Subtype.val x : E_70 ℚ) := by
  change IsUnit x ↔ _
  rw [← isUnit_map_iff (R70.sterEquiv ℚ)]
  exact SterS.isUnit_sub_iff ℚ (R70.sterEquiv ℚ x)

/-- `units R_70` as a set (`R_70_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_70_units_eq :
    (units R_70 : Set R_70) =
      {x : R_70 | Function.Bijective (Subtype.val x : E_70 ℚ)} :=
  Set.ext fun y => R_70_mem_units_iff (x := y)

/-- **Nilpotents** (`SUBSET_000003`): a matrix `x ∈ R_70` is nilpotent iff its rows vanish past some
`N` and its top-left `N × N` block is a nilpotent matrix over `ℚ` (`SterS.isNilpotent_sub_iff`). -/
theorem R_70_mem_nilpotents_iff_isNilpotent (x : R_70) :
    x ∈ nilpotents R_70 ↔ ∃ N, RowsVanish N (Subtype.val x : E_70 ℚ) ∧
      IsNilpotent (Matrix.of fun i j : Fin N => entry_70 (Subtype.val x : E_70 ℚ) i j) := by
  change IsNilpotent x ↔ _
  rw [← IsNilpotent.map_iff (R70.sterEquiv ℚ).injective]
  exact SterS.isNilpotent_sub_iff ℚ (R70.sterEquiv ℚ x)

/-- **Nilpotents** (`SUBSET_000003`): a matrix `x ∈ R_70` is nilpotent iff its rows vanish past some
`N` and its top-left `N × N` block over `ℚ` has characteristic polynomial `X ^ N`. -/
theorem R_70_mem_nilpotents_iff (x : R_70) :
    x ∈ nilpotents R_70 ↔ ∃ N, RowsVanish N (Subtype.val x : E_70 ℚ) ∧
      (Matrix.of fun i j : Fin N => entry_70 (Subtype.val x : E_70 ℚ) i j).charpoly =
        Polynomial.X ^ N := by
  simp only [R_70_mem_nilpotents_iff_isNilpotent, matrix_isNilpotent_iff_charpoly_eq_X_pow,
    Fintype.card_fin]

/-- `nilpotents R_70` as a set (`R_70_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_70_nilpotents_eq :
    (nilpotents R_70 : Set R_70) =
      {x : R_70 | ∃ N, RowsVanish N (Subtype.val x : E_70 ℚ) ∧
        (Matrix.of fun i j : Fin N => entry_70 (Subtype.val x : E_70 ℚ) i j).charpoly =
          Polynomial.X ^ N} :=
  Set.ext fun y => R_70_mem_nilpotents_iff (x := y)

end DartLean
