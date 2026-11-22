module

public import DartLean.Slop.Rings.R_196.Subsets
public import DartLean.Slop.Matrix.SkewMatrixSubsets
public import DartLean.Slop.Radicals.MatrixJacobson
public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Slop.PowerSeries.TrivExtFamilySubsets
public import DartLean.Slop.Rings.R_197.Idempotents
public import DartLean.Slop.Rings.R_197.ZeroDivisors

@[expose] public section

namespace DartLean

universe u

/-! # Subsets of `RING_000197 = M₂(R_196)`

`R_196 = A8 ⋉ M` has Jacobson radical, prime radical and (left and right) singular ideals all equal
to the square-zero ideal `0 ⋉ M`.  For `M₂`, `J(Mₙ(R)) = Mₙ(J(R))` (`ring_jacobson_matrix`),
`Z(Mₙ(R)) = Mₙ(Z(R))` on each side (`MatrixRows.mem_singularIdeal_iff`,
`MatrixRows.op_mem_singularIdeal_iff`), and the prime radical is `M₂(0 ⋉ M)` because `A8` is a
domain and `0 ⋉ M` squares to zero (`MatrixRows.mem_primeRadical_iff_of_sq_ker`).  Units lift
along `M₂(R_196) ↠ M₂(A8)`, whose kernel lies in the radical. -/

section

/-! ### Socles of `RING_000197 = M₂(R_196)` (`SUB_8` left, `SUB_7` right)

`Soc(Mₙ(R)) = Mₙ(Soc R)` on each side (`MatrixRows.mem_socle_iff`,
`MatrixRows.op_mem_socle_iff`), and `Soc(R_196) = 0 ⋉ Soc(D/W)` on each side
(`R_196_mem_socle_iff`, `R_196_mem_socle_op_iff`). -/

/-- **`SUB_8` (left socle) for `RING_000197`**: `M₂(0 ⋉ Soc(_{A8} D/W))`. -/
theorem R_197_mem_socle_iff (prm : R_196.Param.{u}) (X : R_197 prm) :
    X ∈ Ring.socle (R_197 prm) ↔
      ∀ i j, TrivSqZeroExt.fst ((X : Matrix (Fin 2) (Fin 2) (R_196.T prm)) i j) = 0 ∧
        TrivSqZeroExt.snd ((X : Matrix (Fin 2) (Fin 2) (R_196.T prm)) i j) ∈
          TauCeti.socle FreeField.R196.A8 (R_196.M prm) := by
  change X ∈ Ring.socle (Matrix (Fin 2) (Fin 2) (R_196 prm)) ↔ _
  rw [MatrixRows.mem_socle_iff]
  exact forall₂_congr fun i j => R_196_mem_socle_iff prm (X i j)


/-- **`SUB_7` (right socle) for `RING_000197`**: `M₂(0 ⋉ Soc((D/W)_{A8}))`. -/
theorem R_197_mem_socle_op_iff (prm : R_196.Param.{u}) (X : (R_197 prm)ᵐᵒᵖ) :
    X ∈ Ring.socle (R_197 prm)ᵐᵒᵖ ↔
      ∀ i j, TrivSqZeroExt.fst ((X.unop : Matrix (Fin 2) (Fin 2) (R_196.T prm)) i j) = 0 ∧
        TrivSqZeroExt.snd ((X.unop : Matrix (Fin 2) (Fin 2) (R_196.T prm)) i j) ∈
          TauCeti.socle FreeField.R196.A8ᵐᵒᵖ (R_196.M prm) := by
  change X ∈ Ring.socle (Matrix (Fin 2) (Fin 2) (R_196 prm))ᵐᵒᵖ ↔ _
  rw [MatrixRows.op_mem_socle_iff]
  exact forall₂_congr fun i j => R_196_mem_socle_op_iff prm (MulOpposite.op (X.unop i j))

end

namespace R_196

open _root_.TrivSqZeroExt

variable {prm : R_197.Param.{u}}

theorem mem_jacobson_T_iff (x : T prm) : x ∈ Ring.jacobson (T prm) ↔ x.fst = 0 := by
  refine ⟨fst_eq_zero_of_mem_jacobson, fun h => ?_⟩
  rw [DartLean.TrivSqZeroExt.mem_jacobson_iff, h]
  exact zero_mem _

end R_196

/-- **`SUB_1` (Jacobson radical) for `RING_000197`**: `M₂(0 ⋉ D/W)`, the matrices whose entries
all have zero `A8`-part. -/
theorem R_197_mem_jacobson_iff (prm : R_196.Param.{u}) (X : R_197 prm) :
    X ∈ Ring.jacobson (R_197 prm) ↔
      ∀ i j, TrivSqZeroExt.fst ((X : Matrix (Fin 2) (Fin 2) (R_196.T prm)) i j) = 0 := by
  change X ∈ Ring.jacobson (Matrix (Fin 2) (Fin 2) (R_196.T prm)) ↔ _
  rw [ring_jacobson_matrix, Ideal.mem_matrix]
  exact forall₂_congr fun i j => R_196.mem_jacobson_T_iff _

/-- `Ring.jacobson (R_197 prm)` as a set (`R_197_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_197_jacobson_eq (prm : R_197.Param.{u}) :
    (Ring.jacobson (R_197 prm) : Set (R_197 prm)) =
      {X : R_197 prm | ∀ i j, TrivSqZeroExt.fst ((X : Matrix (Fin 2) (Fin 2) (R_196.T prm)) i j) =
        0} :=
  Set.ext fun y => R_197_mem_jacobson_iff (X := y)


/-- **`SUB_2` (units) for `RING_000197`**: a matrix is a unit iff its image in `M₂(A8)` (forget the
`D/W`-parts) is a unit. -/
theorem R_197_mem_units_iff (prm : R_196.Param.{u}) (X : R_197 prm) :
    X ∈ units (R_197 prm) ↔
      IsUnit ((X : Matrix (Fin 2) (Fin 2) (R_196.T prm)).map TrivSqZeroExt.fst) := by
  change IsUnit (X : Matrix (Fin 2) (Fin 2) (R_196.T prm)) ↔ _
  let f := (TrivSqZeroExt.fstRingHom FreeField.R196.A8 (R_196.M prm)).mapMatrix (m := Fin 2)
  have hf : Function.Surjective f := fun N =>
    ⟨N.map TrivSqZeroExt.inl, by ext i j; simp [f]⟩
  refine (isUnit_iff_isUnit_map_of_ker_le_jacobson f hf (fun N hN => ?_)).trans Iff.rfl
  change N ∈ Ring.jacobson (R_197 prm)
  rw [R_197_mem_jacobson_iff]
  intro i j
  simpa [f] using congrFun (congrFun hN i) j

/-- `units (R_197 prm)` as a set (`R_197_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_197_units_eq (prm : R_197.Param.{u}) :
    (units (R_197 prm) : Set (R_197 prm)) =
      {X : R_197 prm | IsUnit ((X : Matrix (Fin 2) (Fin 2) (R_196.T prm)).map TrivSqZeroExt.fst)} :=
  Set.ext fun y => R_197_mem_units_iff (X := y)


/-- **`SUB_11` (prime radical) for `RING_000197`**: `M₂(0 ⋉ D/W)`. -/
theorem R_197_mem_primeRadical_iff (prm : R_196.Param.{u}) (X : R_197 prm) :
    X ∈ primeRadical (R_197 prm) ↔
      ∀ i j, TrivSqZeroExt.fst ((X : Matrix (Fin 2) (Fin 2) (R_196.T prm)) i j) = 0 :=
  MatrixRows.mem_primeRadical_iff_of_sq_ker
    (TrivSqZeroExt.fstRingHom FreeField.R196.A8 (R_196.M prm))
    (fun _ _ ha hb => R_196.mul_eq_zero_of_fst ha hb) (X : Matrix (Fin 2) (Fin 2) (R_196.T prm))

/-- `primeRadical (R_197 prm)` as a set (`R_197_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_197_primeRadical_eq (prm : R_197.Param.{u}) :
    (primeRadical (R_197 prm) : Set (R_197 prm)) =
      {X : R_197 prm | ∀ i j, TrivSqZeroExt.fst ((X : Matrix (Fin 2) (Fin 2) (R_196.T prm)) i j) =
        0} :=
  Set.ext fun y => R_197_mem_primeRadical_iff (X := y)


/-- **`SUB_6` (left singular ideal) for `RING_000197`**: `M₂(0 ⋉ D/W)`. -/
theorem R_197_mem_singularIdeal_iff (prm : R_196.Param.{u}) (X : R_197 prm) :
    X ∈ singularIdeal (R_197 prm) ↔
      ∀ i j, TrivSqZeroExt.fst ((X : Matrix (Fin 2) (Fin 2) (R_196.T prm)) i j) = 0 := by
  change X ∈ singularIdeal (Matrix (Fin 2) (Fin 2) (R_196 prm)) ↔ _
  rw [MatrixRows.mem_singularIdeal_iff]
  exact forall₂_congr fun i j => R_196_mem_singularIdeal_iff prm _

/-- `singularIdeal (R_197 prm)` as a set (`R_197_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_197_singularIdeal_eq (prm : R_197.Param.{u}) :
    (singularIdeal (R_197 prm) : Set (R_197 prm)) =
      {X : R_197 prm | ∀ i j, TrivSqZeroExt.fst ((X : Matrix (Fin 2) (Fin 2) (R_196.T prm)) i j) =
        0} :=
  Set.ext fun y => R_197_mem_singularIdeal_iff (X := y)


/-- **`SUB_5` (right singular ideal) for `RING_000197`**: `M₂(0 ⋉ D/W)`. -/
theorem R_197_mem_singularIdeal_op_iff (prm : R_196.Param.{u}) (X : (R_197 prm)ᵐᵒᵖ) :
    X ∈ singularIdeal (R_197 prm)ᵐᵒᵖ ↔
      ∀ i j, TrivSqZeroExt.fst ((X.unop : Matrix (Fin 2) (Fin 2) (R_196.T prm)) i j) = 0 := by
  change X ∈ singularIdeal (Matrix (Fin 2) (Fin 2) (R_196 prm))ᵐᵒᵖ ↔ _
  rw [MatrixRows.op_mem_singularIdeal_iff]
  exact forall₂_congr fun i j => R_196_mem_singularIdeal_op_iff prm _

/-- `singularIdeal (R_197 prm)ᵐᵒᵖ` as a set (`R_197_mem_singularIdeal_op_iff`). -/
@[dart_ring_fact]
theorem R_197_singularIdeal_op_eq (prm : R_197.Param.{u}) :
    (singularIdeal (R_197 prm)ᵐᵒᵖ : Set ((R_197 prm)ᵐᵒᵖ)) =
      {X : (R_197 prm)ᵐᵒᵖ | ∀ i j, TrivSqZeroExt.fst
        ((X.unop : Matrix (Fin 2) (Fin 2) (R_196.T prm)) i j) = 0} :=
  Set.ext fun y => R_197_mem_singularIdeal_op_iff (X := y)


/-- **`SUB_3` (nilpotents) for `RING_000197`**: the matrices whose image in `M₂(A8)` squares to
zero.  `⟸`: then `X²` has square-zero entries, so `X⁴ = 0`.  `⟹`: the image is nilpotent in
`M₂(A8) ⊆ M₂(D)`, and a nilpotent `2 × 2` matrix over a division ring squares to zero. -/
theorem R_197_mem_nilpotents_iff (prm : R_196.Param.{u}) (X : R_197 prm) :
    X ∈ nilpotents (R_197 prm) ↔
      ((X : Matrix (Fin 2) (Fin 2) (R_196.T prm)).map TrivSqZeroExt.fst) ^ 2 = 0 := by
  change IsNilpotent
    (X : Matrix (Fin 2) (Fin 2) (TrivSqZeroExt FreeField.R196.A8 (R_196.M prm))) ↔ _
  set Y : Matrix (Fin 2) (Fin 2) (TrivSqZeroExt FreeField.R196.A8 (R_196.M prm)) := X
  let f := (TrivSqZeroExt.fstRingHom FreeField.R196.A8 (R_196.M prm)).mapMatrix (m := Fin 2)
  have hf : ∀ Z : Matrix (Fin 2) (Fin 2) (R_196.T prm), Z.map TrivSqZeroExt.fst = f Z :=
    fun Z => rfl
  let g := (R_196.φ prm).mapMatrix (m := Fin 2)
  have hg : Function.Injective g := fun A B h => by
    ext i j
    exact R_196.φ_injective (congrFun (congrFun h i) j)
  constructor
  · rintro ⟨k, hk⟩
    have h1 : IsNilpotent (g (f Y)) := ⟨k, by
      rw [← map_pow, ← map_pow]
      exact (congrArg (fun Z => g (f Z)) hk).trans (by simp)⟩
    have h2 := matrix_fin_two_sq_eq_zero_of_isNilpotent h1
    rw [← map_pow] at h2
    rw [hf]
    exact hg (h2.trans (map_zero g).symm)
  · intro h
    rw [hf, ← map_pow] at h
    have hY2 : ∀ i j, TrivSqZeroExt.fst ((Y ^ 2) i j) = 0 := fun i j =>
      congrFun (congrFun h i) j
    refine ⟨4, ?_⟩
    rw [show 4 = 2 + 2 from rfl, pow_add]
    refine Matrix.ext fun i k => ?_
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun j _ => R_196.mul_eq_zero_of_fst (hY2 i j) (hY2 j k)

/-- `nilpotents (R_197 prm)` as a set (`R_197_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_197_nilpotents_eq (prm : R_197.Param.{u}) :
    (nilpotents (R_197 prm) : Set (R_197 prm)) =
      {X : R_197 prm | ((X : Matrix (Fin 2) (Fin 2) (R_196.T prm)).map TrivSqZeroExt.fst) ^ 2 = 0}
        :=
  Set.ext fun y => R_197_mem_nilpotents_iff (X := y)

/-- `idempotents (R_197 prm)` as a set (`R_197_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_197_idempotents_eq (prm : R_197.Param.{u}) :
    (idempotents (R_197 prm) : Set (R_197 prm)) =
      {X : R_197 prm | X = 0 ∨ X = 1 ∨ ∃ v : (R_196.M2T prm)ˣ, (X : R_196.M2T prm) =
        (v : R_196.M2T prm) * Matrix.single 0 0 1 * ((v⁻¹ : (R_196.M2T prm)ˣ) : R_196.M2T prm)} :=
  Set.ext fun y => R_197_mem_idempotents_iff (X := y)

/-- `Ring.socle (R_197 prm)` as a set (`R_197_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_197_socle_eq (prm : R_197.Param.{u}) :
    (Ring.socle (R_197 prm) : Set (R_197 prm)) =
      {X : R_197 prm | ∀ i j, TrivSqZeroExt.fst ((X : Matrix (Fin 2) (Fin 2) (R_196.T prm)) i j) = 0
        ∧ TrivSqZeroExt.snd ((X : Matrix (Fin 2) (Fin 2) (R_196.T prm)) i j) ∈ TauCeti.socle
        FreeField.R196.A8 (R_196.M prm)} :=
  Set.ext fun y => R_197_mem_socle_iff (X := y)

/-- `Ring.socle (R_197 prm)ᵐᵒᵖ` as a set (`R_197_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_197_socle_op_eq (prm : R_197.Param.{u}) :
    (Ring.socle (R_197 prm)ᵐᵒᵖ : Set ((R_197 prm)ᵐᵒᵖ)) =
      {X : (R_197 prm)ᵐᵒᵖ | ∀ i j, TrivSqZeroExt.fst
        ((X.unop : Matrix (Fin 2) (Fin 2) (R_196.T prm)) i j) = 0 ∧ TrivSqZeroExt.snd
        ((X.unop : Matrix (Fin 2) (Fin 2) (R_196.T prm)) i j) ∈ TauCeti.socle FreeField.R196.A8ᵐᵒᵖ
        (R_196.M prm)} :=
  Set.ext fun y => R_197_mem_socle_op_iff (X := y)

/-- `zeroDivisors (R_197 prm)` as a set (`R_197_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_197_zeroDivisors_eq (prm : R_197.Param.{u}) :
    (zeroDivisors (R_197 prm) : Set (R_197 prm)) =
      {X : R_197 prm | ¬ IsUnit
        ((X : Matrix (Fin 2) (Fin 2) (R_196.T prm)).map fun x => FreeField.R196.toW
        (TrivSqZeroExt.fst x))} :=
  Set.ext fun y => R_197_mem_zeroDivisors_iff (X := y)

end DartLean
