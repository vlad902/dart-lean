module

public import DartLean.Slop.Rings.R_26.Def
public import DartLean.Slop.Rings.R_110.Subsets
public import DartLean.Slop.Matrix.SkewMatrixSubsets
public import DartLean.Slop.Radicals.MatrixJacobson
public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.PowerSeries.TrivExtFamilySubsets
public import DartLean.Slop.Rings.R_197.SemifirMatrixIdempotents
public import DartLean.Slop.RingProperties.P_63.Meta
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! # Subsets of `RING_000026 = M₂(R_110)`

`R_110 = k[x; σ]/(x²)` is local with `J = (x)`, `J² = 0`; its constant-coefficient map
`R_110.coeff0 : R_110 →+* k` (through `R_110EquivOpDual`) is a surjective ring hom with kernel `J`,
split by `R_110.const : k →+* R_110`.  `J` is also the prime radical, both singular ideals and both
socles of `R_110` (`R_110/Subsets.lean`).  For `M₂`:

* `J`, prime radical, singular ideals and socles of `M₂(R_110)` are all `M₂(J)`
  (`ring_jacobson_matrix`, `MatrixRows.*`);
* units: `X` is a unit iff its image in `M₂(k)` is invertible, i.e. has nonzero determinant;
* nilpotents: `X` is nilpotent iff its image in `M₂(k)` squares to zero;
* idempotents: `0`, `1` and the conjugates of `E₁₁` (lift from the field `k` across the
  square-zero kernel `M₂(J)`);
* zero divisors: `M₂(R_110)` is left Artinian, so they are the non-units. -/

namespace DartLean

universe u

namespace R_110

variable (prm : R_110.Param.{u})

/-- The constant-coefficient map `(Dual k)ᵐᵒᵖ → k`. -/
noncomputable def dualFst : SkewSquareZero.Dual prm.k →+* prm.k where
  toFun := TrivSqZeroExt.fst
  map_one' := rfl
  map_mul' x y := TrivSqZeroExt.fst_mul x y
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The inclusion of constants `k → Dual k`. -/
noncomputable def dualInl : prm.k →+* SkewSquareZero.Dual prm.k where
  toFun := TrivSqZeroExt.inl
  map_one' := rfl
  map_mul' x y := TrivSqZeroExt.inl_mul (SkewSquareZero.Twist prm.k) x y
  map_zero' := TrivSqZeroExt.inl_zero (SkewSquareZero.Twist prm.k)
  map_add' x y := TrivSqZeroExt.inl_add (SkewSquareZero.Twist prm.k) x y

/-- The constant coefficient `R_110 → k`, `a + bx ↦ a`. -/
noncomputable def coeff0 : R_110 prm →+* prm.k :=
  (RingHom.fromOpposite (dualFst prm) fun _ _ => Commute.all _ _).comp
    (R_110EquivOpDual prm).toRingHom

theorem coeff0_apply (x : R_110 prm) :
    coeff0 prm x = TrivSqZeroExt.fst (R_110EquivOpDual prm x).unop := rfl

/-- The constants `k → R_110`, a ring-hom section of `coeff0`. -/
noncomputable def const : prm.k →+* R_110 prm :=
  (R_110EquivOpDual prm).symm.toRingHom.comp
    (RingHom.toOpposite (dualInl prm) fun _ _ => by
      change Commute (TrivSqZeroExt.inl _) (TrivSqZeroExt.inl _)
      rw [Commute, SemiconjBy, ← TrivSqZeroExt.inl_mul, ← TrivSqZeroExt.inl_mul, mul_comm])

theorem coeff0_const (a : prm.k) : coeff0 prm (const prm a) = a := by
  simp only [coeff0, const, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, RingHom.fromOpposite_apply,
    RingHom.toOpposite_apply, MulOpposite.unop_op]
  rfl

theorem coeff0_eq_zero_iff (x : R_110 prm) : coeff0 prm x = 0 ↔ x ∈ Ring.jacobson (R_110 prm) :=
  (R_110_mem_jacobson_iff prm x).symm

theorem mul_eq_zero_of_coeff0 {x y : R_110 prm} (hx : coeff0 prm x = 0) (hy : coeff0 prm y = 0) :
    x * y = 0 :=
  SkewSquareZero.jacobson_mul_eq_zero_of_equivOpDual (R_110EquivOpDual prm) x
    ((coeff0_eq_zero_iff prm x).mp hx) y ((coeff0_eq_zero_iff prm y).mp hy)

/-- The kernel of `M₂(R_110) → M₂(k)` has all products zero. -/
theorem mapMatrix_mul_eq_zero {X Y : Matrix (Fin 2) (Fin 2) (R_110 prm)}
    (hX : (coeff0 prm).mapMatrix X = 0) (hY : (coeff0 prm).mapMatrix Y = 0) : X * Y = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_coeff0 prm
    (congrFun (congrFun hX i) k) (congrFun (congrFun hY k) j)

end R_110

variable (prm : R_26.Param.{u})

local instance : IsLocalRing (R_110 prm) := P_23_R_110 prm

/-- **`SUB_1` (Jacobson radical) for `RING_000026`**: `M₂(J(R_110))`. -/
theorem R_26_mem_jacobson_iff (X : R_26 prm) :
    X ∈ Ring.jacobson (R_26 prm) ↔ ∀ i j,
      TrivSqZeroExt.fst (R_110EquivOpDual prm ((X : Matrix (Fin 2) (Fin 2) (R_110 prm)) i j)).unop
        = 0 := by
  change X ∈ Ring.jacobson (Matrix (Fin 2) (Fin 2) (R_110 prm)) ↔ _
  rw [ring_jacobson_matrix, Ideal.mem_matrix]
  exact forall₂_congr fun i j => R_110_mem_jacobson_iff prm _

/-- `Ring.jacobson (R_26 prm)` as a set (`R_26_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_26_jacobson_eq :
    (Ring.jacobson (R_26 prm) : Set (R_26 prm)) = {X : R_26 prm | ∀ i j,
      TrivSqZeroExt.fst (R_110EquivOpDual prm ((X : Matrix (Fin 2) (Fin 2) (R_110 prm)) i j)).unop
        = 0} :=
  Set.ext (R_26_mem_jacobson_iff prm)

/-- **`SUB_11` (prime radical) for `RING_000026`**: `M₂(J(R_110))`, since `k` is a domain and
`J(R_110)² = 0` (`MatrixRows.mem_primeRadical_iff_of_sq_ker`). -/
theorem R_26_mem_primeRadical_iff (X : R_26 prm) :
    X ∈ primeRadical (R_26 prm) ↔ ∀ i j,
      TrivSqZeroExt.fst (R_110EquivOpDual prm ((X : Matrix (Fin 2) (Fin 2) (R_110 prm)) i j)).unop
        = 0 :=
  MatrixRows.mem_primeRadical_iff_of_sq_ker (R_110.coeff0 prm)
    (fun _ _ ha hb => R_110.mul_eq_zero_of_coeff0 prm ha hb)
    (X : Matrix (Fin 2) (Fin 2) (R_110 prm))

/-- `primeRadical (R_26 prm)` as a set (`R_26_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_26_primeRadical_eq :
    (primeRadical (R_26 prm) : Set (R_26 prm)) = {X : R_26 prm | ∀ i j,
      TrivSqZeroExt.fst (R_110EquivOpDual prm ((X : Matrix (Fin 2) (Fin 2) (R_110 prm)) i j)).unop
        = 0} :=
  Set.ext (R_26_mem_primeRadical_iff prm)

/-- **`SUB_6` (left singular ideal) for `RING_000026`**: `M₂(Z(R_110)) = M₂(J(R_110))`. -/
theorem R_26_mem_singularIdeal_iff (X : R_26 prm) :
    X ∈ singularIdeal (R_26 prm) ↔ ∀ i j,
      TrivSqZeroExt.fst (R_110EquivOpDual prm ((X : Matrix (Fin 2) (Fin 2) (R_110 prm)) i j)).unop
        = 0 := by
  change X ∈ singularIdeal (Matrix (Fin 2) (Fin 2) (R_110 prm)) ↔ _
  rw [MatrixRows.mem_singularIdeal_iff]
  exact forall₂_congr fun i j => R_110_mem_singularIdeal_iff prm _

/-- `singularIdeal (R_26 prm)` as a set (`R_26_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_26_singularIdeal_eq :
    (singularIdeal (R_26 prm) : Set (R_26 prm)) = {X : R_26 prm | ∀ i j,
      TrivSqZeroExt.fst (R_110EquivOpDual prm ((X : Matrix (Fin 2) (Fin 2) (R_110 prm)) i j)).unop
        = 0} :=
  Set.ext (R_26_mem_singularIdeal_iff prm)

/-- **`SUB_5` (right singular ideal) for `RING_000026`**: `M₂(J(R_110))` again. -/
theorem R_26_mem_singularIdeal_op_iff (X : (R_26 prm)ᵐᵒᵖ) :
    X ∈ singularIdeal (R_26 prm)ᵐᵒᵖ ↔ ∀ i j,
      TrivSqZeroExt.fst
        (R_110EquivOpDual prm ((X.unop : Matrix (Fin 2) (Fin 2) (R_110 prm)) i j)).unop = 0 := by
  change X ∈ singularIdeal (Matrix (Fin 2) (Fin 2) (R_110 prm))ᵐᵒᵖ ↔ _
  rw [MatrixRows.op_mem_singularIdeal_iff]
  exact forall₂_congr fun i j =>
    SkewSquareZero.op_mem_singularIdeal_iff_of_equivOpDual (R_110EquivOpDual prm) _

/-- `singularIdeal (R_26 prm)ᵐᵒᵖ` as a set (`R_26_mem_singularIdeal_op_iff`). -/
@[dart_ring_fact]
theorem R_26_singularIdeal_op_eq :
    (singularIdeal (R_26 prm)ᵐᵒᵖ : Set (R_26 prm)ᵐᵒᵖ) = {X : (R_26 prm)ᵐᵒᵖ | ∀ i j,
      TrivSqZeroExt.fst
        (R_110EquivOpDual prm ((X.unop : Matrix (Fin 2) (Fin 2) (R_110 prm)) i j)).unop = 0} :=
  Set.ext (R_26_mem_singularIdeal_op_iff prm)

/-- **`SUB_8` (left socle) for `RING_000026`**: `M₂(Soc(R_110)) = M₂(J(R_110))`. -/
theorem R_26_mem_socle_iff (X : R_26 prm) :
    X ∈ Ring.socle (R_26 prm) ↔ ∀ i j,
      TrivSqZeroExt.fst (R_110EquivOpDual prm ((X : Matrix (Fin 2) (Fin 2) (R_110 prm)) i j)).unop
        = 0 := by
  change X ∈ Ring.socle (Matrix (Fin 2) (Fin 2) (R_110 prm)) ↔ _
  rw [MatrixRows.mem_socle_iff]
  exact forall₂_congr fun i j => R_110_mem_socle_iff prm _

/-- `Ring.socle (R_26 prm)` as a set (`R_26_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_26_socle_eq :
    (Ring.socle (R_26 prm) : Set (R_26 prm)) = {X : R_26 prm | ∀ i j,
      TrivSqZeroExt.fst (R_110EquivOpDual prm ((X : Matrix (Fin 2) (Fin 2) (R_110 prm)) i j)).unop
        = 0} :=
  Set.ext (R_26_mem_socle_iff prm)

/-- **`SUB_7` (right socle) for `RING_000026`**: `M₂(J(R_110))` again. -/
theorem R_26_mem_socle_op_iff (X : (R_26 prm)ᵐᵒᵖ) :
    X ∈ Ring.socle (R_26 prm)ᵐᵒᵖ ↔ ∀ i j,
      TrivSqZeroExt.fst
        (R_110EquivOpDual prm ((X.unop : Matrix (Fin 2) (Fin 2) (R_110 prm)) i j)).unop = 0 := by
  change X ∈ Ring.socle (Matrix (Fin 2) (Fin 2) (R_110 prm))ᵐᵒᵖ ↔ _
  rw [MatrixRows.op_mem_socle_iff]
  exact forall₂_congr fun i j =>
    SkewSquareZero.op_mem_socle_iff_of_equivOpDual (R_110EquivOpDual prm) _

/-- `Ring.socle (R_26 prm)ᵐᵒᵖ` as a set (`R_26_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_26_socle_op_eq :
    (Ring.socle (R_26 prm)ᵐᵒᵖ : Set (R_26 prm)ᵐᵒᵖ) = {X : (R_26 prm)ᵐᵒᵖ | ∀ i j,
      TrivSqZeroExt.fst
        (R_110EquivOpDual prm ((X.unop : Matrix (Fin 2) (Fin 2) (R_110 prm)) i j)).unop = 0} :=
  Set.ext (R_26_mem_socle_op_iff prm)

/-- **`SUB_2` (units) for `RING_000026`**: a matrix is a unit iff its image in `M₂(k)` (constant
coefficients) has nonzero determinant; the kernel `M₂(J)` of `M₂(R_110) ↠ M₂(k)` is the Jacobson
radical. -/
theorem R_26_mem_units_iff (X : R_26 prm) :
    X ∈ units (R_26 prm) ↔
      ((X : Matrix (Fin 2) (Fin 2) (R_110 prm)).map
        fun x => TrivSqZeroExt.fst (R_110EquivOpDual prm x).unop).det ≠ 0 := by
  change IsUnit (X : Matrix (Fin 2) (Fin 2) (R_110 prm)) ↔ _
  let f := (R_110.coeff0 prm).mapMatrix (m := Fin 2)
  have hf : Function.Surjective f := fun N =>
    ⟨N.map (R_110.const prm), by ext i j; exact R_110.coeff0_const prm _⟩
  refine (isUnit_iff_isUnit_map_of_ker_le_jacobson f hf (fun N hN => ?_)).trans ?_
  · change N ∈ Ring.jacobson (R_26 prm)
    rw [R_26_mem_jacobson_iff]
    intro i j
    exact congrFun (congrFun hN i) j
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rfl

/-- `units (R_26 prm)` as a set (`R_26_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_26_units_eq :
    units (R_26 prm) = {X : R_26 prm | ((X : Matrix (Fin 2) (Fin 2) (R_110 prm)).map
        fun x => TrivSqZeroExt.fst (R_110EquivOpDual prm x).unop).det ≠ 0} :=
  Set.ext (R_26_mem_units_iff prm)

/-- **`SUB_9` (zero divisors) for `RING_000026`**: `M₂(R_110)` is left Artinian
(`MP_2_P_63`, `P_63_left_R_110`), so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_26_zeroDivisors_eq : zeroDivisors (R_26 prm) = (units (R_26 prm))ᶜ := by
  have : IsArtinianRing (Matrix (Fin 2) (Fin 2) (R_110 prm)) :=
    MP_2_P_63 2 two_pos (P_63_left_R_110 prm)
  exact zeroDivisors_eq_compl_units_of_artinian (R := Matrix (Fin 2) (Fin 2) (R_110 prm))

/-- **`SUB_3` (nilpotents) for `RING_000026`**: the matrices whose image in `M₂(k)` squares to
zero.  `⟸`: `X²` then lies in the kernel `M₂(J)`, all of whose products vanish, so `X⁴ = 0`.
`⟹`: a nilpotent `2 × 2` matrix over the field `k` squares to zero. -/
theorem R_26_mem_nilpotents_iff (X : R_26 prm) :
    X ∈ nilpotents (R_26 prm) ↔
      ((X : Matrix (Fin 2) (Fin 2) (R_110 prm)).map
        fun x => TrivSqZeroExt.fst (R_110EquivOpDual prm x).unop) ^ 2 = 0 := by
  change IsNilpotent (X : Matrix (Fin 2) (Fin 2) (R_110 prm)) ↔ _
  set Y : Matrix (Fin 2) (Fin 2) (R_110 prm) := X
  let f := (R_110.coeff0 prm).mapMatrix (m := Fin 2)
  have hf : ∀ Z : Matrix (Fin 2) (Fin 2) (R_110 prm),
      Z.map (fun x => TrivSqZeroExt.fst (R_110EquivOpDual prm x).unop) = f Z := fun Z => rfl
  rw [hf, ← map_pow]
  constructor
  · rintro ⟨k, hk⟩
    have h1 : IsNilpotent (f Y) := ⟨k, by rw [← map_pow, hk, map_zero]⟩
    rw [map_pow]
    exact matrix_fin_two_sq_eq_zero_of_isNilpotent h1
  · intro h
    refine ⟨4, ?_⟩
    rw [show 4 = 2 + 2 from rfl, pow_add]
    exact R_110.mapMatrix_mul_eq_zero prm h h

/-- `nilpotents (R_26 prm)` as a set (`R_26_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_26_nilpotents_eq :
    nilpotents (R_26 prm) = {X : R_26 prm | ((X : Matrix (Fin 2) (Fin 2) (R_110 prm)).map
        fun x => TrivSqZeroExt.fst (R_110EquivOpDual prm x).unop) ^ 2 = 0} :=
  Set.ext (R_26_mem_nilpotents_iff prm)

/-- **`SUB_4` (idempotents) for `RING_000026`**: `0`, `1` and the conjugates `v E₁₁ v⁻¹` of the
matrix unit `E₁₁`.  Over the field `k` this is `R_197.isIdempotentElem_iff`; it lifts along
`M₂(R_110) ↠ M₂(k)`, whose kernel has all products zero (`R_197.exists_conj_of_sqZero`). -/
theorem R_26_mem_idempotents_iff (X : R_26 prm) :
    X ∈ idempotents (R_26 prm) ↔ X = 0 ∨ X = 1 ∨
      ∃ v : (Matrix (Fin 2) (Fin 2) (R_110 prm))ˣ, (X : Matrix (Fin 2) (Fin 2) (R_110 prm)) =
        (v : Matrix (Fin 2) (Fin 2) (R_110 prm)) * Matrix.single 0 0 1 *
          ((v⁻¹ : (Matrix (Fin 2) (Fin 2) (R_110 prm))ˣ) : Matrix (Fin 2) (Fin 2) (R_110 prm)) := by
  change IsIdempotentElem (X : Matrix (Fin 2) (Fin 2) (R_110 prm)) ↔ _
  set Y : Matrix (Fin 2) (Fin 2) (R_110 prm) := X
  have hE : IsIdempotentElem (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) (R_110 prm)) := by
    change Matrix.single 0 0 1 * Matrix.single 0 0 1 =
      (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) (R_110 prm))
    rw [Matrix.single_mul_single_same, mul_one]
  constructor
  · intro hX
    let g : Matrix (Fin 2) (Fin 2) (R_110 prm) →+* Matrix (Fin 2) (Fin 2) prm.k :=
      (R_110.coeff0 prm).mapMatrix
    have hsq : ∀ x y, g x = 0 → g y = 0 → x * y = 0 := fun _ _ hx hy =>
      R_110.mapMatrix_mul_eq_zero prm hx hy
    have hfree : ∀ I : Ideal prm.k, I.FG → Module.Free prm.k I := fun _ _ => inferInstance
    rcases (R_197.isIdempotentElem_iff hfree (g Y)).mp (hX.map g) with h0 | h1 | ⟨w, hw⟩
    · left
      rw [← hX.eq]
      exact hsq Y Y h0 h0
    · right; left
      have h1' : g (1 - Y) = 0 := by rw [map_sub, map_one, h1, sub_self]
      have := hsq _ _ h1' h1'
      rw [hX.one_sub.eq] at this
      exact (sub_eq_zero.mp this).symm
    · right; right
      let s : Matrix (Fin 2) (Fin 2) prm.k →+* Matrix (Fin 2) (Fin 2) (R_110 prm) :=
        (R_110.const prm).mapMatrix
      let U : (Matrix (Fin 2) (Fin 2) (R_110 prm))ˣ := Units.map s.toMonoidHom w
      let e₀ : Matrix (Fin 2) (Fin 2) (R_110 prm) := (U : Matrix (Fin 2) (Fin 2) (R_110 prm)) *
        Matrix.single 0 0 1 *
          ((U⁻¹ : (Matrix (Fin 2) (Fin 2) (R_110 prm))ˣ) : Matrix (Fin 2) (Fin 2) (R_110 prm))
      have he₀ : IsIdempotentElem e₀ := R_197.isIdempotentElem_conj U hE
      have hgs : ∀ Z, g (s Z) = Z := fun Z => by
        ext i j
        exact R_110.coeff0_const prm _
      have hgE : g (Matrix.single 0 0 1) = Matrix.single 0 0 1 := by
        refine Matrix.ext fun i j => ?_
        simp only [g, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.single_apply]
        split_ifs <;> simp
      have hge : g Y = g e₀ := by
        rw [hw]
        simp only [e₀, U, map_mul, Units.coe_map, Units.coe_map_inv, RingHom.toMonoidHom_eq_coe,
          MonoidHom.coe_ofClass, hgs, hgE]
      obtain ⟨v, hv⟩ := R_197.exists_conj_of_sqZero g hsq hX he₀ hge
      refine ⟨v * U, ?_⟩
      rw [hv]
      simp only [e₀, Units.val_mul, _root_.mul_inv_rev, mul_assoc]
  · rintro (h | h | ⟨v, hv⟩)
    · rw [show Y = 0 from h]; exact IsIdempotentElem.zero
    · rw [show Y = 1 from h]; exact IsIdempotentElem.one
    · rw [hv]; exact R_197.isIdempotentElem_conj v hE

/-- `idempotents (R_26 prm)` as a set (`R_26_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_26_idempotents_eq :
    idempotents (R_26 prm) = {X : R_26 prm | X = 0 ∨ X = 1 ∨
      ∃ v : (Matrix (Fin 2) (Fin 2) (R_110 prm))ˣ, (X : Matrix (Fin 2) (Fin 2) (R_110 prm)) =
        (v : Matrix (Fin 2) (Fin 2) (R_110 prm)) * Matrix.single 0 0 1 *
          ((v⁻¹ : (Matrix (Fin 2) (Fin 2) (R_110 prm))ˣ) : Matrix (Fin 2) (Fin 2) (R_110 prm))} :=
  Set.ext (R_26_mem_idempotents_iff prm)

end DartLean
