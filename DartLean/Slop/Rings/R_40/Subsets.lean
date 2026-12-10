module

public import DartLean.Slop.Rings.R_40.Def
public import DartLean.Slop.Rings.R_54.Subsets
public import DartLean.Slop.Rings.R_54.Dimension
public import DartLean.Slop.Matrix.SkewMatrixSubsets
public import DartLean.Slop.Radicals.MatrixJacobson
public import DartLean.Slop.PowerSeries.TrivExtFamilySubsets
public import DartLean.Slop.Rings.R_197.SemifirMatrixIdempotents
public import DartLean.Slop.Socle.MinIdealSocle
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-! # Subsets of `RING_000040 = M₂(R_54)`

`R_54 = ℤ_(2) ⋉ ℤ(2^∞)` is a commutative local ring with `J(R_54) = {x | 2 ∣ x.fst}`, prime
radical `0 ⋉ ℤ(2^∞)` (square-zero) and socle `(inr [1/2])`.  For `M₂`:

* `J(M₂(R)) = M₂(J(R))` (`ring_jacobson_matrix`);
* `primeRadical(M₂(R)) = M₂(0 ⋉ V)` (`MatrixRows.mem_primeRadical_iff_of_sq_ker`, `ℤ_(2)` a domain);
* `Soc(M₂(R)) = M₂(Soc R)` on each side (`MatrixRows.mem_socle_iff`,
  `MatrixRows.op_mem_socle_iff`);
* units: `R_54` is commutative, so `X` is a unit iff `det X` is;
* nilpotents: `X` is nilpotent iff its image in `M₂(ℤ_(2)) ⊆ M₂(ℚ)` squares to zero;
* idempotents: `0`, `1` and the conjugates of `E₁₁` (lift from the PID `ℤ_(2)` across the
  square-zero kernel `M₂(0 ⋉ V)`);
* zero divisors: exactly the non-units — a non-unit `X` is killed on the right by `adj(X)·s` or by
  `s·1`, where `s = inr [1/2]` spans the socle.

The singular ideals are not stated: `R_40` is P-injective on both sides (`R_40/P_95.lean`), so
both equal `J` (`T_100450`). -/

open TrivSqZeroExt

namespace DartLean

namespace R_40

theorem mul_eq_zero_of_fst' {x y : TrivSqZeroExt R_69 Zpinf} (hx : x.fst = 0) (hy : y.fst = 0) :
    x * y = 0 := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp [hx, hy]

/-- Products of two elements of `R_54` with zero `ℤ_(2)`-part vanish. -/
theorem mul_eq_zero_of_fst {x y : R_54} (hx : R_54toR_69 x = 0) (hy : R_54toR_69 y = 0) :
    x * y = 0 :=
  mul_eq_zero_of_fst' (x := x) (y := y) hx hy

/-- `inr [1/2]` spans the socle of `R_54`. -/
noncomputable abbrev s : R_54 := (inr R_54.half : TrivSqZeroExt R_69 Zpinf)

theorem mul_s (m : R_54) : m * s = (inr (TrivSqZeroExt.fst m • R_54.half) : TrivSqZeroExt R_69 Zpinf) :=
  R_54.mul_inr' m R_54.half

theorem mul_s_eq_zero_iff (m : R_54) : m * s = 0 ↔ (2 : R_69) ∣ TrivSqZeroExt.fst m := by
  rw [mul_s, ← R_54.smul_half_eq_zero_iff]
  exact ⟨fun h => by simpa using congrArg TrivSqZeroExt.snd h, fun h => by rw [h, inr_zero]⟩

theorem s_ne_zero : s ≠ 0 := R_54.inr_half_ne_zero

end R_40

/-- The left socle of `R_54` is the minimal ideal `(inr [1/2])`. -/
theorem R_54_socle_eq : Ring.socle R_54 =
    Ideal.span ({(inr R_54.half : TrivSqZeroExt R_69 Zpinf)} : Set (TrivSqZeroExt R_69 Zpinf)) :=
  socle_eq_of_isLeast _ (by rw [Ne, Ideal.span_singleton_eq_bot]; exact R_54.inr_half_ne_zero)
    R_54_isLeast

/-- **`SUB_1` (Jacobson radical) for `RING_000040`**: `M₂(J(R_54))`, the matrices all of whose
entries have `ℤ_(2)`-part divisible by `2`. -/
theorem R_40_mem_jacobson_iff (X : R_40) :
    X ∈ Ring.jacobson R_40 ↔
      ∀ i j, (2 : R_69) ∣ TrivSqZeroExt.fst ((X : Matrix (Fin 2) (Fin 2) R_54) i j) := by
  change X ∈ Ring.jacobson (Matrix (Fin 2) (Fin 2) R_54) ↔ _
  rw [ring_jacobson_matrix, Ideal.mem_matrix]
  exact forall₂_congr fun i j => R_54_mem_jacobson_iff _

/-- `Ring.jacobson R_40` as a set (`R_40_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_40_jacobson_eq :
    (Ring.jacobson R_40 : Set R_40) =
      {X : R_40 | ∀ i j, (2 : R_69) ∣ TrivSqZeroExt.fst ((X : Matrix (Fin 2) (Fin 2) R_54) i j)} :=
  Set.ext R_40_mem_jacobson_iff

/-- **`SUB_11` (prime radical) for `RING_000040`**: `M₂(0 ⋉ ℤ(2^∞))`. -/
theorem R_40_mem_primeRadical_iff (X : R_40) :
    X ∈ primeRadical R_40 ↔
      ∀ i j, TrivSqZeroExt.fst ((X : Matrix (Fin 2) (Fin 2) R_54) i j) = 0 :=
  MatrixRows.mem_primeRadical_iff_of_sq_ker R_54toR_69
    (fun _ _ ha hb => R_40.mul_eq_zero_of_fst ha hb) (X : Matrix (Fin 2) (Fin 2) R_54)

/-- `primeRadical R_40` as a set (`R_40_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_40_primeRadical_eq :
    (primeRadical R_40 : Set R_40) =
      {X : R_40 | ∀ i j, TrivSqZeroExt.fst ((X : Matrix (Fin 2) (Fin 2) R_54) i j) = 0} :=
  Set.ext R_40_mem_primeRadical_iff

/-- **`SUB_2` (units) for `RING_000040`**: `X` is a unit iff `det X` is, i.e. iff the
`ℤ_(2)`-part of `det X` is odd. -/
theorem R_40_mem_units_iff (X : R_40) :
    X ∈ units R_40 ↔
      ¬ (2 : R_69) ∣ TrivSqZeroExt.fst (Matrix.det (X : Matrix (Fin 2) (Fin 2) R_54)) := by
  change IsUnit (X : Matrix (Fin 2) (Fin 2) R_54) ↔ _
  rw [Matrix.isUnit_iff_isUnit_det]
  exact Set.ext_iff.mp R_54_units_eq _

/-- `units R_40` as a set (`R_40_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_40_units_eq :
    units R_40 = {X : R_40 |
      ¬ (2 : R_69) ∣ TrivSqZeroExt.fst (Matrix.det (X : Matrix (Fin 2) (Fin 2) R_54))} :=
  Set.ext R_40_mem_units_iff

/-- **`SUB_3` (nilpotents) for `RING_000040`**: the matrices whose image in `M₂(ℤ_(2))` squares to
zero.  `⟸`: `X²` then has entries in the square-zero ideal `0 ⋉ V`, so `X⁴ = 0`.  `⟹`: the image is
nilpotent in `M₂(ℤ_(2)) ⊆ M₂(Frac ℤ_(2))`, and a nilpotent `2 × 2` matrix over a field squares to
zero. -/
theorem R_40_mem_nilpotents_iff (X : R_40) :
    X ∈ nilpotents R_40 ↔
      ((X : Matrix (Fin 2) (Fin 2) R_54).map TrivSqZeroExt.fst) ^ 2 = 0 := by
  change IsNilpotent (X : Matrix (Fin 2) (Fin 2) R_54) ↔ _
  set Y : Matrix (Fin 2) (Fin 2) R_54 := X
  let f := R_54toR_69.mapMatrix (m := Fin 2)
  have hf : ∀ Z : Matrix (Fin 2) (Fin 2) R_54, Z.map TrivSqZeroExt.fst = f Z := fun Z => rfl
  let g := (algebraMap R_69 (FractionRing R_69)).mapMatrix (m := Fin 2)
  have hg : Function.Injective g := fun A B h => by
    ext i j
    exact IsFractionRing.injective R_69 (FractionRing R_69) (congrFun (congrFun h i) j)
  constructor
  · rintro ⟨k, hk⟩
    have h1 : IsNilpotent (g (f Y)) := ⟨k, by rw [← map_pow, ← map_pow, hk, map_zero, map_zero]⟩
    have h2 := matrix_fin_two_sq_eq_zero_of_isNilpotent h1
    rw [← map_pow] at h2
    rw [hf]
    exact hg (h2.trans (map_zero g).symm)
  · intro h
    rw [hf, ← map_pow] at h
    have hY2 : ∀ i j, R_54toR_69 ((Y ^ 2) i j) = 0 := fun i j => congrFun (congrFun h i) j
    refine ⟨4, ?_⟩
    rw [show 4 = 2 + 2 from rfl, pow_add]
    refine Matrix.ext fun i k => ?_
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun j _ => R_40.mul_eq_zero_of_fst (hY2 i j) (hY2 j k)

/-- `nilpotents R_40` as a set (`R_40_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_40_nilpotents_eq :
    nilpotents R_40 =
      {X : R_40 | ((X : Matrix (Fin 2) (Fin 2) R_54).map TrivSqZeroExt.fst) ^ 2 = 0} :=
  Set.ext R_40_mem_nilpotents_iff

/-- **`SUB_4` (idempotents) for `RING_000040`**: `0`, `1` and the conjugates `v E₁₁ v⁻¹` of the
matrix unit `E₁₁`.  Over the PID `ℤ_(2)` this is `R_197.isIdempotentElem_iff`; it lifts along
`M₂(R_54) ↠ M₂(ℤ_(2))`, whose kernel `M₂(0 ⋉ V)` has all products zero
(`R_197.exists_conj_of_sqZero`). -/
theorem R_40_mem_idempotents_iff (X : R_40) :
    X ∈ idempotents R_40 ↔ X = 0 ∨ X = 1 ∨
      ∃ v : (Matrix (Fin 2) (Fin 2) R_54)ˣ, (X : Matrix (Fin 2) (Fin 2) R_54) =
        (v : Matrix (Fin 2) (Fin 2) R_54) * Matrix.single 0 0 1 *
          ((v⁻¹ : (Matrix (Fin 2) (Fin 2) R_54)ˣ) : Matrix (Fin 2) (Fin 2) R_54) := by
  change IsIdempotentElem (X : Matrix (Fin 2) (Fin 2) R_54) ↔ _
  set Y : Matrix (Fin 2) (Fin 2) R_54 := X
  have hE : IsIdempotentElem (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) R_54) := by
    change Matrix.single 0 0 1 * Matrix.single 0 0 1 = (Matrix.single 0 0 1 : Matrix _ _ R_54)
    rw [Matrix.single_mul_single_same, mul_one]
  constructor
  · intro hX
    let g : Matrix (Fin 2) (Fin 2) R_54 →+* Matrix (Fin 2) (Fin 2) R_69 := R_54toR_69.mapMatrix
    have hsq : ∀ x y, g x = 0 → g y = 0 → x * y = 0 := fun x y hx hy => by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ => R_40.mul_eq_zero_of_fst
        (congrFun (congrFun hx i) k) (congrFun (congrFun hy k) j)
    have hfree : ∀ I : Ideal R_69, I.FG → Module.Free R_69 I := fun _ _ => inferInstance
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
      let s : Matrix (Fin 2) (Fin 2) R_69 →+* Matrix (Fin 2) (Fin 2) R_54 :=
        (TrivSqZeroExt.inlHom R_69 Zpinf).mapMatrix
      let U : (Matrix (Fin 2) (Fin 2) R_54)ˣ := Units.map s.toMonoidHom w
      let e₀ : Matrix (Fin 2) (Fin 2) R_54 := (U : Matrix (Fin 2) (Fin 2) R_54) *
        Matrix.single 0 0 1 * ((U⁻¹ : (Matrix (Fin 2) (Fin 2) R_54)ˣ) : Matrix (Fin 2) (Fin 2) R_54)
      have he₀ : IsIdempotentElem e₀ := R_197.isIdempotentElem_conj U hE
      have hgs : ∀ Z, g (s Z) = Z := fun Z => by ext i j; rfl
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

/-- `idempotents R_40` as a set (`R_40_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_40_idempotents_eq :
    idempotents R_40 = {X : R_40 | X = 0 ∨ X = 1 ∨
      ∃ v : (Matrix (Fin 2) (Fin 2) R_54)ˣ, (X : Matrix (Fin 2) (Fin 2) R_54) =
        (v : Matrix (Fin 2) (Fin 2) R_54) * Matrix.single 0 0 1 *
          ((v⁻¹ : (Matrix (Fin 2) (Fin 2) R_54)ˣ) : Matrix (Fin 2) (Fin 2) R_54)} :=
  Set.ext R_40_mem_idempotents_iff

/-- **`SUB_8` (left socle) for `RING_000040`**: `M₂((inr [1/2]))`. -/
theorem R_40_mem_socle_iff (X : R_40) :
    X ∈ Ring.socle R_40 ↔ ∀ i j, (X : Matrix (Fin 2) (Fin 2) R_54) i j ∈
      (Ideal.span ({(inr R_54.half : TrivSqZeroExt R_69 Zpinf)} :
        Set (TrivSqZeroExt R_69 Zpinf)) : Ideal R_54) := by
  change X ∈ Ring.socle (Matrix (Fin 2) (Fin 2) R_54) ↔ _
  rw [MatrixRows.mem_socle_iff, R_54_socle_eq]
  exact Iff.rfl

/-- `Ring.socle R_40` as a set (`R_40_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_40_socle_eq :
    (Ring.socle R_40 : Set R_40) = {X : R_40 | ∀ i j, (X : Matrix (Fin 2) (Fin 2) R_54) i j ∈
      (Ideal.span ({(inr R_54.half : TrivSqZeroExt R_69 Zpinf)} :
        Set (TrivSqZeroExt R_69 Zpinf)) : Ideal R_54)} :=
  Set.ext R_40_mem_socle_iff

/-- **`SUB_7` (right socle) for `RING_000040`**: `M₂((inr [1/2]))` again. -/
theorem R_40_mem_socle_op_iff (X : R_40ᵐᵒᵖ) :
    X ∈ Ring.socle R_40ᵐᵒᵖ ↔ ∀ i j, (X.unop : Matrix (Fin 2) (Fin 2) R_54) i j ∈
      (Ideal.span ({(inr R_54.half : TrivSqZeroExt R_69 Zpinf)} :
        Set (TrivSqZeroExt R_69 Zpinf)) : Ideal R_54) := by
  change X ∈ Ring.socle (Matrix (Fin 2) (Fin 2) R_54)ᵐᵒᵖ ↔ _
  rw [MatrixRows.op_mem_socle_iff]
  refine forall₂_congr fun i j => ?_
  rw [← SetLike.mem_coe, R_54_socle_op_eq]
  exact ⟨fun ⟨y, hy, hxy⟩ => MulOpposite.op_injective hxy ▸ hy, fun h => ⟨_, h, rfl⟩⟩

/-- `Ring.socle R_40ᵐᵒᵖ` as a set (`R_40_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_40_socle_op_eq :
    (Ring.socle R_40ᵐᵒᵖ : Set R_40ᵐᵒᵖ) = {X : R_40ᵐᵒᵖ | ∀ i j,
      (X.unop : Matrix (Fin 2) (Fin 2) R_54) i j ∈
        (Ideal.span ({(inr R_54.half : TrivSqZeroExt R_69 Zpinf)} :
          Set (TrivSqZeroExt R_69 Zpinf)) : Ideal R_54)} :=
  Set.ext R_40_mem_socle_op_iff

/-- **`SUB_9` (zero divisors) for `RING_000040`**: exactly the non-units.  If `X` is not a unit
then `2 ∣ (det X).fst`, so `det X · s = 0` for `s = inr [1/2]`.  If some entry of `X` is a unit,
the same entry (up to sign) of `adj X` is, and `X · (adj X · s) = det X · s = 0` with
`adj X · s ≠ 0`; otherwise every entry of `X` kills `s`, and `X · (s · 1) = 0`. -/
theorem R_40_mem_zeroDivisors_iff (X : R_40) : X ∈ zeroDivisors R_40 ↔ ¬ IsUnit X := by
  change (X : Matrix (Fin 2) (Fin 2) R_54) ∉ nonZeroDivisors _ ↔
    ¬ IsUnit (X : Matrix (Fin 2) (Fin 2) R_54)
  set Y : Matrix (Fin 2) (Fin 2) R_54 := X
  refine ⟨fun h hu => h hu.mem_nonZeroDivisors, fun hu hnzd => ?_⟩
  have hdet : (2 : R_69) ∣ TrivSqZeroExt.fst Y.det := by
    by_contra hc
    exact hu ((R_40_mem_units_iff Y).mpr hc)
  have hkill : ∀ Z : Matrix (Fin 2) (Fin 2) R_54, Y * Z = 0 → Z = 0 :=
    (mem_nonZeroDivisors_iff.mp hnzd).1
  set D : Matrix (Fin 2) (Fin 2) R_54 := Matrix.diagonal fun _ => R_40.s with hD
  by_cases hall : ∀ i j, (2 : R_69) ∣ TrivSqZeroExt.fst (Y i j)
  · have hD : Y * D = 0 := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.zero_apply, R_40.mul_s_eq_zero_iff]
      exact hall i j
    have := congrFun (congrFun (hkill D hD) 0) 0
    simp only [D, Matrix.diagonal_apply_eq, Matrix.zero_apply] at this
    exact R_40.s_ne_zero this
  · push Not at hall
    obtain ⟨i, j, hij⟩ := hall
    have hZ : Y * (Y.adjugate * D) = 0 := by
      rw [← mul_assoc, Matrix.mul_adjugate, smul_mul_assoc, one_mul, hD]
      ext a b
      rw [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.zero_apply]
      split_ifs
      · rw [smul_eq_mul, R_40.mul_s_eq_zero_iff]; exact hdet
      · rw [smul_zero]
    have h0 := hkill _ hZ
    have hne : ∀ m : R_54, ¬ (2 : R_69) ∣ TrivSqZeroExt.fst m → m * R_40.s ≠ 0 :=
      fun m hm h => hm ((R_40.mul_s_eq_zero_iff m).mp h)
    have hneg : ∀ m : R_54, ¬ (2 : R_69) ∣ TrivSqZeroExt.fst m →
        ¬ (2 : R_69) ∣ TrivSqZeroExt.fst (-m) := fun m hm h => by
      rw [TrivSqZeroExt.fst_neg, dvd_neg] at h
      exact hm h
    have hentry : ∀ a b, (Y.adjugate * D) a b =
        !![Y 1 1, -Y 0 1; -Y 1 0, Y 0 0] a b * R_40.s := fun a b => by
      rw [hD, Matrix.mul_diagonal, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact hne _ hij (by simpa using (hentry 1 1).symm.trans (congrFun (congrFun h0 1) 1))
    · exact hne _ (hneg _ hij) (by simpa using (hentry 0 1).symm.trans (congrFun (congrFun h0 0) 1))
    · exact hne _ (hneg _ hij) (by simpa using (hentry 1 0).symm.trans (congrFun (congrFun h0 1) 0))
    · exact hne _ hij (by simpa using (hentry 0 0).symm.trans (congrFun (congrFun h0 0) 0))

/-- `zeroDivisors R_40` as a set (`R_40_mem_zeroDivisors_iff`): the non-units. -/
@[dart_ring_fact]
theorem R_40_zeroDivisors_eq : zeroDivisors R_40 = (units R_40)ᶜ :=
  Set.ext R_40_mem_zeroDivisors_iff

end DartLean
