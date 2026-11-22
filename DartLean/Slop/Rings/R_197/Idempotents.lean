module

public import DartLean.Slop.Rings.R_197.Def
public import DartLean.Slop.Rings.R_196.Socle
public import DartLean.Slop.Rings.R_197.SemifirMatrixIdempotents
public import DartLean.Ring

@[expose] public section

/-! # Idempotents of `RING_000197 = M₂(A8 ⋉ D/W)` (`SUB_4`)

The idempotents are `0`, `1` and the conjugates `u E₁₁ u⁻¹` of the matrix unit `E₁₁`.

* Over the free algebra `A8` (a semifir with IBN, `P_15_A8`), an idempotent of `M₂(A8)` is `0`,
  `1` or a conjugate of `E₁₁` (`R_197.isIdempotentElem_iff`: the row spaces of `e` and
  `1 − e` are free of ranks adding to `2`).
* `M₂(A8 ⋉ M) → M₂(A8)` has kernel `M₂(0 ⋉ M)`, in which all products of two elements vanish, so
  an idempotent is conjugate to any idempotent with the same image
  (`R_197.exists_conj_of_sqZero`); the image is lifted back along `inl`. -/

namespace DartLean

universe u

open FreeField R196 _root_.TrivSqZeroExt _root_.Matrix

namespace R_196

variable (prm : R_196.Param.{u})

/-- `inl : A8 → A8 ⋉ M` as a ring hom. -/
def inlRingHom : A8 →+* T prm where
  toFun := inl
  map_one' := inl_one _
  map_mul' := inl_mul _
  map_zero' := inl_zero _
  map_add' := inl_add _

theorem fst_mapMatrix_inl (X : Matrix (Fin 2) (Fin 2) A8) :
    (fstRingHom prm).mapMatrix ((inlRingHom prm).mapMatrix X) = X := by
  ext i j
  rfl

theorem mul_eq_zero_of_mapMatrix {X Y : Matrix (Fin 2) (Fin 2) (T prm)}
    (hX : (fstRingHom prm).mapMatrix X = 0) (hY : (fstRingHom prm).mapMatrix Y = 0) :
    X * Y = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_fst ?_ ?_
  · exact congrFun (congrFun hX i) k
  · exact congrFun (congrFun hY k) j

/-- `M₂(A8 ⋉ M)`. -/
abbrev M2T : Type u := Matrix (Fin 2) (Fin 2) (T prm)

theorem isIdempotentElem_matrix_iff (Y : M2T prm) :
    IsIdempotentElem Y ↔ Y = 0 ∨ Y = 1 ∨
      ∃ v : (M2T prm)ˣ, Y = (v : M2T prm) * single 0 0 1 * ((v⁻¹ : (M2T prm)ˣ) : M2T prm) := by
  have hE : IsIdempotentElem (single 0 0 1 : M2T prm) := by
    change single 0 0 1 * single 0 0 1 = (single 0 0 1 : M2T prm)
    rw [single_mul_single_same, mul_one]
  constructor
  · intro hX
    let g : M2T prm →+* Matrix (Fin 2) (Fin 2) A8 := (fstRingHom prm).mapMatrix
    have hsq : ∀ x y, g x = 0 → g y = 0 → x * y = 0 := fun x y hx hy =>
      mul_eq_zero_of_mapMatrix prm hx hy
    have hA := Partition.P_15_A8
    have : InvariantBasisNumber A8 := hA.2
    rcases (R_197.isIdempotentElem_iff hA.1 (g Y)).mp (hX.map g) with h0 | h1 | ⟨w, hw⟩
    · left
      rw [← hX.eq]
      exact hsq Y Y h0 h0
    · right; left
      have h1' : g (1 - Y) = 0 := by rw [map_sub, map_one, h1, sub_self]
      have := hsq _ _ h1' h1'
      rw [hX.one_sub.eq] at this
      exact (sub_eq_zero.mp this).symm
    · right; right
      let s : Matrix (Fin 2) (Fin 2) A8 →+* M2T prm := (inlRingHom prm).mapMatrix
      let U : (M2T prm)ˣ := Units.map s.toMonoidHom w
      let e₀ : M2T prm := (U : M2T prm) * single 0 0 1 * ((U⁻¹ : (M2T prm)ˣ) : M2T prm)
      have he₀ : IsIdempotentElem e₀ := R_197.isIdempotentElem_conj U hE
      have hgs : ∀ Z, g (s Z) = Z := fst_mapMatrix_inl prm
      have hgE : g (single 0 0 1) = single 0 0 1 := by
        refine Matrix.ext fun i j => ?_
        simp only [g, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.single_apply]
        split_ifs <;> rfl
      have hge : g Y = g e₀ := by
        rw [hw]
        simp only [e₀, U, map_mul, Units.coe_map, Units.coe_map_inv, RingHom.toMonoidHom_eq_coe,
          MonoidHom.coe_ofClass, hgs, hgE]
      obtain ⟨v, hv⟩ := R_197.exists_conj_of_sqZero g hsq hX he₀ hge
      refine ⟨v * U, ?_⟩
      rw [hv]
      simp only [e₀, Units.val_mul, _root_.mul_inv_rev, mul_assoc]
  · rintro (rfl | rfl | ⟨v, rfl⟩)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one
    · exact R_197.isIdempotentElem_conj v hE

end R_196

/-- **`SUB_4` (idempotents) for `RING_000197`**: `0`, `1`, and the conjugates `v E₁₁ v⁻¹` of the
matrix unit `E₁₁`. -/
theorem R_197_mem_idempotents_iff (prm : R_196.Param.{u}) (X : R_197 prm) :
    X ∈ idempotents (R_197 prm) ↔ X = 0 ∨ X = 1 ∨
      ∃ v : (R_196.M2T prm)ˣ,
        (X : R_196.M2T prm) =
          (v : R_196.M2T prm) * Matrix.single 0 0 1 * ((v⁻¹ : (R_196.M2T prm)ˣ) : R_196.M2T prm) :=
  R_196.isIdempotentElem_matrix_iff prm X


end DartLean
