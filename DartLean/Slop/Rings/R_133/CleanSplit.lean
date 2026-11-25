module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import DartLean.Slop.Matrix.MatrixFinTwo
public import DartLean.RingProperties.P_52.Def
public import DartLean.Slop.Rings.R_133.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! # Shift coordinates for a split monomorphism -/

namespace DartLean.R_133

section Split

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The kernel of a retraction is complementary to the corresponding section. -/
def splitRetract (b : M →ₗ[R] N) (l : N →ₗ[R] M)
    (h : l.comp b = LinearMap.id) : N ≃ₗ[R] l.ker × M where
  toFun x := ⟨⟨x - b (l x), by
    change l (x - b (l x)) = 0
    have hh : l (b (l x)) = l x := congrArg (fun f : M →ₗ[R] M => f (l x)) h
    rw [map_sub, hh, sub_self]⟩, l x⟩
  invFun x := x.1 + b x.2
  left_inv x := sub_add_cancel x _
  right_inv x := by
    have hx : l x.1 = 0 := x.1.property
    have hh : l (b x.2) = x.2 := congrArg (fun f : M →ₗ[R] M => f x.2) h
    have hy : l ((x.1 : N) + b x.2) = x.2 := by rw [map_add, hx, hh, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change (x.1 : N) + b x.2 - b (l ((x.1 : N) + b x.2)) = x.1
      rw [hy, add_sub_cancel_right]
    · exact hy
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      change x + y - b (l (x + y)) = (x - b (l x)) + (y - b (l y))
      rw [map_add, map_add]
      abel
    · exact map_add l x y
  map_smul' c x := by
    apply Prod.ext
    · apply Subtype.ext
      change c • x - b (l (c • x)) = c • (x - b (l x))
      simp only [map_smul, smul_sub]
    · exact map_smul l c x

end Split

section Shift

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

abbrev Layers (l : Module.End R M) := l.ker × l.ker × l.ker × l.ker × M

/-- Four successive applications of the kernel decomposition. -/
def shiftCoordinates (b l : Module.End R M) (h : l.comp b = LinearMap.id) :
    M ≃ₗ[R] Layers l :=
  let s := splitRetract b l h
  s.trans ((LinearEquiv.refl R _).prodCongr
    (s.trans ((LinearEquiv.refl R _).prodCongr
      (s.trans ((LinearEquiv.refl R _).prodCongr s)))))

private theorem shiftCoordinates_apply (b l : Module.End R M) (h : l.comp b = LinearMap.id)
    (x : M) :
    let d := fun y => (splitRetract b l h y).1
    shiftCoordinates b l h x = (d x, d (l x), d (l (l x)), d (l (l (l x))), l (l (l (l x)))) :=
  rfl

private theorem shiftCoordinates_b (b l : Module.End R M) (h : l.comp b = LinearMap.id)
    (x : M) :
    shiftCoordinates b l h (b x) =
      (0, (shiftCoordinates b l h x).1, (shiftCoordinates b l h x).2.1,
        (shiftCoordinates b l h x).2.2.1,
        (shiftCoordinates b l h x).2.2.2.1 + b (shiftCoordinates b l h x).2.2.2.2) := by
  have hh : l (b x) = x := congrArg (fun f : Module.End R M => f x) h
  rw [shiftCoordinates_apply, shiftCoordinates_apply]
  simp [hh, splitRetract]

private theorem shiftCoordinates_l (b l : Module.End R M) (h : l.comp b = LinearMap.id)
    (x : M) :
    shiftCoordinates b l h (l x) =
      ((shiftCoordinates b l h x).2.1, (shiftCoordinates b l h x).2.2.1,
        (shiftCoordinates b l h x).2.2.2.1,
        (splitRetract b l h (shiftCoordinates b l h x).2.2.2.2).1,
        l (shiftCoordinates b l h x).2.2.2.2) :=
  rfl

/-- The shift defect absorbs a second copy of itself when the defect contains
a split copy of the whole module. -/
def defectDouble (b l : Module.End R M) (h : l.comp b = LinearMap.id)
    (j : M →ₗ[R] l.ker) (k : l.ker →ₗ[R] M) (hk : k.comp j = LinearMap.id) :
    (l.ker × l.ker) ≃ₗ[R] l.ker :=
  let s := splitRetract b l h
  let t := (splitRetract j k hk).trans (LinearEquiv.prodComm R _ _)
  ((LinearEquiv.refl R _).prodCongr t).trans
    ((LinearEquiv.prodAssoc R _ _ _).symm.trans
      ((s.symm.prodCongr (LinearEquiv.refl R _)).trans t.symm))


private def shiftProjection (l : Module.End R M) (J : (l.ker × l.ker) ≃ₗ[R] l.ker) :
    Module.End R (Layers l) where
  toFun x :=
    let a := J.symm (-x.2.2.1)
    let p := x.1 - a.1
    let q := x.2.2.2.1 - a.2 + x.2.2.1
    (p, p, 0, q, 0)
  map_add' x y := by simp; constructor <;> abel
  map_smul' c x := by simp [smul_add]

private def extensionCoordinates (l : Module.End R M) :
    Layers l ≃ₗ[R] Layers l where
  toFun x := (x.1, x.2.1 - x.1, x.2.2.2.1, x.2.2.1, x.2.2.2.2)
  invFun y := (y.1, y.2.1 + y.1, y.2.2.2.1, y.2.2.1, y.2.2.2.2)
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by simp [sub_add_sub_comm]
  map_smul' c x := by simp [smul_sub]

/-- A split shift has an idempotent correction whose image also allows
its retraction to be extended to a unit. -/
theorem exists_shift_correction (b l : Module.End R M) (h : l.comp b = LinearMap.id)
    (J : (l.ker × l.ker) ≃ₗ[R] l.ker) :
    ∃ E V : Module.End R M,
      IsIdempotentElem E ∧ IsUnit (b - E) ∧ IsUnit V ∧ l * E = V * E := by
  let C := shiftCoordinates b l h
  let B := C.conjRingEquiv b
  let L := C.conjRingEquiv l
  let E := shiftProjection l J
  let V := (extensionCoordinates l : Module.End R (Layers l))
  let D := fun z : M => (splitRetract b l h z).1
  have hB (x : Layers l) :
      B x = (0, x.1, x.2.1, x.2.2.1, (x.2.2.2.1 : M) + b x.2.2.2.2) := by
    change C (b (C.symm x)) = _
    have hh := shiftCoordinates_b b l h (C.symm x)
    change C (b (C.symm x)) =
      (0, (C (C.symm x)).1, (C (C.symm x)).2.1, (C (C.symm x)).2.2.1,
        ((C (C.symm x)).2.2.2.1 : M) + b (C (C.symm x)).2.2.2.2) at hh
    simpa only [LinearEquiv.apply_symm_apply] using hh
  have hL (x : Layers l) :
      L x = (x.2.1, x.2.2.1, x.2.2.2.1, D x.2.2.2.2, l x.2.2.2.2) := by
    change C (l (C.symm x)) = _
    have hh := shiftCoordinates_l b l h (C.symm x)
    change C (l (C.symm x)) =
      ((C (C.symm x)).2.1, (C (C.symm x)).2.2.1, (C (C.symm x)).2.2.2.1,
        D (C (C.symm x)).2.2.2.2, l (C (C.symm x)).2.2.2.2) at hh
    simpa only [LinearEquiv.apply_symm_apply] using hh
  have hD0 : D 0 = 0 := by
    exact congrArg Prod.fst (map_zero (splitRetract b l h))
  have hE (x : Layers l) :
      E x = (x.1 - (J.symm (-x.2.2.1)).1, x.1 - (J.symm (-x.2.2.1)).1, 0,
        x.2.2.2.1 - (J.symm (-x.2.2.1)).2 + x.2.2.1, 0) := rfl
  have he : IsIdempotentElem E := by
    change E * E = E
    apply LinearMap.ext
    intro x
    change E (E x) = E x
    rw [hE (E x), hE x]
    simp
  have hext : L * E = V * E := by
    apply LinearMap.ext
    intro x
    change L (E x) = V (E x)
    rw [hL, hE]
    simp [V, extensionCoordinates, hD0]
  let inv (y : Layers l) : Layers l :=
    let x3 := D y.2.2.2.2
    (y.2.1 - y.1, y.2.2.1, -J (y.2.1, x3 + y.2.2.2.1), x3, l y.2.2.2.2)
  have hsplit (x : l.ker) (y : M) : D (x + b y) = x ∧ l (x + b y) = y := by
    have hh := (splitRetract b l h).apply_symm_apply (x, y)
    exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
  have hsum (y : M) : (D y : M) + b (l y) = y :=
    (splitRetract b l h).symm_apply_apply y
  have hunit : IsUnit (B - E) := by
    apply (Module.End.isUnit_iff _).mpr
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨inv, ?_, ?_⟩
    · intro x
      change inv (B x - E x) = x
      rw [hB, hE]
      obtain ⟨x0, x1, x2, x3, x4⟩ := x
      have hh := hsplit x3 x4
      simp only [inv, Prod.fst_sub, Prod.snd_sub, zero_sub, sub_zero, hh.1, hh.2]
      have h0 : x0 - (x0 - (J.symm (-x2)).1) - -(x0 - (J.symm (-x2)).1) = x0 := by abel
      have h1 : x0 - (x0 - (J.symm (-x2)).1) = (J.symm (-x2)).1 := by abel
      have h2 : x3 + (x2 - (x3 - (J.symm (-x2)).2 + x2)) = (J.symm (-x2)).2 := by abel
      rw [h0, h1, h2, Prod.eta, LinearEquiv.apply_symm_apply, neg_neg]
    · intro y
      change B (inv y) - E (inv y) = y
      rw [hB, hE]
      obtain ⟨y0, y1, y2, y3, y4⟩ := y
      simp only [inv, neg_neg, LinearEquiv.symm_apply_apply, Prod.sub_def,
        zero_sub, sub_zero, hsum]
      have h0 : -((y1 - y0) - y1) = y0 := by abel
      have h1 : (y1 - y0) - ((y1 - y0) - y1) = y1 := by abel
      have h3 :
          -J (y1, D y4 + y3) - (D y4 - (D y4 + y3) + -J (y1, D y4 + y3)) = y3 := by
        abel
      rw [h0, h1, h3]
  have hv : IsUnit V := (Module.End.isUnit_iff _).mpr (extensionCoordinates l).bijective
  let φ := C.conjRingEquiv
  refine ⟨φ.symm E, φ.symm V, ?_, ?_, hv.map φ.symm.toMonoidHom, ?_⟩
  · change φ.symm E * φ.symm E = φ.symm E
    rw [← map_mul, he.eq]
  · have hu := hunit.map φ.symm.toMonoidHom
    change IsUnit (φ.symm (φ b - E)) at hu
    rwa [map_sub, RingEquiv.symm_apply_apply] at hu
  · apply φ.injective
    rw [map_mul, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    exact hext

end Shift

end DartLean.R_133

/-! # Clean decompositions with an invertible pair of off-diagonal remainders -/

namespace DartLean.R_133

private theorem isUnit_offDiagonal {R : Type*} [Ring R] (a b c : R)
    (hb : IsUnit b) (hc : IsUnit c) :
    IsUnit (!![a, b; c, 0] : Matrix (Fin 2) (Fin 2) R) := by
  obtain ⟨u, rfl⟩ := hb
  obtain ⟨v, rfl⟩ := hc
  refine ⟨⟨_, !![0, ↑v⁻¹; ↑u⁻¹, -(↑u⁻¹ * a * ↑v⁻¹)], ?_, ?_⟩, rfl⟩
  · rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp [← mul_assoc]
  · rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp [mul_assoc]

/-- Given an idempotent part for the upper-right block, extend the lower-left
block on its image to obtain an idempotent part for the matrix. -/
theorem clean_offDiagonal_of_extension {R : Type*} [Ring R] (a b c e v : R)
    (hb : IsUnit (b - e)) (hv : IsUnit v)
    (hce : c * e = v * e) :
    ∃ f u : Matrix (Fin 2) (Fin 2) R, IsIdempotentElem f ∧ IsUnit u ∧
      !![a, b; c, 0] = f + u := by
  let d := c - v
  have hde : d * e = 0 := by simp [d, sub_mul, hce]
  let f : Matrix (Fin 2) (Fin 2) R := !![1 - e * d, e; d, 0]
  let u : Matrix (Fin 2) (Fin 2) R := !![a - (1 - e * d), b - e; v, 0]
  refine ⟨f, u, ?_, isUnit_offDiagonal _ _ _ hb hv, ?_⟩
  · change f * f = f
    dsimp only [f]
    rw [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j
    · change (1 - e * d) * (1 - e * d) + e * d = 1 - e * d
      have h : (1 - e * d) * (1 - e * d) + e * d =
          1 - e * d + e * (d * e) * d := by noncomm_ring
      rw [h]
      simp [hde]
    · change (1 - e * d) * e + e * 0 = e
      have h : (1 - e * d) * e + e * 0 = e - e * (d * e) := by noncomm_ring
      rw [h]
      simp [hde]
    · change d * (1 - e * d) + 0 * d = d
      have h : d * (1 - e * d) + 0 * d = d - (d * e) * d := by noncomm_ring
      rw [h]
      simp [hde]
    · change d * e + 0 * 0 = 0
      simp [hde]
  · ext i j
    fin_cases i <;> fin_cases j
    · change a = (1 - e * d) + (a - (1 - e * d))
      abel
    · change b = e + (b - e)
      abel
    · change c = (c - v) + v
      abel
    · change (0 : R) = 0 + 0
      simp


end DartLean.R_133

/-! # The off-diagonal block lemma for the infinite rose -/

namespace DartLean.R_133

variable (prm : R_133.Param)

/-- A left-invertible element has a clean correction on whose image its
left inverse agrees with a unit. -/
theorem exists_split_correction (b l : R_133 prm) (hl : l * b = 1) :
    ∃ e v : R_133 prm,
      IsIdempotentElem e ∧ IsUnit (b - e) ∧ IsUnit v ∧ l * e = v * e := by
  by_cases hr : 1 - b * l = 0
  · have hb : IsUnit b := ⟨⟨b, l, (sub_eq_zero.mp hr).symm, hl⟩, rfl⟩
    exact ⟨0, 1, by simp [IsIdempotentElem], by simpa using hb, isUnit_one, by simp⟩
  let r := 1 - b * l
  obtain ⟨c, hc, x, y, hxy⟩ := exists_mul_mul_eq_algebraMap prm hr
  let x' := algebraMap prm.K (R_133 prm) c⁻¹ * x
  have hs : x' * r * y = 1 := by
    simp only [x', mul_assoc]
    rw [← mul_assoc x, hxy, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have hlr : l * r = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hl, one_mul, sub_self]
  let φ := RingEquiv.moduleEndSelfOp (R_133 prm)
  have hφ : (φ l).comp (φ b) = LinearMap.id := by
    change φ l * φ b = 1
    rw [← map_mul, hl, map_one]
  let j : R_133 prm →ₗ[(R_133 prm)ᵐᵒᵖ] (φ l).ker :=
    (φ (r * y)).codRestrict (φ l).ker fun u => by
      change l * (r * y * u) = 0
      rw [← mul_assoc l, ← mul_assoc l, hlr, zero_mul, zero_mul]
  let k := (φ x').comp (φ l).ker.subtype
  have hkj : k.comp j = LinearMap.id := by
    apply LinearMap.ext
    intro u
    change x' * (r * y * u) = u
    rw [← mul_assoc, ← mul_assoc, hs, one_mul]
  obtain ⟨E, V, hE, hBE, hV, hLV⟩ :=
    exists_shift_correction (φ b) (φ l) hφ (defectDouble (φ b) (φ l) hφ j k hkj)
  refine ⟨φ.symm E, φ.symm V, ?_, ?_, hV.map φ.symm.toMonoidHom, ?_⟩
  · change φ.symm E * φ.symm E = φ.symm E
    rw [← map_mul, hE.eq]
  · have hu := hBE.map φ.symm.toMonoidHom
    change IsUnit (φ.symm (φ b - E)) at hu
    rwa [map_sub, RingEquiv.symm_apply_apply] at hu
  · apply φ.injective
    rw [map_mul, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hLV]

/-- A matrix with zero lower-right entry and a unit off-diagonal composite is clean. -/
theorem clean_split_matrix (a b c : R_133 prm) (hcb : IsUnit (c * b)) :
    ∃ f u : Matrix (Fin 2) (Fin 2) (R_133 prm), IsIdempotentElem f ∧ IsUnit u ∧
      !![a, b; c, 0] = f + u := by
  obtain ⟨s, hs⟩ := hcb
  let l := (↑s⁻¹ : R_133 prm) * c
  have hl : l * b = 1 := by
    dsimp only [l]
    rw [mul_assoc, ← hs, Units.inv_mul]
  obtain ⟨e, v, _, he, hv, hle⟩ := exists_split_correction prm b l hl
  have hcl : c = (s : R_133 prm) * l := by
    dsimp only [l]
    rw [← mul_assoc, Units.mul_inv, one_mul]
  apply clean_offDiagonal_of_extension a b c e ((s : R_133 prm) * v) he
    (s.isUnit.mul hv)
  conv_lhs => rw [hcl, mul_assoc, hle, ← mul_assoc]

end DartLean.R_133
