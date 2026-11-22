module

public import DartLean.Slop.QuasiFrobenius.FrobeniusAlgebra
public import DartLean.Slop.RingTheorems.T_138
public import DartLean.Slop.RingTheorems.T_159
public import DartLean.Slop.RingTheorems.T_160
public import DartLean.Slop.RingTheorems.T_201
public import DartLean.Slop.RingTheorems.T_81
public import DartLean.Slop.RingTheorems.T_82
public import DartLean.Slop.RingTheorems.T_84
public import DartLean.Slop.RingTheorems.T_85
public import DartLean.Slop.RingTheorems.T_87
public import DartLean.Slop.RingTheorems.T_89
public import DartLean.Slop.RingTheorems.T_91
public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_217.Def
public import Mathlib.Algebra.Algebra.ZMod

@[expose] public section

namespace DartLean

/-! # The self-injective Nakayama algebra `𝔽₂Q/rad²`, `Q` the cyclic quiver on three vertices

`A := 𝔽₂Q/rad²` for the cyclic quiver `1 → 2 → 3 → 1` is the `6`-dimensional `𝔽₂`-algebra with
basis the three vertex idempotents `e₁, e₂, e₃` and the three arrows `α : 1 → 2`, `β : 2 → 3`,
`γ : 3 → 1`, all products of two arrows being `0`.  It is realised here as the subring of
`M₆(𝔽₂)` of block matrices `[[D, N], [0, D]]` with `D = diag(d₁, d₂, d₃)` and `N` supported on
the positions `(1,2), (2,3), (3,1)` of the `3 × 3` block (`mat d₁ d₂ d₃ a b c`):
`[[D, N], [0, D]] · [[D', N'], [0, D']] = [[DD', DN' + ND'], [0, DD']]` (`mat_mul`).

* **`A` is quasi-Frobenius** (`P_19_nakA`): `λ = a + b + c` (sum of the arrow coefficients) is
  a Frobenius form — pairing against `e₁, e₂, e₃` reads off `a, b, c`, and against `α, β, γ`
  reads off `d₂, d₃, d₁` (`nakFrob_nondegenerate`), so `FrobeniusAlgebra.P_19_of_form` applies.
* **The corner at the non-full idempotent `e = e₁ + e₂` is `T₂(𝔽₂) = R_217`**
  (`R_217_cornerOf_nakA`): `e · mat d₁ d₂ d₃ a b c · e = mat d₁ d₂ 0 a 0 0`, and those multiply
  as the `2 × 2` upper triangular matrices `[[d₁, a], [0, d₂]]`.

This is a witness refuting `MP_7` (corner rings, no
fullness) for the whole QF/injectivity/cogenerator family: `A` is QF, `T₂(𝔽₂)` is hereditary but
not self-injective. -/

namespace NakayamaCycle

/-- The block matrix `[[D, N], [0, D]]`, `D = diag(d₁, d₂, d₃)`, arrows `a : (1,2)`,
`b : (2,3)`, `c : (3,1)`. -/
def mat (d₁ d₂ d₃ a b c : ZMod 2) : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  !![d₁, 0, 0, 0, a, 0;
     0, d₂, 0, 0, 0, b;
     0, 0, d₃, c, 0, 0;
     0, 0, 0, d₁, 0, 0;
     0, 0, 0, 0, d₂, 0;
     0, 0, 0, 0, 0, d₃]

theorem mat_zero : mat 0 0 0 0 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat]

theorem mat_one : mat 1 1 1 0 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat]

theorem mat_add (d₁ d₂ d₃ a b c d₁' d₂' d₃' a' b' c' : ZMod 2) :
    mat d₁ d₂ d₃ a b c + mat d₁' d₂' d₃' a' b' c' =
      mat (d₁ + d₁') (d₂ + d₂') (d₃ + d₃') (a + a') (b + b') (c + c') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat]

theorem mat_neg (d₁ d₂ d₃ a b c : ZMod 2) :
    -mat d₁ d₂ d₃ a b c = mat (-d₁) (-d₂) (-d₃) (-a) (-b) (-c) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat]

/-- The multiplication of `𝔽₂Q/rad²`: vertices multiply coordinatewise, and an arrow `i → j`
is scaled by `dᵢ` on the left and `dⱼ'` on the right. -/
theorem mat_mul (d₁ d₂ d₃ a b c d₁' d₂' d₃' a' b' c' : ZMod 2) :
    mat d₁ d₂ d₃ a b c * mat d₁' d₂' d₃' a' b' c' =
      mat (d₁ * d₁') (d₂ * d₂') (d₃ * d₃') (d₁ * a' + a * d₂') (d₂ * b' + b * d₃')
        (d₃ * c' + c * d₁') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat, Matrix.mul_apply, Fin.sum_univ_six]

/-- `𝔽₂Q/rad²` as a subring of `M₆(𝔽₂)`. -/
def S : Subring (Matrix (Fin 6) (Fin 6) (ZMod 2)) where
  carrier := {M | ∃ d₁ d₂ d₃ a b c, M = mat d₁ d₂ d₃ a b c}
  one_mem' := ⟨1, 1, 1, 0, 0, 0, mat_one.symm⟩
  zero_mem' := ⟨0, 0, 0, 0, 0, 0, mat_zero.symm⟩
  add_mem' := by
    rintro _ _ ⟨d₁, d₂, d₃, a, b, c, rfl⟩ ⟨d₁', d₂', d₃', a', b', c', rfl⟩
    exact ⟨_, _, _, _, _, _, mat_add ..⟩
  mul_mem' := by
    rintro _ _ ⟨d₁, d₂, d₃, a, b, c, rfl⟩ ⟨d₁', d₂', d₃', a', b', c', rfl⟩
    exact ⟨_, _, _, _, _, _, mat_mul ..⟩
  neg_mem' := by
    rintro _ ⟨d₁, d₂, d₃, a, b, c, rfl⟩
    exact ⟨_, _, _, _, _, _, mat_neg ..⟩

end NakayamaCycle

/-- **`𝔽₂Q/rad²` for the cyclic quiver `1 → 2 → 3 → 1`**: the self-injective Nakayama algebra
with three simples and Loewy length `2`. -/
@[implicit_reducible]
def NakA := ↥NakayamaCycle.S

instance : Ring NakA := inferInstanceAs (Ring ↥NakayamaCycle.S)
instance : Finite NakA := inferInstanceAs (Finite ↥NakayamaCycle.S)
instance : Nontrivial NakA := inferInstanceAs (Nontrivial ↥NakayamaCycle.S)

namespace NakayamaCycle

/-- An element of `NakA` from its six coordinates. -/
def el (d₁ d₂ d₃ a b c : ZMod 2) : NakA := ⟨mat d₁ d₂ d₃ a b c, ⟨_, _, _, _, _, _, rfl⟩⟩

theorem el_surjective (x : NakA) : ∃ d₁ d₂ d₃ a b c, x = el d₁ d₂ d₃ a b c := by
  obtain ⟨_, d₁, d₂, d₃, a, b, c, rfl⟩ := x
  exact ⟨d₁, d₂, d₃, a, b, c, rfl⟩

theorem el_eq_iff {d₁ d₂ d₃ a b c d₁' d₂' d₃' a' b' c' : ZMod 2} :
    el d₁ d₂ d₃ a b c = el d₁' d₂' d₃' a' b' c' ↔
      d₁ = d₁' ∧ d₂ = d₂' ∧ d₃ = d₃' ∧ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    have h' : mat d₁ d₂ d₃ a b c = mat d₁' d₂' d₃' a' b' c' := congrArg Subtype.val h
    have h00 := congrFun (congrFun h' 0) 0
    have h11 := congrFun (congrFun h' 1) 1
    have h22 := congrFun (congrFun h' 2) 2
    have h04 := congrFun (congrFun h' 0) 4
    have h15 := congrFun (congrFun h' 1) 5
    have h23 := congrFun (congrFun h' 2) 3
    exact ⟨by simpa [mat] using h00, by simpa [mat] using h11, by simpa [mat] using h22,
      by simpa [mat] using h04, by simpa [mat] using h15, by simpa [mat] using h23⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

theorem el_zero : (0 : NakA) = el 0 0 0 0 0 0 := Subtype.ext mat_zero.symm

theorem el_one : (1 : NakA) = el 1 1 1 0 0 0 := Subtype.ext mat_one.symm

theorem el_add (d₁ d₂ d₃ a b c d₁' d₂' d₃' a' b' c' : ZMod 2) :
    el d₁ d₂ d₃ a b c + el d₁' d₂' d₃' a' b' c' =
      el (d₁ + d₁') (d₂ + d₂') (d₃ + d₃') (a + a') (b + b') (c + c') :=
  Subtype.ext (mat_add ..)

theorem el_mul (d₁ d₂ d₃ a b c d₁' d₂' d₃' a' b' c' : ZMod 2) :
    el d₁ d₂ d₃ a b c * el d₁' d₂' d₃' a' b' c' =
      el (d₁ * d₁') (d₂ * d₂') (d₃ * d₃') (d₁ * a' + a * d₂') (d₂ * b' + b * d₃')
        (d₃ * c' + c * d₁') :=
  Subtype.ext (mat_mul ..)

/-! ### `NakA` is a Frobenius `𝔽₂`-algebra -/

theorem two_eq_zero : (2 : NakA) = 0 := by
  have h : (2 : NakA) = 1 + 1 := one_add_one_eq_two.symm
  rw [h, el_one, el_add, el_zero, el_eq_iff]
  decide

instance : CharP NakA 2 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by exact_mod_cast two_eq_zero)

noncomputable instance : Algebra (ZMod 2) NakA := ZMod.algebra NakA 2

/-- The Frobenius form: the sum of the three arrow coefficients. -/
noncomputable def nakFrob : NakA →ₗ[ZMod 2] ZMod 2 where
  toFun x := x.val 0 4 + x.val 1 5 + x.val 2 3
  map_add' x y := by
    obtain ⟨d₁, d₂, d₃, a, b, c, rfl⟩ := el_surjective x
    obtain ⟨d₁', d₂', d₃', a', b', c', rfl⟩ := el_surjective y
    rw [el_add]; simp [el, mat]; ring
  map_smul' r x := by
    have hr : r = 0 ∨ r = 1 := by revert r; decide
    rcases hr with rfl | rfl
    · rw [zero_smul]; obtain ⟨d₁, d₂, d₃, a, b, c, rfl⟩ := el_surjective x
      rw [el_zero]; simp [el, mat]
    · simp

@[simp] theorem nakFrob_el (d₁ d₂ d₃ a b c : ZMod 2) :
    nakFrob (el d₁ d₂ d₃ a b c) = a + b + c := by
  simp [nakFrob, el, mat]

/-- `λ` is nondegenerate: pairing against `e₁, e₂, e₃` reads off `a, b, c`, and against the
arrows `α, β, γ` reads off `d₂, d₃, d₁`. -/
theorem nakFrob_nondegenerate (x : NakA) (h : ∀ y : NakA, nakFrob (y * x) = 0) : x = 0 := by
  obtain ⟨d₁, d₂, d₃, a, b, c, rfl⟩ := el_surjective x
  have h1 := h (el 1 0 0 0 0 0)
  have h2 := h (el 0 1 0 0 0 0)
  have h3 := h (el 0 0 1 0 0 0)
  have h4 := h (el 0 0 0 1 0 0)
  have h5 := h (el 0 0 0 0 1 0)
  have h6 := h (el 0 0 0 0 0 1)
  simp only [el_mul, nakFrob_el] at h1 h2 h3 h4 h5 h6
  rw [el_zero, el_eq_iff]
  exact ⟨by simpa using h6, by simpa using h4, by simpa using h5, by simpa using h1,
    by simpa using h2, by simpa using h3⟩

/-- **`𝔽₂Q/rad²` (cyclic quiver on three vertices) is quasi-Frobenius.** -/
theorem P_19_nakA : P_19 NakA :=
  FrobeniusAlgebra.P_19_of_form (k := ZMod 2) nakFrob nakFrob_nondegenerate

/-! ### The corner at `e = e₁ + e₂` is `T₂(𝔽₂)` -/

/-- The non-full idempotent `e = e₁ + e₂`. -/
def e : NakA := el 1 1 0 0 0 0

theorem e_isIdempotentElem : IsIdempotentElem e := by
  change el _ _ _ _ _ _ * el _ _ _ _ _ _ = _
  rw [el_mul]; norm_num [e]

theorem e_mul_el_mul_e (d₁ d₂ d₃ a b c : ZMod 2) :
    e * el d₁ d₂ d₃ a b c * e = el d₁ d₂ 0 a 0 0 := by
  rw [e, el_mul, el_mul]; norm_num

/-- `[[p, n], [0, q]] ↦ e₁·p + e₂·q + α·n`, into the corner. -/
def toCorner (x : R_217) : e_isIdempotentElem.Corner :=
  ⟨el x.fst.1 x.fst.2 0 x.entry 0 0, el x.fst.1 x.fst.2 0 x.entry 0 0, e_mul_el_mul_e ..⟩

theorem toCorner_mk (p q n : ZMod 2) :
    toCorner (R_217.mk p q n) = ⟨el p q 0 n 0 0, el p q 0 n 0 0, e_mul_el_mul_e ..⟩ := by
  apply Subtype.ext
  simp only [toCorner, R_217.fst_mk, R_217.entry_mk]

/-- `toCorner` as a ring hom. -/
def toCornerHom : R_217 →+* e_isIdempotentElem.Corner where
  toFun := toCorner
  map_one' := by
    rw [← R_217.mk_one, toCorner_mk]; rfl
  map_mul' x y := by
    obtain ⟨p, q, n, rfl⟩ := R_217.exists_mk x
    obtain ⟨p', q', n', rfl⟩ := R_217.exists_mk y
    rw [R_217.mk_mul_mk, toCorner_mk, toCorner_mk, toCorner_mk]
    refine Subtype.ext ?_
    change _ = el _ _ _ _ _ _ * el _ _ _ _ _ _
    rw [el_mul]
    simp
  map_zero' := by
    rw [← R_217.mk_zero, toCorner_mk]
    exact Subtype.ext el_zero.symm
  map_add' x y := by
    obtain ⟨p, q, n, rfl⟩ := R_217.exists_mk x
    obtain ⟨p', q', n', rfl⟩ := R_217.exists_mk y
    rw [R_217.mk_add_mk, toCorner_mk, toCorner_mk, toCorner_mk]
    refine Subtype.ext ?_
    change _ = el _ _ _ _ _ _ + el _ _ _ _ _ _
    rw [el_add]
    simp

theorem toCornerHom_bijective : Function.Bijective toCornerHom := by
  refine ⟨fun x y h => ?_, fun x => ?_⟩
  · obtain ⟨p, q, n, rfl⟩ := R_217.exists_mk x
    obtain ⟨p', q', n', rfl⟩ := R_217.exists_mk y
    have h' := congrArg Subtype.val h
    change (toCorner _).val = (toCorner _).val at h'
    rw [toCorner_mk, toCorner_mk] at h'
    obtain ⟨h1, h2, -, h3, -⟩ := el_eq_iff.mp h'
    rw [h1, h2, h3]
  · obtain ⟨_, y, hy⟩ := x
    obtain ⟨d₁, d₂, d₃, a, b, c, rfl⟩ := el_surjective y
    refine ⟨R_217.mk d₁ d₂ a, Subtype.ext ?_⟩
    change (toCorner _).val = _
    rw [toCorner_mk]
    exact (e_mul_el_mul_e ..).symm.trans hy

/-- **`e(𝔽₂Q/rad²)e ≅ T₂(𝔽₂)`.** -/
noncomputable def cornerEquiv : R_217 ≃+* e_isIdempotentElem.Corner :=
  RingEquiv.ofBijective toCornerHom toCornerHom_bijective

end NakayamaCycle

/-- **`T₂(𝔽₂)` is a (non-full) corner of `𝔽₂Q/rad²`**, `Q` the cyclic quiver on three
vertices. -/
theorem R_217_cornerOf_nakA : CornerOf R_217 NakA :=
  ⟨_, NakayamaCycle.e_isIdempotentElem, ⟨NakayamaCycle.cornerEquiv⟩⟩

/-! ### The QF family on `NakA`, from `P_19_nakA` by existing rules -/

namespace NakayamaCycle

/-- QF ⟹ PF on both sides (`T_81`). -/
theorem P_78_left_nakA : P_78.left NakA := (T_81 P_19_nakA).1
theorem P_78_right_nakA : P_78.right NakA := (T_81 P_19_nakA).2

theorem P_79_left_nakA : P_79.left NakA := T_82 P_78_left_nakA
theorem P_80_left_nakA : P_80.left NakA := (T_84.mp P_78_left_nakA).2
theorem P_81_left_nakA : P_81.left NakA := (T_84.mp P_78_left_nakA).1
theorem P_91_left_nakA : P_91.left NakA := (T_85.mp P_78_left_nakA).1
theorem P_91_right_nakA : P_91.right NakA := (T_85 (R := NakAᵐᵒᵖ)).mp P_78_right_nakA |>.1
theorem P_102_left_nakA : P_102.{0}.left NakA := (T_87.mp P_78_left_nakA).2
theorem P_106_left_nakA : P_106.left NakA := (T_201 ⟨P_91_left_nakA, P_91_right_nakA⟩).1
theorem P_108_left_nakA : P_108.left NakA := T_91 P_80_left_nakA
theorem P_107_left_nakA : P_107.left NakA := T_159 P_108_left_nakA
theorem P_95_left_nakA : P_95.left NakA := T_160 P_108_left_nakA
theorem P_92_left_nakA : P_92.left NakA := T_89 P_80_left_nakA
theorem P_109_left_nakA : P_109.left NakA := T_138 P_92_left_nakA

end NakayamaCycle

end DartLean
