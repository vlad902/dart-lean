module

public import Mathlib.Basic.Complex.Basic
public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_76.Def
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # A uniserial ring whose centre is not uniserial: `ℂ[π; σ]/(π³)`

`W := ℂ[π; σ] / (π³)` with `σ` complex conjugation, i.e. `π λ = conj(λ) π`.  An element is
`a + b π + c π²` (`a b c : ℂ`), and

`(a + bπ + cπ²)(a' + b'π + c'π²) = aa' + (ab' + b·conj a')π + (ac' + b·conj b' + c a')π²`

(using `σ² = 1`).  Equivalently, `W` is the ring of complex `3 × 3` matrices
`[[a, b, c], [0, conj a, conj b], [0, 0, a]]`.

* `W` is **left uniserial** (`P_76_W`): the principal left ideals are totally ordered by
  divisibility (`total_dvd`), so the left ideals form a chain `0 ⊊ Wπ² ⊊ Wπ ⊊ W`.
* The **centre is not uniserial** (`not_P_76_left_R_100154`): `π²` and `iπ²` are central, and since every
  central element has a *real* constant term (commute with `π`), neither of `Z π²`, `Z iπ²` contains
  the other.  (In fact `Z(W) = ℝ ⊕ ℂπ²`; only the two incomparable lines are needed here.)

This refutes `MP_10` for `P_76` (uniserial) and, via `T_71` and `MP_10_P_23`, for `P_77`
(serial).  See `not_MP_10_P_76`
(`DartLean/Slop/RingProperties/P_76/MetaRefutations.lean`). -/

universe u

namespace DartLean

namespace R_100153

open ComplexConjugate

/-- `a + b π + c π²` in `ℂ[π; conj]/(π³)`. -/
@[ext]
structure W where
  a : ℂ
  b : ℂ
  c : ℂ

namespace W

instance : Zero W := ⟨⟨0, 0, 0⟩⟩
instance : One W := ⟨⟨1, 0, 0⟩⟩
instance : Add W := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Neg W := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance : Sub W := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩⟩
instance : Mul W :=
  ⟨fun x y => ⟨x.a * y.a, x.a * y.b + x.b * conj y.a, x.a * y.c + x.b * conj y.b + x.c * y.a⟩⟩

@[simp] theorem zero_a : (0 : W).a = 0 := rfl
@[simp] theorem zero_b : (0 : W).b = 0 := rfl
@[simp] theorem zero_c : (0 : W).c = 0 := rfl
@[simp] theorem one_a : (1 : W).a = 1 := rfl
@[simp] theorem one_b : (1 : W).b = 0 := rfl
@[simp] theorem one_c : (1 : W).c = 0 := rfl
@[simp] theorem add_a (x y : W) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : W) : (x + y).b = x.b + y.b := rfl
@[simp] theorem add_c (x y : W) : (x + y).c = x.c + y.c := rfl
@[simp] theorem neg_a (x : W) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : W) : (-x).b = -x.b := rfl
@[simp] theorem neg_c (x : W) : (-x).c = -x.c := rfl
@[simp] theorem sub_a (x y : W) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : W) : (x - y).b = x.b - y.b := rfl
@[simp] theorem sub_c (x y : W) : (x - y).c = x.c - y.c := rfl
@[simp] theorem mul_a (x y : W) : (x * y).a = x.a * y.a := rfl
@[simp] theorem mul_b (x y : W) : (x * y).b = x.a * y.b + x.b * conj y.a := rfl
@[simp] theorem mul_c (x y : W) :
    (x * y).c = x.a * y.c + x.b * conj y.b + x.c * y.a := rfl

instance : Ring W where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Nontrivial W := ⟨⟨0, 1, fun h => zero_ne_one (congrArg W.a h)⟩⟩

end W

end R_100153

/-- **R_100154**: the centre `ℝ ⊕ ℂπ²` of `ℂ[π; conj]/(π³)`. -/
abbrev R_100154 : Type := Subring.center R_100153.W

namespace R_100153

open ComplexConjugate W

/-! ### `W` is left uniserial -/

theorem dvd_of_a_ne_zero (x y : W) (hx : x.a ≠ 0) : ∃ r : W, y = r * x := by
  have hx' : conj x.a ≠ 0 := (map_ne_zero _).mpr hx
  refine ⟨⟨y.a / x.a, (y.b - y.a / x.a * x.b) / conj x.a,
    (y.c - y.a / x.a * x.c - (y.b - y.a / x.a * x.b) / conj x.a * conj x.b) / x.a⟩, ?_⟩
  ext <;> simp <;> field_simp <;> ring

theorem dvd_of_b_ne_zero (x y : W) (hx0 : x.a = 0) (hy0 : y.a = 0) (hx : x.b ≠ 0) :
    ∃ r : W, y = r * x := by
  have hx' : conj x.b ≠ 0 := (map_ne_zero _).mpr hx
  refine ⟨⟨y.b / x.b, (y.c - y.b / x.b * x.c) / conj x.b, 0⟩, ?_⟩
  ext <;> simp [hx0, hy0, div_mul_cancel₀ _ hx', div_mul_cancel₀ _ hx]

theorem dvd_of_c_ne_zero (x y : W) (hx0 : x.a = 0) (hx1 : x.b = 0) (hy0 : y.a = 0)
    (hy1 : y.b = 0) (hx : x.c ≠ 0) : ∃ r : W, y = r * x := by
  refine ⟨⟨y.c / x.c, 0, 0⟩, ?_⟩
  ext <;> simp [hx0, hx1, hy0, hy1]
  field_simp

/-- Principal left ideals of `W` are totally ordered by left divisibility. -/
theorem total_dvd (x y : W) : (∃ r : W, y = r * x) ∨ (∃ r : W, x = r * y) := by
  by_cases hx0 : x.a = 0
  swap; · exact .inl (dvd_of_a_ne_zero x y hx0)
  by_cases hy0 : y.a = 0
  swap; · exact .inr (dvd_of_a_ne_zero y x hy0)
  by_cases hx1 : x.b = 0
  swap; · exact .inl (dvd_of_b_ne_zero x y hx0 hy0 hx1)
  by_cases hy1 : y.b = 0
  swap; · exact .inr (dvd_of_b_ne_zero y x hy0 hx0 hy1)
  by_cases hx2 : x.c = 0
  swap; · exact .inl (dvd_of_c_ne_zero x y hx0 hx1 hy0 hy1 hx2)
  exact .inr ⟨0, by ext <;> simp [hx0, hx1, hx2]⟩

/-- **`W` is (left) uniserial.** -/
theorem P_76_W : P_76.left W := by
  intro I J
  by_contra h
  simp only [not_or, not_le_iff_exists_mem_notMem] at h
  obtain ⟨⟨x, hxI, hxJ⟩, ⟨y, hyJ, hyI⟩⟩ := h
  rcases total_dvd x y with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact hyI (I.mul_mem_left r hxI)
  · exact hxJ (J.mul_mem_left r hyJ)

/-! ### The centre of `W` is not uniserial -/

theorem conj_a_of_mem_center {z : W} (hz : z ∈ Subring.center W) : conj z.a = z.a := by
  have h := congrArg W.b ((Subring.mem_center_iff.mp hz) ⟨0, 1, 0⟩)
  simpa using h

theorem mem_center_top (c : ℂ) : (⟨0, 0, c⟩ : W) ∈ Subring.center W :=
  Subring.mem_center_iff.mpr fun g => by ext <;> simp [mul_comm]

/-- `π²` in the centre. -/
def z₁ : R_100154 := ⟨⟨0, 0, 1⟩, mem_center_top 1⟩

/-- `i π²` in the centre. -/
def z₂ : R_100154 := ⟨⟨0, 0, Complex.I⟩, mem_center_top Complex.I⟩

theorem z₂_not_mem : z₂ ∉ Ideal.span {z₁} := by
  rw [Ideal.mem_span_singleton']
  rintro ⟨r, hr⟩
  have hc : (r : W).a = Complex.I := by
    simpa [z₁, z₂] using congrArg (fun w : R_100154 => (w : W).c) hr
  have hreal := conj_a_of_mem_center r.property
  rw [hc, Complex.conj_I] at hreal
  exact Complex.I_ne_zero (by linear_combination -hreal / 2)

theorem z₁_not_mem : z₁ ∉ Ideal.span {z₂} := by
  rw [Ideal.mem_span_singleton']
  rintro ⟨r, hr⟩
  have hc : (r : W).a * Complex.I = 1 := by
    simpa [z₁, z₂] using congrArg (fun w : R_100154 => (w : W).c) hr
  have hreal := conj_a_of_mem_center r.property
  have hc' := congrArg conj hc
  simp only [map_mul, Complex.conj_I, map_one, hreal] at hc'
  have : (2 : ℂ) = 0 := by linear_combination -(hc + hc')
  norm_num at this

end R_100153

open R_100153 in
/-- **The centre of `W` is not uniserial.** -/
theorem not_P_76_left_R_100154 : ¬ P_76.left R_100154 := fun h => by
  rcases h (Ideal.span {z₁}) (Ideal.span {z₂}) with hle | hle
  · exact z₁_not_mem (hle (Ideal.subset_span rfl))
  · exact z₂_not_mem (hle (Ideal.subset_span rfl))

namespace R_100153

open ComplexConjugate W

/-! ### Packaging for `MP_10` -/

/-- `Z(ULift W) ≅ ULift Z(W)`. -/
noncomputable def centerULiftEquiv : Subring.center (ULift.{u} W) ≃+* ULift.{u} R_100154 :=
  (Subring.centerCongr (ULift.ringEquiv (R := W))).trans (ULift.ringEquiv (R := R_100154)).symm

theorem P_76_ulift_W : P_76.left (ULift.{u} W) := P_76.ulift_iff.mpr P_76_W

theorem not_P_76_center_ulift : ¬ P_76.left (Subring.center (ULift.{u} W)) := fun h =>
  not_P_76_left_R_100154 (P_76.ulift_iff.mp (P_76.transfer centerULiftEquiv h))

/-- **Generic refutation of `MP_10`** from `W`: any property that `W` has but its centre lacks is
not inherited by centres. -/
theorem not_MP_10_of_W {P : RingProperty.{u}} (h1 : P.left (ULift.{u} W))
    (h2 : ¬ P.left (ULift.{u} R_100154)) : ¬ MP_10.{u} P := fun h =>
  h2 (P.well_defined centerULiftEquiv (h h1))

end R_100153

end DartLean
