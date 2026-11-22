module

public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_154.Def
public import Mathlib.RingTheory.Congruence.Hom

@[expose] public section

namespace DartLean

open Complex Matrix

namespace R_154

/-! # `RING_000154` is involutive

DART's recorded reason for `PROP_000163` is the map `(α, v) ↦ (ᾱ, v)`.  In the matrix model of
`Def.lean`, where an element is `[[ᾱ, v], [0, α]]`, this is the reflection in the antidiagonal:
it swaps the two diagonal entries and leaves the off-diagonal one alone.  It preserves
`R_154Sub` because complex conjugation preserves `V = V₁ ∩ V₂` (`conj_mem_Vcap`) and `ℚ(i)`, and
it preserves the ideal `R_154Ideal` because that is cut out by `α = 0` and `v ∈ V₁`, both
conjugation-stable conditions.  So it descends to `R_154`. -/

/-- The `α` coordinate: the `(1,1)` entry. -/
def alpha (x : R_154Sub) : ℂ := (x : Matrix (Fin 2) (Fin 2) ℂ) 1 1

/-- The `v` coordinate: the `(0,1)` entry. -/
def vee (x : R_154Sub) : ℂ := (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1

@[simp] theorem elem_apply_11 (α v : ℂ) : elem α v 1 1 = α := by simp [elem]
@[simp] theorem elem_apply_01 (α v : ℂ) : elem α v 0 1 = v := by simp [elem]

theorem val_eq_elem (x : R_154Sub) :
    (x : Matrix (Fin 2) (Fin 2) ℂ) = elem (alpha x) (vee x) := by
  obtain ⟨h10, -, h00, -⟩ := x.property
  ext i j
  fin_cases i <;> fin_cases j <;> simp [elem, alpha, vee, h10, h00]

theorem alpha_mem (x : R_154Sub) : alpha x ∈ Vcap := x.property.2.1
theorem vee_mem (x : R_154Sub) : vee x ∈ GaussRat := x.property.2.2.2

theorem ext_coords {x y : R_154Sub} (hα : alpha x = alpha y) (hv : vee x = vee y) : x = y :=
  Subtype.ext (by rw [val_eq_elem x, val_eq_elem y, hα, hv])

@[simp] theorem alpha_mul (x y : R_154Sub) : alpha (x * y) = alpha x * alpha y := by
  obtain ⟨h10, -, -, -⟩ := x.property
  change ((x : Matrix (Fin 2) (Fin 2) ℂ) * (y : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two, h10, alpha]

@[simp] theorem vee_mul (x y : R_154Sub) :
    vee (x * y) = (starRingEnd ℂ) (alpha x) * vee y + vee x * alpha y := by
  obtain ⟨-, -, h00, -⟩ := x.property
  change ((x : Matrix (Fin 2) (Fin 2) ℂ) * (y : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two, h00, alpha, vee]

@[simp] theorem alpha_add (x y : R_154Sub) : alpha (x + y) = alpha x + alpha y := rfl
@[simp] theorem vee_add (x y : R_154Sub) : vee (x + y) = vee x + vee y := rfl
@[simp] theorem alpha_sub (x y : R_154Sub) : alpha (x - y) = alpha x - alpha y := rfl
@[simp] theorem vee_sub (x y : R_154Sub) : vee (x - y) = vee x - vee y := rfl
@[simp] theorem alpha_one : alpha (1 : R_154Sub) = 1 := Matrix.one_apply_eq _
@[simp] theorem vee_one : vee (1 : R_154Sub) = 0 := Matrix.one_apply_ne (by decide)
@[simp] theorem alpha_zero : alpha (0 : R_154Sub) = 0 := rfl
@[simp] theorem vee_zero : vee (0 : R_154Sub) = 0 := rfl

/-- `(α, v) ↦ (ᾱ, v)` on the matrix ring `R'`. -/
def flipSub (x : R_154Sub) : R_154Sub :=
  ⟨elem ((starRingEnd ℂ) (alpha x)) (vee x),
    elem_mem (conj_mem_Vcap (alpha_mem x)) (vee_mem x)⟩

@[simp] theorem alpha_flipSub (x : R_154Sub) :
    alpha (flipSub x) = (starRingEnd ℂ) (alpha x) := elem_apply_11 _ _

@[simp] theorem vee_flipSub (x : R_154Sub) : vee (flipSub x) = vee x := elem_apply_01 _ _

theorem flipSub_involutive : Function.Involutive flipSub := fun x =>
  ext_coords (by rw [alpha_flipSub, alpha_flipSub, Complex.conj_conj]) (by rw [vee_flipSub,
    vee_flipSub])

theorem flipSub_mul (x y : R_154Sub) : flipSub (x * y) = flipSub y * flipSub x :=
  ext_coords (by simp [mul_comm]) (by simp; ring)

theorem flipSub_add (x y : R_154Sub) : flipSub (x + y) = flipSub x + flipSub y :=
  ext_coords (by simp) (by simp)

theorem flipSub_one : flipSub 1 = 1 := ext_coords (by simp) (by simp)

theorem flipSub_zero : flipSub 0 = 0 := ext_coords (by simp) (by simp)

theorem mem_ideal_iff (x : R_154Sub) :
    x ∈ R_154Ideal ↔ alpha x = 0 ∧ vee x ∈ V₁ := by
  rw [R_154Ideal, TwoSidedIdeal.mem_mk']
  rfl

theorem flipSub_mem_ideal {x : R_154Sub} (hx : x ∈ R_154Ideal) : flipSub x ∈ R_154Ideal := by
  rw [mem_ideal_iff] at hx ⊢
  refine ⟨?_, ?_⟩
  · rw [alpha_flipSub, hx.1, map_zero]
  · rw [vee_flipSub]; exact hx.2

/-- `x ↦ op (flipSub x)` as a ring homomorphism into the opposite of the quotient. -/
def flipHom : R_154Sub →+* (R_154)ᵐᵒᵖ where
  toFun x := MulOpposite.op (mk (flipSub x))
  map_one' := by rw [flipSub_one, map_one, MulOpposite.op_one]
  map_mul' x y := by rw [flipSub_mul, map_mul, MulOpposite.op_mul]
  map_zero' := by rw [flipSub_zero, map_zero, MulOpposite.op_zero]
  map_add' x y := by rw [flipSub_add, map_add, MulOpposite.op_add]

theorem flipHom_le_ker : R_154Ideal.ringCon ≤ RingCon.ker flipHom := by
  intro x y hxy
  change flipHom x = flipHom y
  rw [TwoSidedIdeal.rel_iff] at hxy
  have h : flipSub x - flipSub y ∈ R_154Ideal := by
    have := flipSub_mem_ideal hxy
    rwa [mem_ideal_iff, alpha_flipSub, vee_flipSub, alpha_sub, vee_sub, map_sub,
      ← alpha_flipSub x, ← alpha_flipSub y, ← vee_flipSub x, ← vee_flipSub y, ← alpha_sub,
      ← vee_sub, ← mem_ideal_iff] at this
  change MulOpposite.op (mk (flipSub x)) = MulOpposite.op (mk (flipSub y))
  refine congrArg MulOpposite.op ((RingCon.eq (c := R_154Ideal.ringCon)).mpr ?_)
  rw [TwoSidedIdeal.rel_iff]
  exact h

/-- The descent of the flip to `R_154`. -/
def flipQuot : R_154 →+* (R_154)ᵐᵒᵖ := R_154Ideal.ringCon.lift flipHom flipHom_le_ker

theorem flipQuot_mk (x : R_154Sub) : flipQuot (mk x) = MulOpposite.op (mk (flipSub x)) :=
  RingCon.lift_mk' flipHom_le_ker x

/-- The involution on `R_154`. -/
def starFun (z : R_154) : R_154 := (flipQuot z).unop

theorem starFun_mk (x : R_154Sub) : starFun (mk x) = mk (flipSub x) := by
  rw [starFun, flipQuot_mk, MulOpposite.unop_op]

/-- **DART's involution `(α, v) ↦ (ᾱ, v)` on `RING_000154`.** -/
@[instance_reducible]
def starRing : StarRing R_154 where
  star := starFun
  star_involutive z := by
    obtain ⟨x, rfl⟩ := mk_surjective z
    rw [starFun_mk, starFun_mk, flipSub_involutive x]
  star_mul a b := by rw [starFun, starFun, starFun, map_mul, MulOpposite.unop_mul]
  star_add a b := by rw [starFun, starFun, starFun, map_add, MulOpposite.unop_add]

end R_154

/-- **`PROP_000163` ("involutive") for `RING_000154`**, the nonlocal endomorphism ring of a
uniserial module. -/
@[dart_ring_property]
theorem P_163_R_154 : P_163 R_154 := ⟨R_154.starRing⟩

end DartLean
