module

public import DartLean.Slop.Rings.R_22.NormalForm
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Monomial

@[expose] public section

namespace DartLean

namespace R_22

open Polynomial

/-! # `RING_000022` is the triangular ring `{ [[p, q], [0, p(0)]] : p, q ∈ ℤ[X] }`

The normal form `z = p(x) + q(x)·y` (`exists_normalForm`) multiplies by
`(p + q y)(p' + q' y) = p p' + (p q' + q · p'(0)) y`, since `y · p'(x) = p'(0) · y` and `y² = 0`.
That is exactly matrix multiplication in

`z ↦ !![p, q; 0, C p(0)] : R_22 →+* M₂(ℤ[X])`,

which is `repT` below.  `repT` is **injective** (`repT_injective`), so the normal form is unique;
that is the one fact the `P_64` / `P_73` / `P_85` cells all need and that `pi` alone (which only
sees `p`) cannot give.

The other structural input, used everywhere, is `y_mul` : `y · a = ε(a) · y`, where `ε : R_22 ↠ ℤ`
is the augmentation.  It says right multiplication on the ideal `ℤ[x]·y` factors through `ℤ`,
which is why `R_22` is left but not right Noetherian. -/

/-- The image of `x` in `M₂(ℤ[X])`. -/
noncomputable def MX : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) := !![X, 0; 0, 0]

/-- The image of `y` in `M₂(ℤ[X])`. -/
noncomputable def MY : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) := !![0, 1; 0, 0]

theorem MY_mul_MY : MY * MY = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [MY, Matrix.mul_apply, Fin.sum_univ_two]

theorem MY_mul_MX : MY * MX = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [MY, MX, Matrix.mul_apply, Fin.sum_univ_two]

/-- `ℤ⟨x, y⟩ → M₂(ℤ[X])`. -/
noncomputable def repTFree : DieudonneFree →+* Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
  (FreeAlgebra.lift ℤ (A := Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) fun i : Fin 2 =>
    if i = 0 then MX else MY).toRingHom

@[simp] theorem repTFree_X0 : repTFree R_22.X0 = MX := by
  simp [repTFree, R_22.X0, FreeAlgebra.lift_ι_apply]

@[simp] theorem repTFree_Y0 : repTFree R_22.Y0 = MY := by
  simp [repTFree, R_22.Y0, FreeAlgebra.lift_ι_apply]

/-- The triangular model `R_22 →+* M₂(ℤ[X])`, `x ↦ !![X,0;0,0]`, `y ↦ !![0,1;0,0]`. -/
noncomputable def repT : R_22 →+* Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
  RingQuot.lift ⟨repTFree, by
    rintro _ _ (_ | _)
    · rw [map_mul, repTFree_Y0, MY_mul_MY, map_zero]
    · rw [map_mul, repTFree_Y0, repTFree_X0, MY_mul_MX, map_zero]⟩

@[simp] theorem repT_mk (a : DieudonneFree) : repT (mk a) = repTFree a :=
  RingQuot.lift_mkRingHom_apply _ _ _

@[simp] theorem repT_x : repT x = MX := by rw [x, repT_mk, repTFree_X0]

@[simp] theorem repT_y : repT y = MY := by rw [y, repT_mk, repTFree_Y0]

/-- `p ↦ !![p, 0; 0, C p(0)]`, the image of `ℤ[x] ⊆ R_22`. -/
noncomputable def FT : Polynomial ℤ →+* Matrix (Fin 2) (Fin 2) (Polynomial ℤ) where
  toFun p := !![p, 0; 0, C (p.coeff 0)]
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp []
  map_mul' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Polynomial.mul_coeff_zero]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' p q := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem repT_evalx (p : Polynomial ℤ) : repT (evalx p) = !![p, 0; 0, C (p.coeff 0)] := by
  have h : repT.comp evalx = FT := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · rw [RingHom.comp_apply, evalx_C, map_intCast]
      change _ = FT (C a)
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [FT, Matrix.intCast_apply]
    · rw [RingHom.comp_apply, evalx_X, repT_x]
      change _ = FT X
      ext i j
      fin_cases i <;> fin_cases j <;> simp [FT, MX]
  exact congrArg (fun F => F p) h

/-- The `(0,1)` entry of the triangular model: the coefficient of `y` in the normal form. -/
noncomputable def ycoeff : R_22 →+ Polynomial ℤ where
  toFun z := repT z 0 1
  map_zero' := by simp
  map_add' a b := by simp

@[simp] theorem ycoeff_apply (z : R_22) : ycoeff z = repT z 0 1 := rfl

@[simp] theorem ycoeff_evalx_mul_y (q : Polynomial ℤ) : ycoeff (evalx q * y) = q := by
  rw [ycoeff_apply, map_mul, repT_evalx, repT_y]
  simp [MY, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The `y`-part of the normal form is unique.** -/
theorem evalx_mul_y_injective : Function.Injective (fun q : Polynomial ℤ => evalx q * y) := by
  intro q q' h
  have h2 := congrArg ycoeff h
  rwa [ycoeff_evalx_mul_y, ycoeff_evalx_mul_y] at h2

theorem evalx_mul_y_eq_zero_iff {q : Polynomial ℤ} : evalx q * y = 0 ↔ q = 0 := by
  constructor
  · intro h
    have h2 := congrArg ycoeff h
    rwa [ycoeff_evalx_mul_y, map_zero] at h2
  · rintro rfl; simp

/-- **The normal form is unique**, equivalently: `repT` is injective, i.e. `R_22` *is* the
triangular ring `{ [[p, q], [0, p(0)]] }`. -/
theorem repT_injective : Function.Injective repT := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨p, q, rfl⟩ := exists_normalForm z
  have hp : p = 0 := by
    have h0 := congrFun (congrFun hz 0) 0
    rw [map_add, repT_evalx, map_mul, repT_evalx, repT_y] at h0
    simpa [MY, Matrix.mul_apply, Fin.sum_univ_two] using h0
  have hq : q = 0 := by
    have h1 := congrFun (congrFun hz 0) 1
    rw [map_add, repT_evalx, map_mul, repT_evalx, repT_y] at h1
    simpa [MY, Matrix.mul_apply, Fin.sum_univ_two] using h1
  rw [hp, hq]
  simp

/-- **The normal form is unique**, in the form used by the cell files. -/
theorem normalForm_eq_zero_iff {p q : Polynomial ℤ} :
    evalx p + evalx q * y = 0 ↔ p = 0 ∧ q = 0 := by
  constructor
  · intro h
    have hp : p = 0 := by
      have h2 := congrArg pi h
      rwa [map_add, pi_evalx, map_mul, pi_y, mul_zero, add_zero, map_zero] at h2
    refine ⟨hp, ?_⟩
    rw [hp, map_zero, zero_add] at h
    exact evalx_mul_y_eq_zero_iff.mp h
  · rintro ⟨rfl, rfl⟩; simp

theorem x_ne_zero : x ≠ 0 := by
  intro h
  have h2 : MX = (0 : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) := by
    rw [← repT_x, h, map_zero]
  have := congrFun (congrFun h2 0) 0
  simp [MX] at this

/-! ### The augmentation on the normal form -/

@[simp] theorem eps_x : eps x = 0 := by rw [x, eps_mk, epsFree_X0]

@[simp] theorem eps_y : eps y = 0 := by rw [y, eps_mk, epsFree_Y0]

theorem eps_evalx (p : Polynomial ℤ) : eps (evalx p) = p.coeff 0 := by
  have h : eps.comp evalx = Polynomial.evalRingHom 0 := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp
    · rw [RingHom.comp_apply, evalx_X, eps_x]; simp
  have := congrArg (fun F => F p) h
  simpa [Polynomial.coeff_zero_eq_eval_zero] using this

theorem eps_normalForm (p q : Polynomial ℤ) :
    eps (evalx p + evalx q * y) = p.coeff 0 := by
  rw [map_add, map_mul, eps_y, mul_zero, add_zero, eps_evalx]

theorem intCast_mul_y_eq_zero_iff {n : ℤ} : (n : R_22) * y = 0 ↔ n = 0 := by
  rw [← evalx_C n, evalx_mul_y_eq_zero_iff, Polynomial.C_eq_zero]

/-! ### Right multiplication factors through the augmentation -/

/-- **`y · a = ε(a) · y`** for every `a`: right multiplication by `a` acts on `y` through the
augmentation `ε : R_22 ↠ ℤ`.  This is the source of every left/right asymmetry of `R_22`. -/
theorem y_mul (a : R_22) : y * a = (eps a : R_22) * y := by
  obtain ⟨b, rfl⟩ := mk_surjective a
  refine FreeAlgebra.induction ℤ (Fin 2)
    (motive := fun b => y * mk b = (eps (mk b) : R_22) * y) ?_ ?_ ?_ ?_ b
  · intro r
    have h : (algebraMap ℤ DieudonneFree) r = (r : DieudonneFree) := by simp
    rw [h, map_intCast, map_intCast]
    exact ((Int.cast_commute r y).eq).symm
  · intro i
    fin_cases i
    · change y * x = ((eps x : ℤ) : R_22) * y
      rw [y_mul_x, show eps x = 0 by rw [x, eps_mk, epsFree_X0]]
      simp
    · change y * y = ((eps y : ℤ) : R_22) * y
      rw [y_mul_y, show eps y = 0 by rw [y, eps_mk, epsFree_Y0]]
      simp
  · intro b c hb hc
    simp only [map_mul]
    rw [← mul_assoc, hb, mul_assoc, hc, ← mul_assoc, ← Int.cast_mul]
  · intro b c hb hc
    simp only [map_add]
    rw [mul_add, hb, hc, Int.cast_add, add_mul]

theorem evalx_mul_y_mul (q : Polynomial ℤ) (a : R_22) :
    (evalx q * y) * a = evalx (q * C (eps a)) * y := by
  rw [mul_assoc, y_mul, map_mul, evalx_C, ← mul_assoc]

end R_22

end DartLean
