module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_170.Def
public import DartLean.Slop.Rings.R_16.Def

@[expose] public section

namespace DartLean

namespace RR_66

/-- The embedding `R_170 → M₄(F₂)`, reading off `R_170`'s four free parameters `a p r s`
(`R_170_matrix_form`) from the ambient `6 × 6` matrix. -/
def toFun (x : R_170) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![x.val.val 0 0, x.val.val 0 2, 0, 0;
     0, x.val.val 2 2, 0, 0;
     0, 0, x.val.val 2 2, x.val.val 3 4;
     0, 0, 0, x.val.val 0 0]

theorem toFun_c170 (a p r s : ZMod 2) :
    toFun (c170 a p r s) = !![a, p, 0, 0; 0, r, 0, 0; 0, 0, r, s; 0, 0, 0, a] := by
  simp [toFun, c170_val, e72, m72]

theorem toFun_band (x : R_170) : UpperTri.Band 0 (toFun x) := by
  obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
  rw [toFun_c170]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

theorem toFun_one : toFun (1 : R_170) = 1 := by
  rw [c170_one, toFun_c170]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem toFun_zero : toFun (0 : R_170) = 0 := by
  rw [c170_zero, toFun_c170]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem toFun_add (x y : R_170) : toFun (x + y) = toFun x + toFun y := by
  obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
  obtain ⟨a', p', r', s', rfl⟩ := c170_surjective y
  rw [c170_add, toFun_c170, toFun_c170, toFun_c170]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem toFun_mul (x y : R_170) : toFun (x * y) = toFun x * toFun y := by
  obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
  obtain ⟨a', p', r', s', rfl⟩ := c170_surjective y
  rw [c170_mul, toFun_c170, toFun_c170, toFun_c170]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- `R_170 →+* UpperTri.UT 4 (ZMod 2)`. -/
def hom : R_170 →+* UpperTri.UT 4 (ZMod 2) where
  toFun x := ⟨toFun x, toFun_band x⟩
  map_one' := Subtype.ext toFun_one
  map_zero' := Subtype.ext toFun_zero
  map_add' x y := Subtype.ext (toFun_add x y)
  map_mul' x y := Subtype.ext (toFun_mul x y)

theorem hom_injective : Function.Injective hom := by
  intro x y h
  obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
  obtain ⟨a', p', r', s', rfl⟩ := c170_surjective y
  have h' : toFun (c170 a p r s) = toFun (c170 a' p' r' s') := congrArg Subtype.val h
  rw [toFun_c170, toFun_c170] at h'
  have h00 : a = a' := congrFun (congrFun h' 0) 0
  have h01 : p = p' := congrFun (congrFun h' 0) 1
  have h11 : r = r' := congrFun (congrFun h' 1) 1
  have h23 : s = s' := congrFun (congrFun h' 2) 3
  exact c170_eq_iff.mpr ⟨h00, h01, h11, h23⟩

end RR_66

/-- `RINGRELATION_000066`: `RING_000170` (basic ring of Nakayama's QF ring) `SUBRING_OF`
`RING_000016` (`T_n(F_2)`), at `n = 4`: `c170 a p r s ↦ !![a,p,0,0; 0,r,0,0; 0,0,r,s; 0,0,0,a]`,
DaRT's own `4 × 4` description of `R_170` (`R_170_matrix_form`). -/
@[dart_ring_rel]
theorem RR_66 : SubringOf R_170 (R_16 ⟨4, by norm_num⟩) := ⟨RR_66.hom, RR_66.hom_injective⟩

end DartLean
