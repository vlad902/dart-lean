module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_19.Def
public import DartLean.Slop.Rings.R_14.Def

@[expose] public section

namespace DartLean

namespace RR_53

/-- The embedding `R_19 → M₂(ℚ)`: `[[a, n], [0, b]] ↦ !![↑a, n; 0, b]`, casting the integer
diagonal entry to `ℚ`. -/
def toFun (x : R_19) : Matrix (Fin 2) (Fin 2) ℚ := !![(x.fst.1 : ℚ), x.entry; 0, x.fst.2]

theorem toFun_mk (a : ℤ) (b n : ℚ) : toFun (R_19.mk a b n) = !![(a : ℚ), n; 0, b] := by
  simp [toFun, R_19.fst_mk, R_19.entry_mk]

theorem toFun_band (x : R_19) : UpperTri.Band 0 (toFun x) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [toFun]

theorem toFun_one : toFun (1 : R_19) = 1 := by
  rw [show (1 : R_19) = R_19.mk 1 1 0 from R_19.mk_one.symm, toFun_mk]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem toFun_zero : toFun (0 : R_19) = 0 := by
  rw [show (0 : R_19) = R_19.mk 0 0 0 from R_19.mk_zero.symm, toFun_mk]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem toFun_add (x y : R_19) : toFun (x + y) = toFun x + toFun y := by
  obtain ⟨a, b, n, rfl⟩ := R_19.exists_mk x
  obtain ⟨a', b', n', rfl⟩ := R_19.exists_mk y
  rw [R_19.mk_add_mk, toFun_mk, toFun_mk, toFun_mk]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem toFun_mul (x y : R_19) : toFun (x * y) = toFun x * toFun y := by
  obtain ⟨a, b, n, rfl⟩ := R_19.exists_mk x
  obtain ⟨a', b', n', rfl⟩ := R_19.exists_mk y
  rw [R_19.mk_mul_mk, toFun_mk, toFun_mk, toFun_mk, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `R_19 →+* UpperTri.UT 2 ℚ`. -/
def hom : R_19 →+* UpperTri.UT 2 ℚ where
  toFun x := ⟨toFun x, toFun_band x⟩
  map_one' := Subtype.ext toFun_one
  map_zero' := Subtype.ext toFun_zero
  map_add' x y := Subtype.ext (toFun_add x y)
  map_mul' x y := Subtype.ext (toFun_mul x y)

theorem hom_injective : Function.Injective hom := by
  intro x y h
  obtain ⟨a, b, n, rfl⟩ := R_19.exists_mk x
  obtain ⟨a', b', n', rfl⟩ := R_19.exists_mk y
  have h' : toFun (R_19.mk a b n) = toFun (R_19.mk a' b' n') := congrArg Subtype.val h
  rw [toFun_mk, toFun_mk] at h'
  have h00 : ((a : ℚ) : ℚ) = ((a' : ℚ) : ℚ) := congrFun (congrFun h' 0) 0
  have h01 : n = n' := congrFun (congrFun h' 0) 1
  have h11 : b = b' := congrFun (congrFun h' 1) 1
  exact R_19.mk_eq_mk_iff.mpr ⟨by exact_mod_cast h00, h11, h01⟩

end RR_53

/-- `RINGRELATION_000053`: `RING_000019` (right-not-left Noetherian triangular ring)
`SUBRING_OF` `RING_000014` (`T_n(ℚ)`), at `n = 2`: `[[a, n], [0, b]] ↦ !![↑a, n; 0, b]`. -/
@[dart_ring_rel]
theorem RR_53 : SubringOf R_19 (R_14 ⟨2, by norm_num⟩) := ⟨RR_53.hom, RR_53.hom_injective⟩

end DartLean
