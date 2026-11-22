module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_217.Def
public import DartLean.Slop.Rings.R_170.Def

@[expose] public section

namespace DartLean

namespace RR_220

/-- The embedding `R_217 → R_170`: `[[a, n], [0, b]] ↦ c170 a n b 0`. Matches DaRT's own note on
`RINGRELATION_000220`, that the image is the `4 × 4` upper triangular pattern
`!![a, n, 0, 0; 0, b, 0, 0; 0, 0, b, 0; 0, 0, 0, a]` (`R_170_matrix_form` with `s = 0`). -/
def toFun (x : R_217) : R_170 := c170 x.fst.1 x.entry x.fst.2 0

theorem toFun_mk (a b n : ZMod 2) : toFun (R_217.mk a b n) = c170 a n b 0 := by
  simp [toFun, R_217.fst_mk, R_217.entry_mk]

theorem toFun_one : toFun (1 : R_217) = 1 := by
  rw [show (1 : R_217) = R_217.mk 1 1 0 from R_217.mk_one.symm, toFun_mk, c170_one]

theorem toFun_zero : toFun (0 : R_217) = 0 := by
  rw [show (0 : R_217) = R_217.mk 0 0 0 from R_217.mk_zero.symm, toFun_mk, c170_zero]

theorem toFun_add (x y : R_217) : toFun (x + y) = toFun x + toFun y := by
  obtain ⟨a, b, n, rfl⟩ := R_217.exists_mk x
  obtain ⟨a', b', n', rfl⟩ := R_217.exists_mk y
  rw [R_217.mk_add_mk, toFun_mk, toFun_mk, toFun_mk, c170_add]
  norm_num

theorem toFun_mul (x y : R_217) : toFun (x * y) = toFun x * toFun y := by
  obtain ⟨a, b, n, rfl⟩ := R_217.exists_mk x
  obtain ⟨a', b', n', rfl⟩ := R_217.exists_mk y
  rw [R_217.mk_mul_mk, toFun_mk, toFun_mk, toFun_mk, c170_mul]
  norm_num

/-- `R_217 →+* R_170`. -/
def hom : R_217 →+* R_170 where
  toFun := toFun
  map_one' := toFun_one
  map_zero' := toFun_zero
  map_add' := toFun_add
  map_mul' := toFun_mul

theorem hom_injective : Function.Injective hom := by
  intro x y h
  obtain ⟨a, b, n, rfl⟩ := R_217.exists_mk x
  obtain ⟨a', b', n', rfl⟩ := R_217.exists_mk y
  have h' : toFun (R_217.mk a b n) = toFun (R_217.mk a' b' n') := h
  rw [toFun_mk, toFun_mk] at h'
  obtain ⟨ha, hn, hb, -⟩ := c170_eq_iff.mp h'
  exact R_217.mk_eq_mk_iff.mpr ⟨ha, hb, hn⟩

end RR_220

/-- `RINGRELATION_000220`: `RING_000217` (`T_2(F_2)`) `SUBRING_OF` `RING_000170` (basic ring of
Nakayama's QF ring), via `[[a, n], [0, b]] ↦ c170 a n b 0`, matching DaRT's own note. -/
@[dart_ring_rel]
theorem RR_220 : SubringOf R_217 R_170 := ⟨RR_220.hom, RR_220.hom_injective⟩

end DartLean
