module

public import DartLean.Slop.Rings.R_30.ToInt

@[expose] public section

namespace DartLean

/-! # Coordinate maps on `RING_000030`

The `(2,2)`-entry `R_30 →+* F₂` (`R_30.toB`) and the off-diagonal entry `R_30 →+ F₂`
(`R_30.entryHom`), together with the `(1,1)`-entry `R_30.toInt`; used for the `RING_000026`
cells proved through `R_26 ≅ R_30` (`DartLean/Slop/Rings/R_26/Iso.lean`). -/

namespace R_30

/-- The `(2,2)`-entry of `R_30`, as a ring homomorphism to `F₂`. -/
def toB : R_30 →+* ZMod 2 where
  toFun x := x.fst.2
  map_one' := rfl
  map_mul' x y := congrArg Prod.snd (Triangular.fst_mul (A := ℤ) (B := ZMod 2) (N := R_30N) x y)
  map_zero' := rfl
  map_add' x y := congrArg Prod.snd
    (TrivSqZeroExt.fst_add (R := ℤ × ZMod 2) (M := TriBimod ℤ (ZMod 2) R_30N) x y)

@[simp] theorem toB_mk (a : ℤ) (b n : ZMod 2) : toB (mk a b n) = b := by
  change (mk a b n).fst.2 = b
  rw [fst_mk]

theorem toB_apply (x : R_30) : toB x = x.fst.2 := rfl

theorem toInt_apply' (x : R_30) : toInt x = x.fst.1 := rfl

/-- The off-diagonal entry of `R_30`, as an additive map. -/
def entryHom : R_30 →+ ZMod 2 where
  toFun x := x.entry
  map_zero' := by rw [← mk_zero, entry_mk]
  map_add' x y := by
    conv_lhs => rw [← mk_fst_entry x, ← mk_fst_entry y, mk_add_mk, entry_mk]

@[simp] theorem entryHom_apply (x : R_30) : entryHom x = x.entry := rfl

end R_30

end DartLean
