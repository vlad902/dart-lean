module

public import DartLean.Slop.Rings.R_30.Def
public import DartLean.Slop.Triangular.TriangularExtra

@[expose] public section

namespace DartLean

/-- The `(1,1)`-entry of `RING_000030`, as a ring homomorphism to `ℤ`.  Several of DART's
"lacks" facts for `RING_000030` are visible already in this corner: idempotents of `R_30` map to
`0` or `1`, and units map to `±1`. -/
def R_30.toInt : R_30 →+* ℤ := Triangular.fstRingHom (A := ℤ) (B := ZMod 2) (N := R_30N)

@[simp] theorem R_30.toInt_mk (a : ℤ) (b n : ZMod 2) : R_30.toInt (mk a b n) = a := by
  change (mk a b n).fst.1 = a
  rw [fst_mk]

/-- The full multiplication rule of `RING_000030` in terms of the three entries of a general
element:
`[[a,n],[0,b]] · [[a',n'],[0,b']] = [[a a', (a mod 2) n' + n b'], [0, b b']]`. -/
theorem R_30.mul_eq (x y : R_30) :
    x * y = mk (x.fst.1 * y.fst.1) (x.fst.2 * y.fst.2)
      ((x.fst.1 : ZMod 2) * y.entry + x.entry * y.fst.2) := by
  conv_lhs => rw [← mk_fst_entry x, ← mk_fst_entry y]
  rw [mk_mul_mk]

/-- `[[a,n],[0,b]] · y`, with the left factor spelled out. -/
theorem R_30.mk_mul (a : ℤ) (b n : ZMod 2) (y : R_30) :
    mk a b n * y = mk (a * y.fst.1) (b * y.fst.2) ((a : ZMod 2) * y.entry + n * y.fst.2) := by
  conv_lhs => rw [← mk_fst_entry y]
  rw [mk_mul_mk]

/-- `y · [[a,n],[0,b]]`, with the right factor spelled out. -/
theorem R_30.mul_mk (y : R_30) (a : ℤ) (b n : ZMod 2) :
    y * mk a b n = mk (y.fst.1 * a) (y.fst.2 * b) ((y.fst.1 : ZMod 2) * n + y.entry * b) := by
  conv_lhs => rw [← mk_fst_entry y]
  rw [mk_mul_mk]

/-- An idempotent of `R_30` has corner entry `0` or `1`. -/
theorem R_30.toInt_isIdempotentElem {e : R_30} (he : IsIdempotentElem e) :
    R_30.toInt e = 0 ∨ R_30.toInt e = 1 := by
  have hEidem : R_30.toInt e * R_30.toInt e = R_30.toInt e := by rw [← map_mul, he.eq]
  have h0 : R_30.toInt e * (R_30.toInt e - 1) = 0 := by
    rw [mul_sub, mul_one, hEidem, sub_self]
  rcases mul_eq_zero.mp h0 with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

/-- A unit of `R_30` has corner entry `±1`. -/
theorem R_30.toInt_isUnit {u : R_30} (hu : IsUnit u) :
    R_30.toInt u = 1 ∨ R_30.toInt u = -1 :=
  Int.isUnit_iff.mp (hu.map R_30.toInt)

end DartLean
