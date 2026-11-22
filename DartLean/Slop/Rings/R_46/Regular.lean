module

public import DartLean.Slop.Rings.R_46.Top
public import DartLean.Slop.Rings.R_46.P_144

@[expose] public section

namespace DartLean

/-! # Units and one-sided regular elements of `RING_000046`

`R = [[F₂, F₂], [0, ℤ_(2)]]`.  Writing `x = [[a, n], [0, b]]`:

* `x` is a **unit** iff `a = 1` and `b` is a unit of `ℤ_(2)` (i.e. `b` is odd);
* `x` is **right regular** (`y x = 0 ⟹ y = 0`) iff it is a unit — DART's reason for
  `PROP_000083` on the left, *"left regular elements are units"*;
* `x` is **left regular** (`x y = 0 ⟹ y = 0`) iff `a = 1` and `b ≠ 0`.  This is a strictly larger
  set: `[[1,1],[0,2]]` is left regular and not a unit — DART's witness for `PROP_000083` failing
  on the right.
-/

@[simp] theorem R_46_fst_mk (a : ZMod 2) (b : R_69) (n : ZMod 2) :
    (R_46.mk a b n).fst = (a, b) := by
  rw [R_46.mk, Triangular.fst_mk]

theorem R_46_mk_fst_snd (x : R_46) :
    R_46.mk x.fst.1 x.fst.2 (R_46N.val (TriBimod.val x.snd)) = x := by
  rw [R_46.mk, R_46N.of_val]
  exact Triangular.mk_fst_snd x

theorem R_46_exists_mk (x : R_46) : ∃ a b n, x = R_46.mk a b n :=
  ⟨_, _, _, (R_46_mk_fst_snd x).symm⟩

theorem R_46_isUnit_iff_fst (x : R_46) : IsUnit x ↔ IsUnit x.fst :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst

theorem ZMod2_isUnit_iff (a : ZMod 2) : IsUnit a ↔ a = 1 := by
  refine ⟨fun h => DartLean.NielsenACCP.zmod2_eq_one (c := a) fun hz => ?_, fun h => h ▸ isUnit_one⟩
  obtain ⟨c, hc⟩ := h.exists_right_inv
  rw [hz, zero_mul] at hc
  exact (by decide : (0 : ZMod 2) ≠ 1) hc

theorem R_69_isUnit_iff_residue (b : R_69) : IsUnit b ↔ R_46residue b ≠ 0 := by
  refine ⟨fun h hz => ?_, fun h => ?_⟩
  · have hu : IsUnit (R_46residue b) := h.map R_46residue
    rw [hz] at hu
    obtain ⟨c, hc⟩ := hu.exists_right_inv
    rw [zero_mul] at hc
    exact (by decide : (0 : ZMod 2) ≠ 1) hc
  · refine IsLocalRing.notMem_maximalIdeal.mp ?_
    rw [← R_46_ker_residue, RingHom.mem_ker]
    exact h

/-- **Units of `RING_000046`**: `[[a,n],[0,b]]` is a unit iff `a = 1` and `b` is odd. -/
theorem R_46_isUnit_mk_iff (a : ZMod 2) (b : R_69) (n : ZMod 2) :
    IsUnit (R_46.mk a b n) ↔ a = 1 ∧ R_46residue b ≠ 0 := by
  rw [R_46_isUnit_iff_fst, R_46.mk, Triangular.fst_mk, Prod.isUnit_iff, ZMod2_isUnit_iff,
    R_69_isUnit_iff_residue]

theorem R_46_mk_ne_zero {a : ZMod 2} {b : R_69} {n : ZMod 2}
    (h : a ≠ 0 ∨ b ≠ 0 ∨ n ≠ 0) : R_46.mk a b n ≠ 0 := by
  intro hz
  rw [← DartLean.R_46.mk_zero, R_46.mk_eq_mk_iff] at hz
  rcases h with h | h | h
  · exact h hz.1
  · exact h hz.2.1
  · exact h hz.2.2

/-! ### Right regular elements are exactly the units -/

/-- **DART's reason for `PROP_000083` on the left**: if `y x = 0` forces `y = 0`, then `x` is a
unit.  If `b` is not odd, `[[0,1],[0,0]] · x = 0`; if `a = 0`, `[[1, n], [0, 0]] · x = 0`. -/
theorem R_46_isUnit_of_rightRegular {x : R_46} (hx : ∀ y : R_46, y * x = 0 → y = 0) :
    IsUnit x := by
  obtain ⟨a, b, n, rfl⟩ := R_46_exists_mk x
  have hres : R_46residue b ≠ 0 := by
    intro hz
    have hy : R_46.mk 0 0 1 * R_46.mk a b n = 0 := by
      rw [R_46.mk_mul_mk, hz, ← DartLean.R_46.mk_zero]
      exact R_46.mk_eq_mk_iff.mpr ⟨zero_mul _, zero_mul _, by ring⟩
    exact R_46_mk_ne_zero (Or.inr (Or.inr one_ne_zero)) (hx _ hy)
  have hres1 : R_46residue b = 1 := DartLean.NielsenACCP.zmod2_eq_one hres
  have ha : a = 1 := by
    refine DartLean.NielsenACCP.zmod2_eq_one (c := a) fun hz => ?_
    have hy : R_46.mk 1 0 n * R_46.mk a b n = 0 := by
      rw [R_46.mk_mul_mk, hz, hres1, ← DartLean.R_46.mk_zero]
      refine R_46.mk_eq_mk_iff.mpr ⟨mul_zero _, zero_mul _, ?_⟩
      exact (by decide : ∀ z : ZMod 2, 1 * z + z * 1 = 0) n
    exact R_46_mk_ne_zero (Or.inl one_ne_zero) (hx _ hy)
  exact (R_46_isUnit_mk_iff a b n).mpr ⟨ha, hres⟩

/-! ### `[[1,1],[0,2]]` is left regular but not a unit -/

/-- DART's witness for `PROP_000083` failing on the right: `x = [[1,1],[0,2]]` kills nothing on
the right (`x y = 0 ⟹ y = 0`), because `ℤ_(2)` is a domain and `2 ≡ 0 mod 2`. -/
theorem R_46_leftRegular_witness (y : R_46) : R_46.mk 1 2 1 * y = 0 → y = 0 := by
  obtain ⟨c, d, m, rfl⟩ := R_46_exists_mk y
  intro hy
  rw [R_46.mk_mul_mk, ← DartLean.R_46.mk_zero, R_46.mk_eq_mk_iff] at hy
  obtain ⟨h1, h2, h3⟩ := hy
  rw [one_mul] at h1
  have hd : d = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h R_69_two_ne_zero
    · exact h
  rw [hd, map_zero, mul_zero, one_mul, add_zero] at h3
  rw [h1, hd, h3, DartLean.R_46.mk_zero]

theorem R_46_witness_not_isUnit : ¬ IsUnit (R_46.mk 1 2 1) := by
  rw [R_46_isUnit_mk_iff]
  rintro ⟨-, h⟩
  exact h (by rw [map_ofNat]; decide)

end DartLean
