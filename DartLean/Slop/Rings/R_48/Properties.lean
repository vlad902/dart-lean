module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_48.Def
public import DartLean.RingProperties.P_2.Def
public import DartLean.RingProperties.P_59.Def
public import Mathlib.FieldTheory.Finite.Basic
public import DartLean.RingProperties.P_61.Def
public import Mathlib.FieldTheory.RatFunc.Degree

@[expose] public section

/-! # `R_48`: ring-property facts

Proofs of `P_m` facts about `R_48` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000001` ("commutative") holds for `RING_000048`.** -/
@[dart_ring_property]
theorem P_1_R_48 (prm : R_48.Param) : P_1 (R_48 prm) := by
  dsimp [P_1]
  infer_instance

end

section

/-- **`PROP_000002` (division ring) holds for `RING_000048`**: `F_p(x)` is a field, so every
nonzero element is a unit. `P_2` is a `SymmetricRingProperty`, so this covers both recorded
sides. -/
@[dart_ring_property]
theorem P_2_R_48 (prm : R_48.Param) : P_2 (R_48 prm) := by
  dsimp [P_2, R_48]
  exact ⟨inferInstance, fun a ha => isUnit_iff_ne_zero.mpr ha⟩

end

section

open Polynomial in
/-- A constant that is a square in `K(X)` is already a square in `K`: writing the square root as
`f / g` with `g ≠ 0`, `f * f = C c * (g * g)`, and comparing leading coefficients gives
`c = (lc f / lc g)²`. -/
theorem RatFunc.isSquare_algebraMap_iff {K : Type*} [Field K] (c : K) :
    IsSquare (algebraMap K (RatFunc K) c) ↔ IsSquare c := by
  refine ⟨fun ⟨z, hz⟩ => ?_, fun h => h.map (algebraMap K (RatFunc K))⟩
  have hg : z.denom ≠ 0 := z.denom_ne_zero
  have hgK : algebraMap K[X] (RatFunc K) z.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hg
  have hpoly : z.num * z.num = Polynomial.C c * (z.denom * z.denom) := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    rw [← z.num_div_denom, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C] at hz
    rw [map_mul, map_mul, map_mul, hz]
    field_simp
  have hlc := congrArg Polynomial.leadingCoeff hpoly
  simp only [leadingCoeff_mul, leadingCoeff_C] at hlc
  have hlg : z.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hg
  exact ⟨z.num.leadingCoeff / z.denom.leadingCoeff, by field_simp; linear_combination -hlc⟩

/-- **`F_p(x)` is not Pythagorean (`PROP_000059`)** for odd `p`.  DaRT's reason: *"since with
this `p`, `F_p` cannot be Pythagorean"*.  As `p` is odd, `F_p` has a non-square `c`, and every
element of `F_p` is a sum of two squares, `c = a² + b²`.  A constant non-square of `F_p` stays a
non-square in `F_p(x)` (`RatFunc.isSquare_algebraMap_iff`), so `a² + b²` is a sum of two squares
of `F_p(x)` that is not a square. -/
@[dart_ring_property]
theorem not_P_59_R_48 (prm : R_48.Param) : ¬ P_59 (R_48 prm) := by
  rintro ⟨_, h⟩
  have hchar : ringChar (ZMod prm.p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact prm.two_lt.ne'
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare hchar
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq prm.p c
  obtain ⟨z, hz⟩ := h (algebraMap (ZMod prm.p) (RatFunc (ZMod prm.p)) a)
    (algebraMap (ZMod prm.p) (RatFunc (ZMod prm.p)) b)
  refine hc ((RatFunc.isSquare_algebraMap_iff c).1 ⟨z, ?_⟩)
  rw [← hab, ← hz]
  simp only [map_add, map_pow]
  ring

end

section

/-- **`F_p(x)` is not a perfect field (`PROP_000061`).**  DaRT's reason: *"The Frobenius
endomorphism can't be onto since you can't get `x` in the range"*.  A perfect field of
characteristic `p` is a perfect ring, so `x = yᵖ` for some `y`; but then
`1 = intDegree x = p · intDegree y`, impossible as `p ≥ 2`. -/
@[dart_ring_property]
theorem not_P_61_R_48 (prm : R_48.Param) : ¬ P_61 (R_48 prm) := by
  rintro ⟨hf, hperf⟩
  let : Field (R_48 prm) := hf.toField
  have : CharP (R_48 prm) prm.p :=
    inferInstanceAs (CharP (RatFunc (ZMod prm.p)) prm.p)
  have : ExpChar (R_48 prm) prm.p := ExpChar.prime prm.prime
  have := PerfectField.toPerfectRing (K := R_48 prm) prm.p
  obtain ⟨y, hy⟩ := surjective_frobenius (R_48 prm) prm.p (RatFunc.X : RatFunc (ZMod prm.p))
  have hy' : (y : RatFunc (ZMod prm.p)) ^ prm.p = RatFunc.X := hy
  have hy0 : (y : RatFunc (ZMod prm.p)) ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa [zero_pow prm.prime.ne_zero] using hy'.symm)
  have hdeg : ∀ n : ℕ, RatFunc.intDegree ((y : RatFunc (ZMod prm.p)) ^ n) =
      n * RatFunc.intDegree (y : RatFunc (ZMod prm.p)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hy0) hy0, ih]
      push_cast; ring
  have h1 := hdeg prm.p
  rw [hy', RatFunc.intDegree_X] at h1
  have h2 := prm.prime.two_le
  have : (2 : ℤ) ≤ prm.p := by exact_mod_cast h2
  rcases lt_trichotomy (RatFunc.intDegree (y : RatFunc (ZMod prm.p))) 0 with h | h | h <;> nlinarith

end

end DartLean
