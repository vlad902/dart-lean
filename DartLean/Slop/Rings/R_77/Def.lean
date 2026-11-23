module

public import DartLean.Slop.Rings.R_76.Def
public import Mathlib.Analysis.Normed.Ring.Lemmas

@[expose] public section

open Cardinal

namespace DartLean

@[implicit_reducible]
def R_77 := Zsqrtd (-5)

instance : CommRing R_77 := by unfold R_77; infer_instance

instance : Nontrivial R_77 := inferInstanceAs (Nontrivial (Zsqrtd (-5)))

/-- Unlike `GaussianInt`, `ℤ√(-5)` has no ready-made `IsDomain`/`EuclideanDomain` instance in
Mathlib (the generic `NoZeroDivisors (ℤ√d)` instance in `Mathlib/NumberTheory/Zsqrtd/Basic.lean` is
only stated for `d : ℕ`, i.e. nonneg discriminants). Build it directly instead:
`norm a = a.re^2 + 5*a.im^2 = 0`
forces `a.re = a.im = 0` since both summands are nonneg squares. -/
theorem R_77_norm_eq_zero {a : Zsqrtd (-5)} (h : Zsqrtd.norm a = 0) : a = 0 := by
  rw [Zsqrtd.norm_def] at h
  have h1 : a.re = 0 := by nlinarith [sq_nonneg a.re, sq_nonneg a.im]
  have h2 : a.im = 0 := by nlinarith [sq_nonneg a.re, sq_nonneg a.im]
  ext <;> simp [h1, h2]

instance R_77_nzd : NoZeroDivisors (Zsqrtd (-5)) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have hn : Zsqrtd.norm a * Zsqrtd.norm b = 0 := by
      rw [← Zsqrtd.norm_mul, hab, Zsqrtd.norm_zero]
    rcases mul_eq_zero.mp hn with h | h
    · exact Or.inl (R_77_norm_eq_zero h)
    · exact Or.inr (R_77_norm_eq_zero h)

instance R_77_dom : IsDomain (Zsqrtd (-5)) := NoZeroDivisors.to_isDomain _

/-- `IsNoetherianRing.of_finite`: a ring that is module-finite over a Noetherian (central) subring
is itself Noetherian. `ℤ√(-5)` is module-finite over `ℤ` (`Zsqrtd.instModuleFinite`, proved
generically for any `Zsqrtd d` in `R_76/Def.lean`), and `ℤ` is Noetherian. -/
instance R_77_noeth : IsNoetherianRing (Zsqrtd (-5)) :=
  IsNoetherianRing.of_finite ℤ (Zsqrtd (-5))

/-- Every finite-type algebra over a Jacobson ring is Jacobson (`isJacobsonRing_of_finiteType`),
applied to the module-finite (hence finite-type) `ℤ`-algebra `ℤ√(-5)`. -/
instance R_77_jacobson : IsJacobsonRing (Zsqrtd (-5)) :=
  isJacobsonRing_of_finiteType (A := ℤ) (B := Zsqrtd (-5))

/-- `ℤ√(-5)` is module-finite over `ℤ` (`Zsqrtd.instModuleFinite`), hence integral over it. -/
instance R_77_isIntegral : Algebra.IsIntegral ℤ (Zsqrtd (-5)) := Algebra.IsIntegral.of_finite ℤ _

/-- Going-up for the integral extension `ℤ ⊆ ℤ√(-5)`: `Ring.DimensionLEOne.of_isIntegral` says a
domain that is integral over a dimension-`≤ 1` ring is itself of dimension `≤ 1` (a nonzero prime
`p` contracts to a nonzero prime of `ℤ`, which is maximal since `ℤ` is a PID, and maximality lifts
back up along an integral extension). -/
instance R_77_dimensionLEOne : Ring.DimensionLEOne (Zsqrtd (-5)) :=
  Ring.DimensionLEOne.of_isIntegral (R := ℤ) _

/-- `2 ∈ ℤ√(-5)` is not a unit: any inverse `b` would give `2 * b = 1`, whence (looking at real
parts, `re (2 * b) = 2 * b.re` since `2` is real) `2 * b.re = 1` in `ℤ`, impossible. -/
theorem R_77_not_isField : ¬ IsField (Zsqrtd (-5)) := fun ⟨_, _, h⟩ => by
  obtain ⟨b, hb⟩ := h (a := (2 : Zsqrtd (-5))) two_ne_zero
  have hre : (2 * b : Zsqrtd (-5)).re = (1 : Zsqrtd (-5)).re := by rw [hb]
  rw [Zsqrtd.re_mul] at hre
  simp at hre
  omega

attribute [dart_ring] R_77

end DartLean
