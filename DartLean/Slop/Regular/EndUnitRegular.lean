module

public import DartLean.RingProperties.P_13.Def
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

namespace DartLean

/-! # Unit regularity fails for the full linear ring

Two independent pieces, combined to refute `PROP_000013` (unit regular) for
`RING_000015 = End_ℚ(ℚ^{(ℕ)})`:

1. **Unit regular ⟹ Dedekind finite** (`isDedekindFiniteMonoid_of_P_13`).  If `x = x u x` with
   `u` a unit and `x b = 1`, then multiplying `x = x u x` on the right by `b` gives `x u = 1`, so
   `x = u⁻¹` is a unit; hence `b = x⁻¹ = u` and `b x = 1`.  (DART has `T_47 : P_13 ↔ P_27 ∧ P_14`
   and `StableRange.isDedekindFiniteMonoid_of_isStableRange1`, which is the same fact by a longer
   route; the direct argument is three lines.)

2. **`End_K(V)` is not Dedekind finite as soon as `V` admits an injective non-surjective
   endomorphism** (`not_isDedekindFiniteMonoid_moduleEnd`): over a field such an `f` has a left
   inverse `g` with `g * f = 1`, and `f * g = 1` would make `f` surjective.  For
   `V = ℕ →₀ K` the unilateral shift `eⱼ ↦ e_{j+1}` is the witness.

So `End_K(ℕ →₀ K)` is von Neumann regular (`EndVNR.isVonNeumannRegular_moduleEnd`) but **not**
unit regular — the standard separating example for `PROP_000013` vs `PROP_000014`. -/

namespace EndUnitRegular

variable {R : Type*} [Ring R]

/-- **A unit regular ring is Dedekind finite.** -/
theorem isDedekindFiniteMonoid_of_P_13 (h : P_13 R) : IsDedekindFiniteMonoid R where
  mul_eq_one_symm {a b} hab := by
    obtain ⟨u, hu⟩ := h a
    -- multiplying `a = a u a` on the right by `b` and using `a b = 1` gives `a u = 1`
    have hau : a * (u : R) = 1 := by
      have h2 := congrArg (fun z => z * b) hu
      rw [hab, mul_assoc (a * (u : R)) a b, hab, mul_one] at h2
      exact h2.symm
    -- hence `a = u⁻¹`
    have ha : a = ((u⁻¹ : Rˣ) : R) := by
      have h3 := congrArg (fun z => z * ((u⁻¹ : Rˣ) : R)) hau
      rwa [mul_assoc, u.mul_inv, mul_one, one_mul] at h3
    -- and `b = u`
    have hb : b = (u : R) := by
      have h4 := congrArg (fun z => ((u : R)) * z) hab
      rw [ha, ← mul_assoc, u.mul_inv, one_mul, mul_one] at h4
      exact h4
    rw [hb, ha, u.mul_inv]

section End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **`End_K(V)` is not Dedekind finite** once `V` carries an injective, non-surjective
endomorphism. -/
theorem not_isDedekindFiniteMonoid_moduleEnd {f : Module.End K V}
    (hinj : Function.Injective f) (hsurj : ¬ Function.Surjective f) :
    ¬ IsDedekindFiniteMonoid (Module.End K V) := by
  intro hdf
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have hgf : g * f = (1 : Module.End K V) := hg
  have hfg : f * g = (1 : Module.End K V) := IsDedekindFiniteMonoid.mul_eq_one_symm hgf
  refine hsurj fun v => ⟨g v, ?_⟩
  have := congrArg (fun m : Module.End K V => m v) hfg
  simpa using this

end End

end EndUnitRegular

end DartLean
