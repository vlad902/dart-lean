module

public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

/-! # Central lifts in left Bézout rings

If a quotient is Dedekind finite and its kernel lies in the Jacobson radical,
any idempotent over a central idempotent is central.
-/

namespace DartLean
namespace BezoutCentralLift

variable {R S : Type*} [Ring R] [Ring S] [IsDedekindFiniteMonoid S]

private theorem offDiagonal_eq_zero (hb : IsBezout R) (f : R →+* S)
    (hker : ∀ a, f a = 0 → a ∈ Ring.jacobson R) {e : R} (he : IsIdempotentElem e)
    (hc : ∀ r : R, f e * f r = f r * f e) (r : R) : e * r * (1 - e) = 0 := by
  let : IsBezout R := hb
  set x := e * r * (1 - e) with hx
  have he' : e * e = e := he.eq
  have hex : e * x = x := by rw [hx, ← mul_assoc, ← mul_assoc, he']
  have hxe : x * e = 0 := by rw [hx, mul_assoc, sub_mul, one_mul, he', sub_self, mul_zero]
  have hE : f e * f e = f e := by rw [← map_mul, he']
  obtain ⟨z, hz⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span ({e, x} : Set R))
    (Submodule.fg_span (Set.toFinite _))).principal
  have hmem {y} : y ∈ Ideal.span ({e, x} : Set R) ↔ ∃ a : R, a * z = y := by
    rw [hz]; exact Ideal.mem_span_singleton'
  obtain ⟨a, ha⟩ := hmem.mp (Ideal.subset_span (a := e) (by simp))
  obtain ⟨b, hbz⟩ := hmem.mp (Ideal.subset_span (a := x) (by simp))
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.mp (hmem.mpr ⟨1, one_mul z⟩)
  have hzE : z * e = s * e := by
    rw [← hst, add_mul, mul_assoc s, he', mul_assoc t, hxe, mul_zero, add_zero]
  have haE : a * (s * e) = e := by rw [← hzE, ← mul_assoc, ha, he']
  have hbE : b * (s * e) = 0 := by rw [← hzE, ← mul_assoc, hbz, hxe]
  let E := f e
  have hsE : f a * (f s * E) = E := by simpa [map_mul, E] using congrArg f haE
  have hbE' : f b * (f s * E) = 0 := by simpa [map_mul, E] using congrArg f hbE
  have hom : (f a * E + (1 - E)) * (f s * E + (1 - E)) = 1 := by
    have hc' : E * f s = f s * E := hc s
    calc
      _ = f a * (f s * E) + (1 - E) := by
        change E * E = E at hE
        calc
          _ = f a * (E * f s) * E +
              f a * (E - E * E) + (f s - E * f s) * E +
              (1 - E - E + E * E) := by noncomm_ring
          _ = _ := by rw [hc', hE, sub_self, mul_zero, add_zero, sub_mul, mul_assoc (f s), hE, hsE, hE]
                      noncomm_ring
      _ = 1 := by rw [hsE]; abel
  have hom' := mul_eq_one_symm hom
  have hb0 : f (e * b) = 0 := by
    simp only [map_mul]
    have hbe : E * f b = f b * E := hc b
    change E * f b = 0
    rw [hbe, ← mul_one (f b * E), ← hom', ← mul_assoc]
    have h0 : f b * E * (f s * E) = 0 := by
      rw [mul_assoc, ← mul_assoc E, hc s, mul_assoc (f s), hE, hbE']
    have h1 : f b * E * (1 - E) = 0 := by rw [mul_assoc, mul_sub, mul_one, hE, sub_self, mul_zero]
    rw [mul_add (f b * E), h0, h1, add_zero, zero_mul]
  have hx' : x = (e * b * t) * x := by
    calc
      x = e * (x * (1 - e)) := by rw [mul_sub, mul_one, hxe, sub_zero, hex]
      _ = e * (b * ((s * e + t * x) * (1 - e))) := by rw [hst, ← mul_assoc b, hbz]
      _ = (e * b * t) * x := by
        rw [add_mul, mul_assoc s, mul_sub e, mul_one, he', sub_self, mul_zero, zero_add,
          mul_assoc t, mul_sub x, mul_one, hxe, sub_zero]
        noncomm_ring
  have hj : e * b * t ∈ Ring.jacobson R := hker _ (by rw [map_mul, hb0, zero_mul])
  exact (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hj).mul_right_eq_zero.mp
    (by rw [sub_mul, one_mul, ← hx', sub_self])

/-- An idempotent with central image under a map with radical kernel into a Dedekind-finite
ring is central when the source ring is left Bézout. -/
theorem mem_center_of_image (hb : IsBezout R) (f : R →+* S)
    (hker : ∀ a, f a = 0 → a ∈ Ring.jacobson R) {e : R} (he : IsIdempotentElem e)
    (hc : f e ∈ Set.center S) : e ∈ Set.center R := by
  apply Semigroup.mem_center_iff.mpr
  intro r
  have h₁ := offDiagonal_eq_zero hb f hker he (fun r => (hc.comm (f r)).eq) r
  have h₂ := offDiagonal_eq_zero hb f hker he.one_sub
    (fun r => by rw [map_sub, map_one, sub_mul, mul_sub, one_mul, mul_one, hc.comm (f r)]) r
  rw [sub_sub_cancel] at h₂
  rw [mul_sub, mul_one, sub_eq_zero] at h₁
  rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h₂
  exact h₂.trans h₁.symm

end BezoutCentralLift
end DartLean
