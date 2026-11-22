module

public import DartLean.Slop.Rings.R_36.Def
public import DartLean.Ring
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.RingTheory.Jacobson.Radical

@[expose] public section

open Cardinal Polynomial

namespace DartLean

/-- Every maximal ideal of the form `ker (eval a)` avoids a given nonzero element for a suitable
`a ≠ 0`, so the Jacobson radical of `ℤ + xℚ[x]` is zero. -/
@[dart_ring_fact]
theorem R_36_jacobson_eq : Ring.jacobson R_36 = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hf0
  have hfp : (f : Polynomial ℚ) ≠ 0 := fun h ↦ hf0 (Subtype.ext h)
  obtain ⟨a, ha⟩ : ∃ a : ℚ, Polynomial.eval a ((f : Polynomial ℚ) * X) ≠ 0 := by
    by_contra h
    push Not at h
    exact mul_ne_zero hfp Polynomial.X_ne_zero
      (Polynomial.zero_of_eval_zero ((f : Polynomial ℚ) * X) h)
  rw [Polynomial.eval_mul, Polynomial.eval_X] at ha
  have ha0 : a ≠ 0 := fun h ↦ ha (by simp [h])
  have hfa : Polynomial.eval a (f : Polynomial ℚ) ≠ 0 := fun h ↦ ha (by simp [h])
  have hmax : (RingHom.ker (evalHom_36 a)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (evalHom_36_surjective ha0)
  have hle := Ring.jacobson_le_of_isMaximal (R := R_36) (RingHom.ker (evalHom_36 a)) hf
  exact hfa (by simpa [evalHom_36, RingHom.mem_ker] using hle)

@[dart_ring_fact]
theorem R_36_zeroDivisors_eq : zeroDivisors R_36 = {0} := by
  dsimp [zeroDivisors]; ext x; simp

@[dart_ring_fact]
theorem R_36_idempotents_eq : idempotents R_36 = {0, 1} := by
  dsimp [idempotents]; ext x; simp

@[dart_ring_fact]
theorem R_36_nilpotents_eq : nilpotents R_36 = {0} := by
  dsimp [nilpotents]; ext x; simp

@[dart_ring_fact]
theorem R_36_units_eq : units R_36 = {1, -1} := by
  ext p
  constructor
  · intro hp
    have hp' : IsUnit p := hp
    obtain ⟨u, rfl⟩ := hp'
    have hu : IsUnit (u.val : R_36).val := (u.isUnit).map (Subring.subtype R_36)
    have hv : IsUnit (((u⁻¹ : R_36ˣ) : R_36)).val := ((u⁻¹).isUnit).map (Subring.subtype R_36)
    obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hu
    obtain ⟨s, -, hs⟩ := Polynomial.isUnit_iff.mp hv
    obtain ⟨n, hn⟩ := (u.val : R_36).property
    obtain ⟨m, hm⟩ := ((u⁻¹ : R_36ˣ) : R_36).property
    have hrn : r = (n : ℚ) := by rw [← hr] at hn; simpa using hn
    have hsm : s = (m : ℚ) := by rw [← hs] at hm; simpa using hm
    have hmul : (u.val : R_36).val * ((u⁻¹ : R_36ˣ) : R_36).val = 1 := by
      exact congrArg Subtype.val u.mul_inv
    rw [← hr, ← hs] at hmul
    have h1 : r * s = 1 :=
      Polynomial.C_injective (by rw [Polynomial.C_mul, map_one]; exact hmul)
    rw [hrn, hsm] at h1
    have h2 : n * m = 1 := by exact_mod_cast h1
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with h | h
    · left
      refine Subtype.ext ?_
      rw [← hr, hrn, h]; simp
    · right
      refine Subtype.ext ?_
      rw [← hr, hrn, h]; simp
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg

end DartLean
