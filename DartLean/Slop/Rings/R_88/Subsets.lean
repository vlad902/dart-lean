module

public import DartLean.Slop.Rings.R_88.Def
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import DartLean.Ring
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.RingTheory.Jacobson.Radical

@[expose] public section

open Cardinal

namespace DartLean

/-- The jacobson radical of `ℝ[x₁,x₂,…]` is `0`: given nonzero `f`, since `ℝ` is an infinite
domain, `MvPolynomial.funext` gives a point `x : ℕ → ℝ` where `f` doesn't vanish, and the
(surjective) evaluation-at-`x` ring hom has a maximal kernel avoiding `f`. This is a more
elementary argument than going through `IsJacobsonRing` (which isn't established for `R_88` here,
see `P_125/Def.lean`'s comment on `not-yet-available` infinite-variable Nullstellensatz). -/
@[dart_ring_fact]
theorem R_88_jacobson_eq : Ring.jacobson R_88 = ⊥ := by
  dsimp [R_88]
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hf0
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, MvPolynomial.eval x f ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 (MvPolynomial.funext (p := f) (q := 0) (fun y => by simp [h y]))
  have hsurj : Function.Surjective (MvPolynomial.eval (R := ℝ) (σ := ℕ) x) :=
    fun r => ⟨MvPolynomial.C r, by simp⟩
  have hmax : (RingHom.ker (MvPolynomial.eval (R := ℝ) (σ := ℕ) x)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ hsurj
  have hle := Ring.jacobson_le_of_isMaximal (R := MvPolynomial ℕ ℝ)
    (RingHom.ker (MvPolynomial.eval (R := ℝ) (σ := ℕ) x)) hf
  exact hx (by simpa [RingHom.mem_ker] using hle)

@[dart_ring_fact]
theorem R_88_zeroDivisors_eq : zeroDivisors R_88 = {0} := by
  dsimp [R_88, zeroDivisors]; ext x; simp

@[dart_ring_fact]
theorem R_88_idempotents_eq : idempotents R_88 = {0, 1} := by
  dsimp [R_88, idempotents]; ext x; simp

@[dart_ring_fact]
theorem R_88_nilpotents_eq : nilpotents R_88 = {0} := by
  dsimp [R_88, nilpotents]; ext x; simp

@[dart_ring_fact]
theorem R_88_units_eq : units R_88 = {f | ∃ c : ℝ, c ≠ 0 ∧ f = MvPolynomial.C c} := by
  ext f
  change IsUnit (f : MvPolynomial ℕ ℝ) ↔ _
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  simp only [isUnit_iff_ne_zero, ne_eq]
  exact Iff.rfl

end DartLean
