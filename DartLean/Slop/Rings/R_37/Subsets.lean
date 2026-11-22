module

public import DartLean.Slop.Rings.R_37.Def
public import DartLean.Ring
public import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

open Complex Cardinal

namespace DartLean

/-- **DART's `SUBSET_000001` for `RING_000037`**: the Jacobson radical is `{0}`.  If `f ≠ 0`,
pick `z₀` with `f z₀ ≠ 0`; then `1 + c f` vanishes at `z₀` for the constant `c = -(f z₀)⁻¹`, so it
is not a unit and `f ∉ J`. -/
@[dart_ring_fact]
theorem R_37_jacobson_eq : (Ring.jacobson R_37 : Set R_37) = {0} := by
  ext f
  simp only [SetLike.mem_coe, Set.mem_singleton_iff]
  constructor
  · intro hf
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left] at hf
    by_contra hne
    obtain ⟨z₀, hz₀⟩ : ∃ z, (f : ℂ → ℂ) z ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (R_37.eq_zero_iff.mpr h)
    set c : ℂ := -((f : ℂ → ℂ) z₀)⁻¹ with hc
    have hcmem : (fun _ : ℂ => c) ∈ entireSubring := differentiable_const c
    have := R_37.apply_ne_zero_of_isUnit (hf ⟨(fun _ : ℂ => c), hcmem⟩) z₀
    apply this
    change (1 : ℂ) + c * (f : ℂ → ℂ) z₀ = 0
    rw [hc, neg_mul, inv_mul_cancel₀ hz₀]
    ring
  · rintro rfl
    exact Submodule.zero_mem _

/-- **DART's `SUBSET_000003`**: the nilpotents of `RING_000037` are `{0}`. -/
@[dart_ring_fact]
theorem R_37_nilpotents_eq : nilpotents R_37 = {0} := by
  ext f
  simp [nilpotents, isNilpotent_iff_eq_zero]

/-- **DART's `SUBSET_000009`**: the zero divisors of `RING_000037` are `{0}`. -/
@[dart_ring_fact]
theorem R_37_zeroDivisors_eq : zeroDivisors R_37 = {0} := by
  ext f
  simp [zeroDivisors, mem_nonZeroDivisors_iff_ne_zero]

/-- **DART's `SUBSET_000004`**: the idempotents of `RING_000037` are `{0, 1}`. -/
@[dart_ring_fact]
theorem R_37_idempotents_eq : idempotents R_37 = {0, 1} := by
  ext f
  simp [idempotents, IsIdempotentElem.iff_eq_zero_or_one]

@[dart_ring_fact]
theorem R_37_units_eq : units R_37 = {f | ∀ z, f.val z ≠ 0} := by
  ext f
  constructor
  · intro hf z
    have : IsUnit (f.val z) := (hf : IsUnit f).map
      ((Pi.evalRingHom (fun _ : ℂ => ℂ) z).comp (Subring.subtype entireSubring))
    exact this.ne_zero
  · intro h
    refine IsUnit.of_mul_eq_one (⟨fun z => (f.val z)⁻¹, ?_⟩ : R_37) (Subtype.ext (funext fun z => ?_))
    · exact fun z => (f.property z).inv (h z)
    · change f.val z * (f.val z)⁻¹ = 1
      exact mul_inv_cancel₀ (h z)

end DartLean
