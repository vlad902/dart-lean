module

public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

/-! # FI-injectivity as a factorization property

In a left FI-injective ring, a linear map `q : M → R` with finitely generated image that vanishes
on the kernel of `p : M → R` is `p` followed by a right multiplication. -/

namespace DartLean.FIInjective

universe u v

variable {R : Type u} [Ring R]

theorem exists_mul_eq_of_ker_le (h : P_108.left R) {M : Type v} [AddCommGroup M] [Module R M]
    (p q : M →ₗ[R] R) (hker : ∀ m, p m = 0 → q m = 0) (hfg : (LinearMap.range q).FG) :
    ∃ c : R, ∀ m, q m = p m * c := by
  have hle : LinearMap.ker p ≤ LinearMap.ker q := hker
  let f : LinearMap.range p →ₗ[R] R :=
    (LinearMap.ker p).liftQ q hle ∘ₗ p.quotKerEquivRange.symm.toLinearMap
  have hf (m : M) : f ⟨p m, LinearMap.mem_range_self p m⟩ = q m := by
    have h : p.quotKerEquivRange.symm ⟨p m, LinearMap.mem_range_self p m⟩ =
        Submodule.Quotient.mk m := p.quotKerEquivRange.symm_apply_eq.mpr rfl
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h, Submodule.liftQ_apply]
  have hr : LinearMap.range f = LinearMap.range q := by
    ext z
    constructor
    · rintro ⟨⟨_, m, rfl⟩, rfl⟩
      exact ⟨m, (hf m).symm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨_, hf m⟩
  obtain ⟨c, hc⟩ := (extends_iff_exists_mul f).mp (h _ f (hr ▸ hfg))
  exact ⟨c, fun m => (hf m).symm.trans (hc _ _)⟩

/-- If `ru ∈ X` implies `rv = 0`, then some `c` has `Xc = 0` and `uc = v`. -/
theorem exists_mul_eq_and_mul_eq_zero (h : P_108.left R) {X : Ideal R} {u v : R}
    (huv : ∀ r : R, r * u ∈ X → r * v = 0) : ∃ c : R, (∀ x ∈ X, x * c = 0) ∧ u * c = v := by
  obtain ⟨c, hc⟩ := exists_mul_eq_of_ker_le h
    (X.subtype.coprod (LinearMap.mulRight R u)) (LinearMap.mulRight R v ∘ₗ LinearMap.snd R X R)
    (by
      rintro ⟨x, r⟩ hm
      have hm : (x : R) + r * u = 0 := by simpa using hm
      exact huv r (by rw [eq_neg_of_add_eq_zero_right hm]; exact X.neg_mem x.property))
    (by
      rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr LinearMap.snd_surjective]
      exact (Module.Finite.fg_top).map _)
  exact ⟨c, fun x hx => by simpa using (hc (⟨x, hx⟩, 0)).symm, by simpa using (hc (0, 1)).symm⟩

end DartLean.FIInjective
