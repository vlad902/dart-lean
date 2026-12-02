module

public import DartLean.Slop.FPF.CommFPFQuotientInjective
public import Mathlib.RingTheory.LocalRing.Basic

@[expose] public section

/-! # Divisibility of faithful pairs in commutative local FPF rings -/

namespace DartLean

/-- In a commutative local FPF ring, if `(a, b)` is faithful then `a ∣ b` or `b ∣ a`. -/
theorem dvd_or_dvd_of_faithful_pair {A : Type*} [CommRing A] [IsLocalRing A] (h79 : P_79.left A) {a b : A}
    (hf : ∀ r : A, r * a = 0 → r * b = 0 → r = 0) : a ∣ b ∨ b ∣ a := by
  obtain ⟨φ, ψ, h⟩ := CommFPFQuotientInjective.exists_pair_eq_one h79 a b
    (fun r ha hb => hf r (by simpa using ha) (by simpa using hb))
  have ha : a ∈ Submodule.span A {a, b} := Submodule.subset_span (by simp)
  have hb : b ∈ Submodule.span A {a, b} := Submodule.subset_span (by simp)
  have key : ∀ χ : Submodule.span A {a, b} →ₗ[A] A,
      b * χ ⟨a, ha⟩ = a * χ ⟨b, hb⟩ := by
    intro χ
    rw [← smul_eq_mul, ← χ.map_smul, ← smul_eq_mul a, ← χ.map_smul]
    congr 1
    ext
    simp [mul_comm]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one h with hu | hu
  · obtain ⟨v, hv⟩ := hu.exists_left_inv
    exact Or.inl ⟨v * φ ⟨b, hb⟩, by linear_combination (-b) * hv + v * key φ⟩
  · obtain ⟨v, hv⟩ := hu.exists_left_inv
    exact Or.inr ⟨v * ψ ⟨a, ha⟩, by linear_combination (-a) * hv - v * key ψ⟩

end DartLean
