module

public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.Socle.VRing
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.RingProperties.P_3.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100197` — a prime right Goldie right V-ring is simple

**Citation** (`T_100197/CITE.yaml`): J. Cozzens and C. Faith, *Simple Noetherian Rings*,
Cambridge Tracts in Math. 69 (1975), Proposition 5.17, p. 90 (with Lemma 5.15).

**Statement vs entry.**  Same as the entry, with `Nontrivial R` added (DaRT assumes nontrivial
rings; the zero ring is vacuously prime, Goldie and V but not simple).

Proof (left-handed, `P_3_of_prime_of_goldie_of_vRing`): a nonzero two-sided ideal `I` of a prime
ring is an essential left ideal (`isEssential_of_prime`); a prime ring is semiprime, so left
Goldie gives a regular element `c ∈ I` (Goldie, `exists_mem_nonZeroDivisors_of_isEssential`);
in a left V-ring `I = I²` elementwise gives `c = u c` with `u ∈ I`, and left regularity of `c`
forces `u = 1` (Michler–Villamayor, `one_mem_of_leftRegular_of_vRing`).  So `I = R`. -/

variable {R : Type u} [Ring R]

open Goldie

/-- Left-handed core of **T_100197**: a prime left Goldie left V-ring is simple. -/
theorem P_3_of_prime_of_goldie_of_vRing [Nontrivial R] (h9 : P_9 R) (h86 : P_86.left R)
    (h75 : P_75.left R) : P_3 R := by
  have hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0 := h9
  have hsemi := semiprime_of_prime hprime
  have hns : IsLeftNonsingular R := isLeftNonsingular_of_semiprime hsemi h86.2
  have hdim : HasFiniteUniformDimension R R := h86.1
  change IsSimpleRing R
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  have hIr : ∀ a ∈ I.asIdeal, ∀ r : R, a * r ∈ I.asIdeal := fun a ha r => by
    rw [TwoSidedIdeal.mem_asIdeal] at ha ⊢
    exact I.mul_mem_right _ _ ha
  have hne : I.asIdeal ≠ ⊥ := by
    intro h
    refine hI (TwoSidedIdeal.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
    · have : x ∈ I.asIdeal := (TwoSidedIdeal.mem_asIdeal).mpr hx
      rw [h, Submodule.mem_bot] at this
      rw [this]; exact TwoSidedIdeal.zero_mem _
    · rw [TwoSidedIdeal.mem_bot] at hx
      rw [hx]; exact I.zero_mem
  obtain ⟨c, hcI, hc⟩ := exists_mem_nonZeroDivisors_of_isEssential hsemi hns hdim
    (isEssential_of_prime hprime hIr hne)
  have h1 := one_mem_of_leftRegular_of_vRing h75 hIr hcI fun x hx =>
    (mem_nonZeroDivisors_iff.mp hc).2 x hx
  rw [← TwoSidedIdeal.one_mem_iff]
  exact (TwoSidedIdeal.mem_asIdeal).mp h1

/-- **T_100197**: a prime right Goldie right V-ring is simple. -/
@[dart_ring_theorem]
theorem T_100197 [Nontrivial R] (h : P_9 R ∧ P_86.right R ∧ P_75.right R) : P_3 R :=
  (SymmetricRingProperty.symmetric_iff R P_3).mpr
    (P_3_of_prime_of_goldie_of_vRing (R := Rᵐᵒᵖ) (P_9.symmetric h.1) h.2.1 h.2.2)

end DartLean
