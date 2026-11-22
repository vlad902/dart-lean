module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.Annihilators.LocalQuasiDuoMcCoy

@[expose] public section

universe u

namespace DartLean

/-! # `T_100681` — fully prime ∧ left quasi-duo ⟹ local

**Proof.**  Elementary; no literature source known for the rule itself (the
related fact "left distributive ⟹ quasi-duo" is Stephenson 1974 / Brungs 1976).  Let `R` be
nontrivial (DaRT's standing assumption; the zero ring is vacuously fully prime and quasi-duo but not
local), fully prime and left quasi-duo.

1. Two maximal left ideals `L₁, L₂` are two-sided (quasi-duo), so `L₁ ∩ L₂` is a proper two-sided
   ideal, hence prime.  For `a ∈ L₁ ∖ L₂`, `b ∈ L₂ ∖ L₁` every `a r b` lies in `L₁ ∩ L₂`, so
   `a ∈ L₂` or `b ∈ L₁`: impossible.  So `L₁ ⊆ L₂` or `L₂ ⊆ L₁`, and by maximality `L₁ = L₂`.
2. A nontrivial ring with a unique maximal left ideal that is two-sided is local
   (`LocalQuasiDuoMcCoy.isLocalRing_of_forall_isMaximal_eq`).
-/

variable {R : Type u} [Ring R]

namespace FullyPrimeQuasiDuo

/-- In a fully prime left quasi-duo ring any two maximal left ideals are equal. -/
theorem eq_of_isMaximal (h17 : P_17 R) (h96 : P_96.left R) {L₁ L₂ : Ideal R}
    (h₁ : L₁.IsMaximal) (h₂ : L₂.IsMaximal) : L₁ = L₂ := by
  have h96' : ∀ I : Ideal R, I.IsMaximal → ∀ x ∈ I, ∀ r : R, x * r ∈ I := h96
  set I : TwoSidedIdeal R := TwoSidedIdeal.mk' ((L₁ ⊓ L₂ : Ideal R) : Set R)
    (L₁ ⊓ L₂).zero_mem (fun hx hy => (L₁ ⊓ L₂).add_mem hx hy) (fun hx => (L₁ ⊓ L₂).neg_mem hx)
    (fun hy => (L₁ ⊓ L₂).mul_mem_left _ hy)
    (fun {x y} hx => ⟨h96' L₁ h₁ x hx.1 y, h96' L₂ h₂ x hx.2 y⟩) with hI
  have hmemI : ∀ x, x ∈ I ↔ x ∈ L₁ ∧ x ∈ L₂ := fun x => by
    rw [hI]; exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).trans Iff.rfl
  have hItop : I ≠ ⊤ := by
    intro h
    have := (hmemI 1).mp (by rw [h]; exact TwoSidedIdeal.mem_top _)
    exact h₁.ne_top ((Ideal.eq_top_iff_one _).mpr this.1)
  have hprime := (prime_quotient_iff I).mp (h17 I hItop)
  have hcomp : L₁ ≤ L₂ ∨ L₂ ≤ L₁ := by
    by_contra hcon
    simp only [not_or, IsConcreteLE.not_le_iff_exists] at hcon
    obtain ⟨⟨a, haL₁, haL₂⟩, ⟨b, hbL₂, hbL₁⟩⟩ := hcon
    have hab : ∀ r : R, a * r * b ∈ I := fun r => (hmemI _).mpr
      ⟨h96' L₁ h₁ _ (h96' L₁ h₁ a haL₁ r) b, L₂.mul_mem_left _ hbL₂⟩
    rcases hprime a b hab with h | h
    · exact haL₂ ((hmemI a).mp h).2
    · exact hbL₁ ((hmemI b).mp h).1
  rcases hcomp with h | h
  · exact h₁.eq_of_le h₂.ne_top h
  · exact (h₂.eq_of_le h₁.ne_top h).symm

/-- **T_100681, core.** A nontrivial fully prime left quasi-duo ring is local. -/
theorem isLocalRing [Nontrivial R] (h17 : P_17 R) (h96 : P_96.left R) : IsLocalRing R := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  exact LocalQuasiDuoMcCoy.isLocalRing_of_forall_isMaximal_eq M (h96 M hM)
    fun L hL => eq_of_isMaximal h17 h96 hL hM

end FullyPrimeQuasiDuo

/-- **T_100681** (matching `T_100681/LOG.yaml`, side codes `0:17 ∧ 2:96 ⟹ 0:23`): *a nontrivial fully
prime left quasi-duo ring is local.* -/
@[dart_ring_theorem]
theorem T_100681 [Nontrivial R] : P_17 R ∧ P_96.left R → P_23 R := fun ⟨h17, h96⟩ =>
  FullyPrimeQuasiDuo.isLocalRing h17 h96

/-- **T_100681, mirror** (`0:17 ∧ 3:96 ⟹ 0:23`), applied to `Rᵐᵒᵖ`. -/
theorem T_100681_right [Nontrivial R] : P_17 R ∧ P_96.right R → P_23 R := fun ⟨h17, h96⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_23).mpr
    (T_100681 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_17).mp h17, h96⟩)

end DartLean
