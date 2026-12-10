module

public import DartLean.Slop.Injectivity.InjectiveEndQuotient
public import DartLean.Slop.RingTheorems.T_100618.FISemiregularUnitRegular

@[expose] public section

/-! # Countable orthogonal lifts of injective endomorphisms -/

namespace DartLean.InjectiveEndQuotient

universe u

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]

local notation "A" => Module.End R E
local notation "Δ" => QCNonIBN.singularIdeal R E
local notation "B" => (A ⧸ Δ)
local notation "π" => Ideal.Quotient.mk Δ

/-- Countable orthogonal idempotents in the endomorphism quotient of an injective module
lift to countable orthogonal idempotents in the endomorphism ring. -/
theorem exists_orthogonal_lift (hE : Module.Injective R E) {p : ℕ → B}
    (hp : OrthogonalIdempotents p) :
    ∃ P : ℕ → A, OrthogonalIdempotents P ∧ ∀ i, π (P i) = p i := by
  let e := Ideal.quotEquivOfEq (singular_eq_jacobson hE)
  have hlift : P50.LiftRad A := by
    intro x hx
    have hx' : IsIdempotentElem (π x) := by
      change π x * π x = π x
      exact e.injective (by simpa [e] using hx.eq)
    obtain ⟨y, hy, hyx⟩ := lift_idempotent hE x hx'
    exact ⟨y, hy, by simpa [e] using congrArg e hyx⟩
  let q : ℕ → A ⧸ Ring.jacobson A := e ∘ p
  have hqidem : ∀ i, IsIdempotentElem (q i) := fun i => (hp.idem i).map e
  have hqortho : ∀ i j, i ≠ j → q i * q j = 0 := by
    intro i j hij
    change e (p i) * e (p j) = 0
    rw [← map_mul, hp.ortho hij, map_zero]
  let P := FISemiregular.liftFam hlift hqidem hqortho
  exact ⟨P, ⟨fun i => (FISemiregular.liftFam_spec hlift hqidem hqortho i).1,
      fun i j hij => FISemiregular.liftFam_orth hlift hqidem hqortho hij⟩,
    fun i => e.injective (by simpa [e, q, P] using
      (FISemiregular.liftFam_spec hlift hqidem hqortho i).2.2.2)⟩

end DartLean.InjectiveEndQuotient
