module

public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Rings.R_192.Properties
public import DartLean.Slop.Rings.R_192.Krull
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.MonoidAlgebra.Cardinal

@[expose] public section

namespace DartLean

/-- **`#R_192 = 𝔠`** (DART `DIM_000003`): the Magnus algebra embeds in `∏ₙ ℚ⟨X,Y⟩/Iⁿ`, a
countable product of countable rings, and contains the one-variable power series `ℕ → ℚ`. -/
@[dart_ring_fact]
theorem R_192_card_eq : Cardinal.mk R_192 = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · have hc : ∀ n : ℕ, Countable (R_192Quot n) := fun n =>
      haveI : Countable R_192Free :=
        haveI : Countable (FreeMonoid (Fin 2)) := Function.Injective.countable (f := FreeMonoid.toList) (fun _ _ => FreeMonoid.ext)
        inferInstanceAs (Countable (MonoidAlgebra ℚ (FreeMonoid (Fin 2))))
      (Ideal.Quotient.mk_surjective (I := R_192I ^ n)).countable
    refine (Cardinal.mk_le_of_injective
      (f := fun x : R_192 => (x : R_192Sub).val) Subtype.val_injective).trans ?_
    exact mk_pi_le_continuum (fun n : ℕ => R_192Quot n)
      (fun n => (Cardinal.mk_le_aleph0 (α := R_192Quot n)).trans Cardinal.aleph0_le_continuum)
  · have h : Cardinal.mk (ℕ → ℚ) = Cardinal.continuum :=
      mk_arrow_eq_continuum (by simpa using Cardinal.aleph0_le_continuum)
    rw [← h]
    exact Cardinal.mk_le_of_injective R_192.series_injective

open R192Krull in
/-- **`DIM_000001` for `RING_000192`: the Magnus algebra `ℚ⟪X, Y⟫` has infinite classical Krull
dimension**, via the strictly descending chain of completely prime ideals `P₁ ⊋ P₂ ⊋ P₄ ⊋ ⋯`
(`DartLean/Slop/Rings/R_192/Krull.lean`). -/
@[dart_ring_fact]
theorem R_192_krullDim_eq : ringClassicalKrullDim R_192 = ⊤ := by
  let f : ℕ → {P : TwoSidedIdeal R_192 // IsPrimeIdeal P} := fun k => ⟨P (2 ^ k), P_isPrime _⟩
  have hf : StrictAnti f := strictAnti_nat_of_succ_lt fun k => by
    change P (2 ^ (k + 1)) < P (2 ^ k)
    rw [pow_succ, mul_comm]
    exact P_lt _ (by positivity)
  rw [ringClassicalKrullDim, Order.krullDim_eq_top_iff]
  exact ⟨fun n => ⟨⟨n, fun i => f (n - i), fun i => hf (by
    have := i.isLt; simp only [Fin.val_castSucc, Fin.val_succ]; omega)⟩, rfl⟩⟩

@[dart_ring_fact]
theorem R_192_krullDim_op_eq : ringClassicalKrullDim R_192ᵐᵒᵖ = ⊤ := by
  rw [ringClassicalKrullDim_op]
  exact R_192_krullDim_eq

end DartLean
