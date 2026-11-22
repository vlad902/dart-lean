module

public import DartLean.Slop.Rings.R_57.Def
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.SetTheory.Cardinal.Continuum
public import DartLean.Slop.Dimension.BooleanIdempotentsGlobalDim

@[expose] public section

/-!
# Dimensions of `R_57 = ∏_ℕ 𝔽₂`

Cardinality, Krull dimension, composition length and global dimension.
-/

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_57_card_eq : Cardinal.mk R_57 = 𝔠 := by
  dsimp [R_57]
  rw [Cardinal.mk_arrow]
  simp [Cardinal.two_power_aleph0]

@[dart_ring_fact]
theorem R_57_krullDim_eq : ringClassicalKrullDim R_57 = 0 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  have hmax : ∀ P : Ideal R_57, P.IsPrime → P.IsMaximal := by
    intro P hP
    apply Ideal.Quotient.maximal_of_isField
    have : IsDomain (R_57 ⧸ P) := Ideal.Quotient.isDomain P
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
    intro a ha
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hidem : Ideal.Quotient.mk P x * Ideal.Quotient.mk P x = Ideal.Quotient.mk P x := by
      rw [← map_mul]; congr 1; exact R_57_sq x
    have h01 : Ideal.Quotient.mk P x = 0 ∨ Ideal.Quotient.mk P x = 1 := by
      rcases mul_eq_zero.mp (show Ideal.Quotient.mk P x * (Ideal.Quotient.mk P x - 1) = 0 by
        rw [mul_sub, hidem, mul_one, sub_self]) with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases h01 with h | h
    · exact absurd h ha
    · exact ⟨1, by rw [h, mul_one]⟩
  have : Ring.KrullDimLE 0 R_57 := Ring.KrullDimLE.mk₀ hmax
  exact ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance

/-- DART's `DIM_000002` (composition length) for `RING_000057` (`∏_{i ∈ ℕ} 𝔽₂`): `∞`.  The ideals
of sequences supported in `[0, n)` form a strictly increasing chain, so `R_57` is not Noetherian,
hence not Artinian. -/
@[dart_ring_fact]
theorem R_57_length_eq : Module.length R_57 R_57 = ⊤ :=
  length_self_eq_top_of_piSingle (R := R_57) (D := ZMod 2) (RingHom.id (ℕ → ZMod 2))
    (fun n => Pi.single n 1) (fun _ => rfl)

/-- DART's `DIM_000002` (composition length) for `RING_000057`, **right** value: `∞`.
`R_57` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_57_length_op_eq : Module.length R_57ᵐᵒᵖ R_57ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_57]; exact R_57_length_eq

section

/-! ## `RING_000057` (`∏_ℕ 𝔽₂`): global dimension `≥ 2` on both sides

ZFC lower bound (`two_le_globalDimension_pi`): the coordinate indicators `1_S` form a `Set ℕ`-indexed
Boolean family of idempotents, so by B. L. Osofsky, *Homological dimension and cardinality*, Trans.
Amer. Math. Soc. 151 (1970) 641–649, Theorem A at `ℵ₁` (Osofsky's ultrafilter ideal,
`BooleanIdempotents.not_projective`) some left ideal is not projective.  The exact value is `n + 1`
when `2^ℵ₀ = ℵₙ` (op. cit. §3.3), so it is independent of ZFC. -/

/-- **`2 ≤ l.gl.dim R_57`** (ZFC lower bound; the exact value depends on the continuum). -/
theorem two_le_globalDimension_R_57 : (2 : WithBot ℕ∞) ≤ globalDimension.{0} R_57 :=
  two_le_globalDimension_pi (ZMod 2)

/-- **`2 ≤ r.gl.dim R_57`** (ZFC lower bound; the exact value depends on the continuum). -/
theorem two_le_globalDimension_R_57_op : (2 : WithBot ℕ∞) ≤ globalDimension.{0} R_57ᵐᵒᵖ :=
  two_le_globalDimension_pi_op (ZMod 2)

end

end DartLean
