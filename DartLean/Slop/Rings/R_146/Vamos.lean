module

public import DartLean.Slop.Valuation.KaplanskyAlgClosed
public import DartLean.Slop.Rings.R_178.Def
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.Data.Rat.Encodable

@[expose] public section

/-!
# `RING_000146`: Vámos's Theorem A for `F = AlgebraicClosure 𝔽₂((t))`

`R_146.Param` (`DartLean/Slop/Rings/R_146/Def.lean`) asks for two maximal (linearly compact)
valuation subrings `V₁, V₂` of `F = AlgebraicClosure 𝔽₂((t))` with `V₁ + V₂ = F`.  That is
Vámos's Theorem A (P. Vámos, *Multiply maximally complete fields*, J. London Math. Soc. (2)
**12** (1975), 103–111), which Facchini cites for the existence of the pair.

This file proves it.  Writing `K = 𝔽₂ᵃˡᵍ((ℚ))` for the Hahn-series field over the algebraic
closure of `𝔽₂` with value group `ℚ`:

| step | where |
|---|---|
| `K`'s valuation subring `Ov ℚ 𝔽₂ᵃˡᵍ` is a **maximal** valuation ring | `HahnMaximal.isMaximalValuationRing` (Krull/Kaplansky) |
| it is **archimedean** (rank one) | `HahnIndep.Ov_isArchimedean` |
| **`K` is algebraically closed** | `KaplanskyAlgClosed.isAlgClosed_hahnSeries_rat` |
| a **second, independent** maximal valuation subring exists, and `V₁ + V₂ = K` | `IndepVal.exists_pair_of_isAlgClosed` |
| `#K = 𝔠 = #F` and `char = 2`, so `K ≃+* F` (Steinitz) | here (`card_K`, `card_F₂tbar`, `ringEquiv`) |

The third row is Kaplansky's theorem that a maximally complete field with divisible value group
and algebraically closed residue field is algebraically closed.  `RING_000146` needs it in
characteristic `2`, where the Newton-polygon induction of `HahnAlgClosed.isAlgClosed_hahnSeries`
breaks down at the Artin–Schreier extensions; `DartLean/Slop/Valuation/KaplanskyAlgClosed.lean` proves the
characteristic-free statement instead.
-/
noncomputable section

open Cardinal

namespace DartLean

namespace Vamos

/-- `𝔽₂ᵃˡᵍ`, the algebraic closure of the two-element field: the residue field. -/
abbrev k₂ : Type := AlgebraicClosure (ZMod 2)

instance : CharP k₂ 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) k₂).injective 2

/-- `K = 𝔽₂ᵃˡᵍ((ℚ))`, the Hahn-series field with divisible value group `ℚ` and algebraically
closed residue field `𝔽₂ᵃˡᵍ`.  Its valuation subring is maximal (Krull/Kaplansky) and
archimedean. -/
abbrev K : Type := HahnSeries ℚ k₂

instance : CharP K 2 := charP_of_injective_algebraMap (algebraMap k₂ K).injective 2

/-! ### Cardinalities -/

/-- `𝔽₂ᵃˡᵍ` is countable: it is algebraic over the finite field `𝔽₂`, and infinite. -/
theorem card_k₂ : #k₂ = ℵ₀ := by
  refine le_antisymm ?_ (Cardinal.infinite_iff.mp inferInstance)
  refine (Algebra.IsAlgebraic.cardinalMk_le_max (ZMod 2) k₂).trans ?_
  exact max_le (le_of_lt (Cardinal.lt_aleph0_of_finite _)) le_rfl

/-- `#𝔽₂ᵃˡᵍ((ℚ)) = 𝔠`: a Hahn series is determined by its coefficient function `ℚ → 𝔽₂ᵃˡᵍ`, of
cardinality `ℵ₀ ^ ℵ₀ = 𝔠`; conversely power series over `𝔽₂` already embed `ℕ → 𝔽₂`. -/
theorem card_K : #K = 𝔠 := by
  refine le_antisymm ?_ ?_
  · refine (Cardinal.mk_le_of_injective (HahnSeries.coeff_injective (Γ := ℚ) (R := k₂))).trans ?_
    rw [Cardinal.mk_arrow]
    simp [card_k₂, Cardinal.aleph0_power_aleph0]
  · have hinj : Function.Injective (fun f : ℕ → ZMod 2 =>
        HahnSeries.ofPowerSeries ℚ k₂ (PowerSeries.mk fun n => algebraMap (ZMod 2) k₂ (f n))) := by
      intro f g h
      have h2 := HahnSeries.ofPowerSeries_injective (Γ := ℚ) (R := k₂) h
      funext n
      have h3 := congrArg (PowerSeries.coeff n) h2
      simp only [PowerSeries.coeff_mk] at h3
      exact (algebraMap (ZMod 2) k₂).injective h3
    have h1 : #(ℕ → ZMod 2) ≤ #K := Cardinal.mk_le_of_injective hinj
    have h2 : #(ℕ → ZMod 2) = 𝔠 := by rw [Cardinal.mk_arrow]; simp
    rwa [h2] at h1

/-- `#F₂tbar = 𝔠`: it is algebraic over `𝔽₂((t))`, whose cardinality is `𝔠`. -/
theorem card_F₂tbar : #F₂tbar = 𝔠 := by
  refine le_antisymm ?_ F₂tbar_card_ge
  have h1 : #F₂tbar ≤ max #F₂t ℵ₀ :=
    Algebra.IsAlgebraic.cardinalMk_le_max F₂t (AlgebraicClosure F₂t)
  refine h1.trans (max_le ?_ Cardinal.aleph0_le_continuum)
  refine (Cardinal.mk_le_of_injective (HahnSeries.coeff_injective (Γ := ℤ) (R := ZMod 2))).trans ?_
  rw [Cardinal.mk_arrow]
  simp

/-! ### The Steinitz isomorphism -/

/-- **Steinitz**: `K = 𝔽₂ᵃˡᵍ((ℚ))` *is* `F = F₂tbar`, since both are algebraically closed of
characteristic `2` and cardinality `𝔠`. -/
theorem nonempty_ringEquiv : Nonempty (K ≃+* F₂tbar) := by
  refine IsAlgClosed.ringEquiv_of_equiv_of_char_eq 2 ?_ ?_
  · rw [card_K]; exact Cardinal.aleph0_lt_continuum
  · exact Cardinal.eq.mp (by rw [card_K, card_F₂tbar])

/-! ### Vámos's Theorem A for `F` -/

/-- **Vámos's Theorem A for `F = AlgebraicClosure 𝔽₂((t))`**: `F` carries two maximal (linearly
compact) valuation subrings, both proper, whose sum is `F`, i.e. two *independent* nontrivial
maximal valuations.

Transport along the Steinitz isomorphism `𝔽₂ᵃˡᵍ((ℚ)) ≃+* F` of the pair built on the Hahn field:
`V₁ = Ov ℚ 𝔽₂ᵃˡᵍ`, maximal by Krull/Kaplansky and archimedean, and `V₂ = σ(V₁)` for a
transcendence automorphism `σ` moving `t` off `V₁`. -/
theorem exists_pair : ∃ V₁ V₂ : ValuationSubring F₂tbar, Torch.IsMaximalValuationRing V₁ ∧
    Torch.IsMaximalValuationRing V₂ ∧ V₁ ≠ ⊤ ∧ V₂ ≠ ⊤ ∧
    ∀ x : F₂tbar, ∃ a ∈ V₁, ∃ b ∈ V₂, x = a + b := by
  obtain ⟨ψ⟩ := nonempty_ringEquiv
  exact IndepVal.exists_pair_mapEquiv ψ
    (HahnIndep.exists_pair_of_isAlgClosed (Γ := ℚ) (k := k₂) (γ := 1) one_pos)

end Vamos

end DartLean
