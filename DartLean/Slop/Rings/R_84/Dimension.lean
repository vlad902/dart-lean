module

public import DartLean.Slop.Rings.R_84.Def
public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.Topology.MetricSpace.CantorScheme -- shake: keep
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.ENatToNat

@[expose] public section

open Cardinal Filter Topology CantorScheme

namespace DartLean

/-- `ℤ_[2]` has cardinality the continuum: it embeds into `ℚ_[2]` (itself of cardinality `𝔠`,
being a quotient of Cauchy sequences valued in `ℚ`, hence of size at most `𝔠`, and a complete
nontrivially normed field, hence of size at least `𝔠`), giving the upper bound; the lower bound
comes from embedding the Cantor space `ℕ → Bool` via the perfect-set argument (`x ↦ x + 2 ^ n`
accumulates at every point since `‖(2 : ℤ_[2])‖ < 1`). -/
@[dart_ring_fact]
theorem R_84_card_eq : Cardinal.mk R_84 = Cardinal.continuum := by
  dsimp [R_84]
  apply le_antisymm
  · have h85 : Cardinal.mk (Padic 2) = Cardinal.continuum := by
      apply le_antisymm
      · calc Cardinal.mk (Padic 2) ≤ Cardinal.mk (PadicSeq 2) := Cardinal.mk_quotient_le
          _ ≤ Cardinal.mk (ℕ → ℚ) := Cardinal.mk_subtype_le _
          _ = Cardinal.continuum := by
              rw [Cardinal.mk_arrow]
              simp [Cardinal.aleph0_power_aleph0]
      · exact continuum_le_cardinal_of_nontriviallyNormedField (Padic 2)
    calc Cardinal.mk (PadicInt 2) ≤ Cardinal.mk (Padic 2) :=
          Cardinal.mk_le_of_injective (fun _ _ h => PadicInt.ext h)
      _ = Cardinal.continuum := h85
  · suffices ∃ f : (ℕ → Bool) → PadicInt 2, Function.Injective f by
      obtain ⟨f, hf⟩ := this
      simpa using Cardinal.mk_le_of_injective hf
    have hpre : Preperfect (Set.univ : Set (PadicInt 2)) := by
      rw [preperfect_iff_nhds]
      intro x _ U hU
      have hc : ‖(2 : PadicInt 2)‖ < 1 := by
        rw [show (2 : PadicInt 2) = ((2 : ℕ) : PadicInt 2) by norm_num, PadicInt.norm_p]
        norm_num
      have A : Tendsto (fun n => x + (2 : PadicInt 2) ^ n) atTop (𝓝 (x + 0)) :=
        tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc)
      rw [add_zero] at A
      have B : ∀ᶠ n in atTop, x + (2 : PadicInt 2) ^ n ∈ U := A.eventually_mem hU
      rcases B.exists with ⟨n, hn⟩
      refine ⟨x + (2 : PadicInt 2) ^ n, by simpa using hn, ?_⟩
      simp only [ne_eq, add_ne_left]
      exact pow_ne_zero n (by norm_num)
    have hC : Perfect (Set.univ : Set (PadicInt 2)) := ⟨isClosed_univ, hpre⟩
    obtain ⟨f, -, -, hf⟩ := hC.exists_nat_bool_injection Set.univ_nonempty
    exact ⟨f, hf⟩

@[dart_ring_fact]
theorem R_84_krullDim_eq : ringClassicalKrullDim R_84 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  dsimp [R_84]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one _ (IsDiscreteValuationRing.not_isField _)

/-! # `DIM_000005` (weak global dimension) for `RING_000084`

`R_84` is a principal ideal domain that is not a field, so every ideal is projective
(`projective_ideal_of_isPrincipalIdealRing`) and it is not semisimple; hence its weak global
dimension is `1`.
-/

end DartLean
