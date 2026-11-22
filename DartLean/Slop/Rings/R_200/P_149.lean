module

public import DartLean.Slop.Rings.R_200.Def
public import DartLean.RingProperties.P_149.Def
public import Mathlib.RingTheory.HahnSeries.PowerSeries

@[expose] public noncomputable section

/-! # `RING_000200` is uncountable

`−p₁ > 0` in Makar-Limanov's order, so `n ↦ n·(−p₁)` is an order embedding `ℕ ↪o G_{1,1}`, and
pushing a power series forward along it gives an element of `A_{1,1}`.  The `0/1` power series
indexed by subsets of `ℕ` give `2^ℵ₀` distinct elements (Cantor). -/

namespace DartLean

namespace R_200

open HahnSeries

variable {F : Type*} [Field F]

/-- `n ↦ n • (−p₁)`, strictly monotone since `p₁ < 0`. -/
def negP₁Emb : ℕ ↪o Γ :=
  OrderEmbedding.ofStrictMono (fun n : ℕ => n • (-gen 0)) fun _ _ h =>
    nsmul_lt_nsmul_left (neg_pos.2 (gen_neg 0)) h

/-- The series `∑_{n ∈ s} (−p₁)ⁿ` of `A_{1,1}`. -/
def setSeries (s : Set ℕ) : F⟦Γ⟧ := by
  classical
  exact embDomain negP₁Emb
    (toPowerSeries.symm (PowerSeries.mk fun n => if n ∈ s then (1 : F) else 0))

theorem setSeries_mem (s : Set ℕ) : setSeries (F := F) s ∈ Asub F := by
  refine mem_Asub_of (m := 1) one_ne_zero fun g hg => ?_
  by_cases hr : g ∈ Set.range (negP₁Emb : ℕ ↪o Γ)
  · obtain ⟨n, rfl⟩ := hr
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.neg_mem _ (gen_mem_G (by norm_num))) n
  · exact absurd (embDomain_of_notMem_range hr) hg

theorem setSeries_injective : Function.Injective (setSeries (F := F)) := by
  classical
  intro s t h
  have h' := toPowerSeries.symm.injective (embDomain_injective h)
  ext n
  have := congrArg (PowerSeries.coeff n) h'
  simp only [PowerSeries.coeff_mk] at this
  by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp_all

end R_200

open R_200

/-- `PROP_000149` for `RING_000200`: Makar-Limanov's skew field is uncountable, since the series
`∑_{n ∈ s} (−p₁)ⁿ`, `s ⊆ ℕ`, are pairwise distinct elements of `A_{1,1}`. -/
@[dart_ring_property]
theorem not_P_149_R_200 (prm : R_200.Param) : ¬ P_149 (R_200 prm) := by
  intro h
  change Countable (MLA prm.F) at h
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (MLA prm.F)
  refine Function.cantor_injective (fun s : Set ℕ => g ⟨setSeries s, setSeries_mem s⟩) ?_
  exact hg.comp fun s t hst => setSeries_injective (congrArg Subtype.val hst)

end DartLean
