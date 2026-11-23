module

public import DartLean.RingProperties.P_115.Def
public import DartLean.Slop.Rings.R_129.Basic
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_129.Def
public import Mathlib.Data.Nat.Choose.Multinomial
public import DartLean.Slop.Completion.CoeffFiniteHenselian

@[expose] public section

/-! # `R_129`: ring-property facts

Proofs of `P_m` facts about `R_129` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

universe u

open PowerSeries

/-! ### `RING_000129` is not countable (`PROP_000149`)

Every power series with coefficients in `{0, 1}` has all its coefficients in the prime field, so
generates a finite extension of `kᵖ` (`coeffFinite_of_forall_mem_bot`) and lies in `R_129`.  This
gives an injection `(ℕ → Bool) ↪ R_129`. -/

/-- `PROP_000149` (countable) fails for `RING_000129`. -/
@[dart_ring_property]
theorem not_P_149_R_129 (prm : R_129.Param.{u}) : ¬ P_149 (R_129 prm) := by
  intro hcount
  have hc : Countable (R_129 prm) := hcount
  let seriesOf : (ℕ → Bool) → R_129A prm := fun s => PowerSeries.mk fun n => if s n then 1 else 0
  have hmem : ∀ s, seriesOf s ∈ coeffFiniteSubring (K := R_129K prm) ↥(R_129Pth prm) := by
    intro s
    refine coeffFinite_of_forall_mem_bot fun n => ?_
    simp only [seriesOf, coeff_mk]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  let e : (ℕ → Bool) → R_129 prm := fun s => ⟨seriesOf s, hmem s⟩
  have he : Function.Injective e := by
    intro s t hst
    have h1 : seriesOf s = seriesOf t := congrArg Subtype.val hst
    funext n
    have h2 := congrArg (coeff n) h1
    simp only [seriesOf, coeff_mk] at h2
    cases hs : s n <;> cases ht : t n <;> simp [hs, ht] at h2 ⊢
  have : Countable (ℕ → Bool) := he.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf fun k => !(f k k)
  have := congrFun hn n
  cases h : f n n <;> simp [h] at this

end

section

universe u

/-- **`RING_000129` is a Henselian local ring** (`PROP_000150`): it is
`coeffFiniteSubring kᵖ ⊆ k⟦x⟧`, Henselian by `henselianLocalRing_coeffFiniteSubring`. -/
@[dart_ring_property]
theorem P_150_R_129 (prm : R_129.Param.{u}) : P_150 (R_129 prm) :=
  ⟨inferInstance, henselianLocalRing_coeffFiniteSubring (K := R_129K prm) (F := ↥(R_129Pth prm))⟩

end

end DartLean
