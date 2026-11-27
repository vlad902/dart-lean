module

public import DartLean.Slop.Rings.R_101715.Ideals
public import DartLean.Slop.Injectivity.Essential
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.OreLocalization.OreSet

@[expose] public section

/-! # R_101715: absorption and the left ideals of the tower `R = ⋃ Rₙ`

For a `StepData` `S`:

* **Absorption** (`exists_layerR_mul_ofStage_eq`): for `0 ≠ r ∈ Rₘ ⊆ Dₘ` and `b ∈ Bₘ`,
  `b yₘ = b' yₘ · r` with `b' = b (ι r)⁻¹` (`ι r` is a unit of `Bₘ`, `Dₘ` being a division ring,
  and `yₘ` commutes with `Dₘ`). So `Iₘ ⊆ R g` for every `0 ≠ g ∈ R_N`, `m ≥ N`
  (`layerR_mem_of_mem`).
* **Strong left boundedness** (`exists_P_asIdeal_le_of_ne_bot`): every nonzero left ideal `L` of
  `R` contains some `Pⱼ` (Lean index; the description indexes from 1, so Lean `Pⱼ` is `Pⱼ₊₁`
  there), since `Pⱼ` is additively spanned by the
  layers `Iₘ`, `m ≥ j`.
* Consequences: any two nonzero left ideals meet (`inf_ne_bot`), every nonzero left ideal is
  essential (`isEssential_of_ne_bot`), and `R` is a left Ore domain (`oreSet`).
-/

namespace DartLean

namespace R_101715

namespace Tower

variable (S : StepData)

open OreLocalization
open scoped nonZeroDivisors

/-- `ι r` is a unit of `Bₙ` for every nonzero `r ∈ Rₙ ⊆ Dₙ`. -/
theorem isUnit_ι_of_ne_zero {n : ℕ} {r : Rstage S n} (hr : r ≠ 0) :
    IsUnit (ι S n (r : stage S n)) :=
  (Units.mk0 (r : stage S n) (by exact_mod_cast hr)).isUnit.map (ι S n)

/-- **Absorption**: for `0 ≠ r ∈ Rₙ` every layer element `b yₙ` is a left multiple
`b' yₙ · r` of `r`. -/
theorem exists_layerR_mul_ofStage_eq {n : ℕ} {r : Rstage S n} (hr : r ≠ 0) (b : B S n) :
    ∃ b' : B S n, layerR S n b' * ofStage S n r = layerR S n b := by
  obtain ⟨u, hu⟩ := isUnit_ι_of_ne_zero S hr
  refine ⟨b * ↑u⁻¹, ?_⟩
  rw [layerR_mul_ofStage, ← hu, mul_assoc, Units.inv_mul, mul_one]

/-- **Absorption into a left ideal**: if a left ideal `L` contains `0 ≠ g ∈ R_N`, then it
contains every layer `Iₘ`, `m ≥ N`. -/
theorem layerR_mem_of_mem {L : Ideal (R S)} {g : R S} (hgL : g ∈ L) (hg0 : g ≠ 0) {N : ℕ}
    (hgN : g ∈ Rsub S N) {m : ℕ} (hm : N ≤ m) (b : B S m) : layerR S m b ∈ L := by
  obtain ⟨r, rfl⟩ := (mem_Rsub S).1 hgN
  rw [← ofStage_Rtrans S hm] at hgL hg0
  have hr : Rtrans S N m hm r ≠ 0 := fun h => hg0 (by rw [h, map_zero])
  obtain ⟨b', hb'⟩ := exists_layerR_mul_ofStage_eq S hr b
  rw [← hb']
  exact L.mul_mem_left _ hgL

/-- `layerR` version of absorption for principal left ideals: `Iₘ ⊆ R g` for `0 ≠ g ∈ R_N`,
`m ≥ N`. -/
theorem layerR_mem_span_singleton {g : R S} (hg0 : g ≠ 0) {N : ℕ} (hgN : g ∈ Rsub S N) {m : ℕ}
    (hm : N ≤ m) (b : B S m) : layerR S m b ∈ Ideal.span {g} :=
  layerR_mem_of_mem S (Ideal.mem_span_singleton_self g) hg0 hgN hm b

/-- A left ideal containing `0 ≠ g ∈ R_N` contains `P_N`. -/
theorem P_asIdeal_le_of_mem {L : Ideal (R S)} {g : R S} (hgL : g ∈ L) (hg0 : g ≠ 0) {N : ℕ}
    (hgN : g ∈ Rsub S N) : (P S N).asIdeal ≤ L := fun _ hx =>
  P_induction S L.zero_mem (fun _ _ => L.add_mem)
    (fun _ hm b => layerR_mem_of_mem S hgL hg0 hgN hm b) (TwoSidedIdeal.mem_asIdeal.1 hx)

/-- **Every nonzero left ideal of `R` contains some `Pⱼ`** ("strongly left bounded"). -/
theorem exists_P_asIdeal_le_of_ne_bot {L : Ideal (R S)} (hL : L ≠ ⊥) :
    ∃ j, (P S j).asIdeal ≤ L := by
  obtain ⟨g, hgL, hg0⟩ := (Submodule.ne_bot_iff L).1 hL
  obtain ⟨N, hN⟩ := exists_mem_Rsub S g
  exact ⟨N, P_asIdeal_le_of_mem S hgL hg0 hN⟩

/-- Every `Pⱼ` is nonzero. -/
theorem P_ne_bot (j : ℕ) : P S j ≠ ⊥ := by
  intro h
  have hmem : layerR S j 1 ∈ P S j := layerR_mem_P S le_rfl 1
  rw [h, TwoSidedIdeal.mem_bot] at hmem
  exact layerR_ne_zero S one_ne_zero hmem

/-- Every nonzero left ideal of `R` contains a nonzero two-sided ideal. -/
theorem exists_twoSidedIdeal_le_of_ne_bot {L : Ideal (R S)} (hL : L ≠ ⊥) :
    ∃ T : TwoSidedIdeal (R S), T ≠ ⊥ ∧ T.asIdeal ≤ L := by
  obtain ⟨j, hj⟩ := exists_P_asIdeal_le_of_ne_bot S hL
  exact ⟨P S j, P_ne_bot S j, hj⟩

/-- Any two nonzero left ideals of `R` both contain a common `Pⱼ`. -/
theorem exists_P_asIdeal_le_inf {L L' : Ideal (R S)} (hL : L ≠ ⊥) (hL' : L' ≠ ⊥) :
    ∃ j, (P S j).asIdeal ≤ L ⊓ L' := by
  obtain ⟨j, hj⟩ := exists_P_asIdeal_le_of_ne_bot S hL
  obtain ⟨j', hj'⟩ := exists_P_asIdeal_le_of_ne_bot S hL'
  refine ⟨max j j', le_inf ?_ ?_⟩
  · exact le_trans (TwoSidedIdeal.asIdeal.monotone (P_antitone S (le_max_left j j'))) hj
  · exact le_trans (TwoSidedIdeal.asIdeal.monotone (P_antitone S (le_max_right j j'))) hj'

/-- `R` is left uniform: any two nonzero left ideals meet nontrivially. -/
theorem inf_ne_bot {L L' : Ideal (R S)} (hL : L ≠ ⊥) (hL' : L' ≠ ⊥) : L ⊓ L' ≠ ⊥ := by
  obtain ⟨j, hj⟩ := exists_P_asIdeal_le_inf S hL hL'
  intro h
  apply P_ne_bot S j
  rw [eq_bot_iff]
  intro x hx
  have : x ∈ L ⊓ L' := hj (TwoSidedIdeal.mem_asIdeal.2 hx)
  rw [h, Submodule.mem_bot] at this
  rw [this]
  exact zero_mem _

/-- Every nonzero left ideal of `R` is essential. -/
theorem isEssential_of_ne_bot {L : Ideal (R S)} (hL : L ≠ ⊥) : IsEssential L :=
  fun _ hK => inf_ne_bot S hL hK

/-- **`R` is left Ore** (Mathlib's `OreSet`: common left multiples): `R r ∩ R s ⊇ Pⱼ ≠ 0`. -/
theorem nonempty_oreSet : Nonempty (OreSet (R S)⁰) := by
  rw [nonempty_oreSet_iff_of_noZeroDivisors]
  intro r s
  by_cases hr : r = 0
  · exact ⟨0, 1, by simp [hr]⟩
  have hs : (s : R S) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have hspan : ∀ {x : R S}, x ≠ 0 → Ideal.span {x} ≠ ⊥ := fun hx h =>
    hx (Ideal.span_singleton_eq_bot.1 h)
  have hne := inf_ne_bot S (hspan hr) (hspan hs)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hne
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 (Submodule.mem_inf.1 hx).1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Submodule.mem_inf.1 hx).2
  have ha : a ∈ (R S)⁰ := mem_nonZeroDivisors_of_ne_zero (left_ne_zero_of_mul hx0)
  exact ⟨c, ⟨a, ha⟩, hc.symm⟩

end Tower

end R_101715

end DartLean
