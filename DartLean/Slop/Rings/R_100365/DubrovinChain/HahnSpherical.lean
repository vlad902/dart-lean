module

public import Mathlib.RingTheory.HahnSeries.Basic

@[expose] public section

/-! # Spherical completeness of Hahn series

For a linearly ordered `Γ`, a "ball" of Hahn series is a set `{y : y.coeff g = c.coeff g for
g ∉ U}`, where `U ⊆ Γ` is an upper set: the series agreeing with the centre `c` below `U`.
`HahnSeries.exists_forall_coeff_eq_of_pairwise` says that a family of such balls that meet
pairwise has a common point. The common point is the coefficientwise limit: at `g` take the
coefficient of any centre whose ball constrains `g`. Its support is well-founded because below
any of its points it agrees with a single centre.

This is the spherical completeness of Hahn (Malcev–Neumann) series fields used in Kaplansky's
theory of maximal valued fields. Here it is stated for an arbitrary family of upper sets, so it
covers balls for every coarsening of the `order` valuation at once.
-/

namespace HahnSeries

variable {Γ R : Type*} [LinearOrder Γ] [Zero R]

/-- **Pairwise intersecting balls of Hahn series have a common point.** -/
theorem exists_forall_coeff_eq_of_pairwise {ι : Type*} (c : ι → HahnSeries Γ R)
    (U : ι → Set Γ) (hU : ∀ i, IsUpperSet (U i))
    (h : ∀ i j, ∃ z : HahnSeries Γ R, (∀ g ∉ U i, z.coeff g = (c i).coeff g) ∧
      (∀ g ∉ U j, z.coeff g = (c j).coeff g)) :
    ∃ y : HahnSeries Γ R, ∀ i, ∀ g ∉ U i, y.coeff g = (c i).coeff g := by
  classical
  let fn : Γ → R := fun g => if hg : ∃ i, g ∉ U i then (c hg.choose).coeff g else 0
  have key : ∀ i g, g ∉ U i → fn g = (c i).coeff g := by
    intro i g hg
    have hex : ∃ i, g ∉ U i := ⟨i, hg⟩
    simp only [fn, hex, ↓reduceDIte]
    obtain ⟨z, hz1, hz2⟩ := h hex.choose i
    rw [← hz1 g hex.choose_spec, hz2 g hg]
  have hwf : (Function.support fn).IsWF := by
    rw [Set.isWF_iff_no_descending_seq]
    intro f hf hmem
    have hex : ∃ i, f 0 ∉ U i := by
      by_contra hne
      exact hmem 0 (by simp only [fn, hne, ↓reduceDIte])
    obtain ⟨i, hi⟩ := hex
    have hnot : ∀ n, f n ∉ U i := fun n hn => hi ((hU i) (hf.antitone (Nat.zero_le n)) hn)
    have hsupp : ∀ n, f n ∈ (c i).support := fun n => by
      rw [HahnSeries.mem_support, ← key i _ (hnot n)]
      exact hmem n
    exact Set.isWF_iff_no_descending_seq.1 (c i).isWF_support f hf hsupp
  exact ⟨⟨fn, hwf.isPWO⟩, fun i g hg => key i g hg⟩

end HahnSeries
