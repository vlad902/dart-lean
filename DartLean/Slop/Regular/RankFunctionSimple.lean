module

public import DartLean.Slop.Regular.RankFunctionCompletion
public import DartLean.Slop.Regular.GoodearlSimple

@[expose] public section

/-!
# Simplicity of `N`-completions (Goodearl, *Von Neumann Regular Rings*, 19.14, 19.16)

Setting of `DartLean/Slop/Regular/RankFunctionCompletion.lean`.

* `completion_central_idempotent` — **Goodearl 19.16 (c) ⟹ (a) with `α = 1`** (p. 291), in the
  form "the completion has no nontrivial central idempotents" (19.14 (b)): if every idempotent
  `e ∈ R` admits `r` with `min (N e) (N (1 - e)) ≤ N (e r (1 - e))`, a central idempotent `c` of
  the completion is `0` or `1`.  (Goodearl's proof, p. 291: approximate `c` by idempotents
  `eₙ ∈ R`; centrality gives `N (eₙ r (1 - eₙ)) ≤ 2 N (eₙ - c) → 0` uniformly in `r`.)
* `isSimpleRing_completion` — then the completion is **simple** (Goodearl 19.14 (b) ⟹ (a)),
  through `isSimpleRing_of_isCSRing_of_directlyIrreducible` (Goodearl 9.25,
  `DartLean/Slop/Regular/GoodearlSimple.lean`): the completion is regular (19.6), left self-injective
  (19.7, hence left CS and Baer) and directly finite (it has a rank function).
-/

namespace DartLean

universe u

namespace PseudoRankFunction

open UniformSpace

section Completion

variable {R : Type u} [Ring R] [PseudoMetricSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
variable (N : PseudoRankFunction R) (hd : ∀ x y : R, dist x y = N (x - y))

include hd

/-! ### Goodearl 19.16 (c) ⟹ (a) and 19.14: indecomposability and simplicity -/

/-- **Goodearl 19.16 (c) ⟹ (a)** (p. 291, with `α = 1`), in the form of 19.14 (b): if every
idempotent `e` of `R` admits `r` with `min (N e) (N (1 - e)) ≤ N (e r (1 - e))`, the only central
idempotents of the `N`-completion are `0` and `1`. -/
theorem completion_central_idempotent (hreg : IsVonNeumannRegular R)
    (hext : ∀ e : R, IsIdempotentElem e → ∃ r : R, min (N e) (N (1 - e)) ≤ N (e * r * (1 - e)))
    (c : Completion R) (hc : IsIdempotentElem c) (hcen : ∀ x, c * x = x * c) :
    c = 0 ∨ c = 1 := by
  by_contra hne
  push Not at hne
  obtain ⟨hc0, hc1⟩ := hne
  have hpos0 : 0 < N.extend c := lt_of_le_of_ne (N.extend_nonneg hd c)
    (fun h ↦ hc0 ((N.extend_eq_zero_iff hd c).mp h.symm))
  have hpos1 : 0 < N.extend (1 - c) := lt_of_le_of_ne (N.extend_nonneg hd _)
    (fun h ↦ hc1 (sub_eq_zero.mp ((N.extend_eq_zero_iff hd _).mp h.symm)).symm)
  set β := min (N.extend c) (N.extend (1 - c)) with hβ
  have hβpos : 0 < β := lt_min hpos0 hpos1
  obtain ⟨g, hg, hgl⟩ := N.exists_idempotent_seq hd hreg hc
  -- `min (N gₙ) (N (1 - gₙ)) → β`
  have hmin : Filter.Tendsto (fun n ↦ min (N (g n)) (N (1 - g n))) Filter.atTop (nhds β) := by
    refine (N.tendsto_extend hd hgl).min (N.tendsto_extend hd ?_)
    exact ((tendsto_const_nhds (x := (1 : Completion R))).sub hgl).congr fun n ↦ by
      rw [Completion.coe_sub, Completion.coe_one]
  -- `N (gₙ - c) → 0`
  have hdist : Filter.Tendsto (fun n ↦ N.extend ((g n : Completion R) - c)) Filter.atTop
      (nhds 0) := by
    have := (tendsto_iff_dist_tendsto_zero.mp hgl)
    exact this.congr fun n ↦ by rw [N.dist_eq_extend hd]
  -- for every `r`, `N (gₙ r (1 - gₙ)) ≤ 2 N (gₙ - c)`
  have hbound : ∀ n (r : R), N (g n * r * (1 - g n)) ≤ 2 * N.extend ((g n : Completion R) - c) := by
    intro n r
    obtain ⟨G, hG⟩ : ∃ G : Completion R, G = ((g n : R) : Completion R) := ⟨_, rfl⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Completion R, ρ = ((r : R) : Completion R) := ⟨_, rfl⟩
    have hcr : c * ρ * (1 - c) = 0 := by
      rw [hcen ρ, mul_assoc, mul_sub, mul_one, hc.eq, sub_self, mul_zero]
    have hsplit : G * ρ * (1 - G) = (G - c) * ρ * (1 - G) + c * ρ * (c - G) + c * ρ * (1 - c) := by
      noncomm_ring
    have hcoe : ((g n * r * (1 - g n) : R) : Completion R) = G * ρ * (1 - G) := by
      rw [hG, hρ, Completion.coe_mul, Completion.coe_mul, Completion.coe_sub, Completion.coe_one]
    rw [← N.extend_coe hd, hcoe, hsplit, hcr, add_zero, ← hG]
    refine (N.extend_add_le hd _ _).trans ?_
    have h1 : N.extend ((G - c) * ρ * (1 - G)) ≤ N.extend (G - c) :=
      (N.extend_mul_le_left hd _ _).trans (N.extend_mul_le_left hd _ _)
    have h2 : N.extend (c * ρ * (c - G)) ≤ N.extend (G - c) := by
      rw [← N.extend_neg hd (G - c), neg_sub]
      exact N.extend_mul_le_right hd _ _
    linarith
  -- so `min (N gₙ) (N (1 - gₙ)) ≤ 2 N (gₙ - c) → 0`
  have hle : ∀ n, min (N (g n)) (N (1 - g n)) ≤ 2 * N.extend ((g n : Completion R) - c) := by
    intro n
    obtain ⟨r, hr⟩ := hext (g n) (hg n)
    exact hr.trans (hbound n r)
  have hlim : β ≤ 2 * 0 := le_of_tendsto_of_tendsto' hmin (hdist.const_mul 2) hle
  linarith

/-- **Goodearl 19.14 (b) ⟹ (a)** (p. 290): under the hypothesis of
`completion_central_idempotent`, the `N`-completion of a regular ring is **simple**.  Routed
through Goodearl 9.25 (`isSimpleRing_of_isCSRing_of_directlyIrreducible`): the completion is
regular (19.6), left self-injective (19.7), hence left CS and Baer, directly finite (it has a
rank function) and directly irreducible. -/
theorem isSimpleRing_completion [Nontrivial (Completion R)] (hreg : IsVonNeumannRegular R)
    (hext : ∀ e : R, IsIdempotentElem e → ∃ r : R, min (N e) (N (1 - e)) ≤ N (e * r * (1 - e))) :
    IsSimpleRing (Completion R) := by
  have hinj := N.injective_completion hd hreg
  have := N.isDedekindFinite_completion hd hreg
  exact isSimpleRing_of_isCSRing_of_directlyIrreducible (N.isVonNeumannRegular_completion hd hreg)
    (isCSRing_of_injective hinj) (Module.Baer.of_injective hinj)
    (N.completion_central_idempotent hd hreg hext) inferInstance

end Completion

end PseudoRankFunction

end DartLean
