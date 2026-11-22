module

public import DartLean.Slop.Framework.CountableSeparationProperty
public import DartLean.Slop.Rings.R_189.Def
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

namespace DartLean

/-! # `E_{F(ℝ)}` fails the Countable Separation Property

`R_189` is built on the graph `E_{F(ℝ)}` of Abrams–Bell–Rangaswamy, Definition 4.3: vertices are
the nonempty finite subsets of `ℝ`, with one edge `A → A'` for each strict inclusion `A ⊊ A'`.
This file specialises `DartLean.Slop.Framework.CountableSeparationProperty` to that graph.

Everything is inherited by definitional unfolding: `Vert189` *is* `FinsetGraph.FVert ℝ`,
`Edge189` *is* `FinsetGraph.FEdge ℝ`, `src189` is `FinsetGraph.fsrc` and `rng189` is
`FinsetGraph.frng`.

The three facts recorded here are exactly the three hypotheses of ABR Theorem 5.7, evaluated for
this graph: downward directedness and Condition (L) **hold**, and the Countable Separation
Property **fails** — which is why `L_ℚ(E_{F(ℝ)})`, and hence its unitization `R_189`, is not
primitive.
-/

namespace R_189

open CohnPath FinsetGraph

/-- **`E_{F(ℝ)}` is downward directed** (ABR Proposition 6.3): `A ∪ B` is a common successor. -/
theorem downwardDirected_189 : DownwardDirected src189 rng189 :=
  FinsetGraph.downwardDirected (X := ℝ)

/-- **`E_{F(ℝ)}` is acyclic**: along an edge the vertex strictly grows. -/
theorem acyclic_189 : Acyclic src189 rng189 := FinsetGraph.acyclic (X := ℝ)

/-- **`E_{F(ℝ)}` satisfies Condition (L)**, vacuously. -/
theorem conditionL_189 : ConditionL src189 rng189 := FinsetGraph.conditionL (X := ℝ)

/-- In `E_{F(ℝ)}`, `A ≥ B` means `A ⊆ B`. -/
theorem reach_iff_subset_189 {u v : Vert189} :
    Reach src189 rng189 u v ↔ (u.val : Finset ℝ) ⊆ v.val :=
  FinsetGraph.reach_iff_subset (X := ℝ)

/-- Only finitely many vertices reach a given vertex: the nonempty subsets of it. -/
theorem finite_reach_to_189 (v : Vert189) :
    {w : Vert189 | Reach src189 rng189 w v}.Finite :=
  FinsetGraph.finite_reach_to (X := ℝ) v

/-- Consequently a set of vertices has the Countable Separation Property iff it is countable. -/
theorem hasCSP_iff_countable_189 (T : Set Vert189) :
    HasCSP src189 rng189 T ↔ T.Countable :=
  FinsetGraph.hasCSP_iff_countable' (X := ℝ) T

/-- The vertex set `F(ℝ)` is uncountable. -/
theorem not_countable_univ_189 : ¬ (Set.univ : Set Vert189).Countable :=
  FinsetGraph.not_countable_univ (X := ℝ)

/-- **`E_{F(ℝ)}` does not have the Countable Separation Property** (ABR Proposition 4.4 for the
uncountable set `ℝ`).  Concretely: given a countable set `C` of vertices, `⋃ C` is a countable
subset of `ℝ`, so there is `x ∈ ℝ` outside it, and the vertex `{x}` reaches no member of `C` —
since `{x} ≥ A` means `{x} ⊆ A`, i.e. `x ∈ A`. -/
theorem not_hasCSP_189 : ¬ HasCSP src189 rng189 Set.univ :=
  FinsetGraph.not_hasCSP_univ (X := ℝ)

end R_189

end DartLean
