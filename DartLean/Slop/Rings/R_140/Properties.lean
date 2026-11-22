module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_140.Def
public import Mathlib.Data.Rat.Encodable
public import DartLean.Slop.PI.PIStandardIdentity

@[expose] public section

/-! # `R_140`: ring-property facts

Proofs of `P_m` facts about `R_140` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000140` is a PI ring (`PROP_000051`)

DART records `PROP_000051` as `has_on_left = has_on_right = true` for `RING_000140`, deduced
(`relationlogic.dl`) from `RING_000140 ⊆ RING_000012 = Mₙ(ℚ)`.  That chain is unavailable here
(`RING_000012` is a Family ring and is not formalized), but the fact is cheap directly: `R₁₄₀` is a
`9`-dimensional vector space over its **centre** `F₁₄₀` (`finrank_R_140`, `R_140_mem_center_iff`),
so the standard polynomial `s₁₀` is an identity of it (`P51.P_51_of_span_module`).

The explicit `F₁₄₀`-spanning set is the nine products `θⁱ xʲ`, `0 ≤ i, j < 3`.
-/

namespace R_140

/-- The nine products `θⁱ xʲ` (`0 ≤ i, j < 3`), an `F₁₄₀`-spanning set of `R₁₄₀`. -/
noncomputable def basis : Fin 3 × Fin 3 → R_140 :=
  fun e => θ140 ^ (e.1 : ℕ) • (Cyclic3.xPow e.2 : Cyclic3 K140 σ140 11)

theorem σ140_algebraMap (f : F140) :
    σ140 (algebraMap F140 K140 f) = algebraMap F140 K140 f := σ140A.commutes f

/-- `F₁₄₀` acts centrally on `R₁₄₀`, part 1: scalars pull out of the left factor. -/
theorem smul_mul_assoc_F (f : F140) (a b : R_140) : f • a * b = f • (a * b) := by
  rw [← algebraMap_smul K140 f a, ← algebraMap_smul K140 f (a * b)]
  exact Cyclic3.smul_mul_assoc' _ a b

/-- `F₁₄₀` acts centrally on `R₁₄₀`, part 2: scalars pull out of the right factor.  This is where
centrality of `F₁₄₀ = K^σ` is used (via `Cyclic3.ι_comm`). -/
theorem mul_smul_comm_F (f : F140) (a b : R_140) : a * (f • b) = f • (a * b) := by
  rw [← algebraMap_smul K140 f b, ← algebraMap_smul K140 f (a * b)]
  exact Cyclic3.smul_mul_comm' (σ140_algebraMap f) a b

/-- `R₁₄₀` is spanned over `F₁₄₀` by the nine elements `θⁱ xʲ`. -/
theorem span (a : R_140) : ∃ c : Fin 3 × Fin 3 → F140, a = ∑ e, c e • basis e := by
  obtain ⟨d, hd⟩ := Cyclic3.exists_repr_of_span (F := F140) (fun i : Fin 3 => θ140 ^ (i : ℕ))
    (fun c => by
      obtain ⟨a0, a1, a2, h⟩ := exists_coords140 c
      exact ⟨![a0, a1, a2], by simpa [Fin.sum_univ_three] using h⟩) a
  refine ⟨d, ?_⟩
  rw [hd]
  exact Finset.sum_congr rfl fun e _ => algebraMap_smul K140 (d e) (basis e)

end R_140

/-- **`PROP_000051` holds for `RING_000140`**: it satisfies the standard identity `s₁₀`, being
spanned over its central subfield `F₁₄₀` by nine elements.  `P_51` is a `SymmetricRingProperty`,
so this covers `has_on_left = has_on_right = true`. -/
@[dart_ring_property]
theorem P_51_R_140 : P_51 R_140 :=
  P51.P_51_of_span_module F140 R_140.smul_mul_assoc_F R_140.mul_smul_comm_F
    R_140.basis R_140.span

end

section

/-! ### `RING_000140` is countable (`PROP_000149`)

DART records `PROP_000149` as `has_on_left = has_on_right = true` for `RING_000140`, deduced
(`relationlogic.dl`) from `RING_000140 ⊆ RING_000012 = Mₙ(ℚ)`.  Here we get it directly from the
construction: `F₁₄₀ = ℚ(α)` is a `4`-dimensional `ℚ`-vector space, `K₁₄₀ = F₁₄₀(θ)` is a
`3`-dimensional `F₁₄₀`-vector space, and `R₁₄₀ = K₁₄₀ ⊕ K₁₄₀ x ⊕ K₁₄₀ x²` is carried by
`Fin 3 → K₁₄₀`. -/

instance : Countable F140 :=
  Countable.of_equiv _
    (AdjoinRoot.powerBasis (q140_irreducible.ne_zero)).basis.equivFun.toEquiv.symm

instance : Countable K140 :=
  Countable.of_equiv _
    (AdjoinRoot.powerBasis (p140_irreducible.ne_zero)).basis.equivFun.toEquiv.symm

instance : Countable R_140 :=
  inferInstanceAs (Countable (Fin 3 → K140))

/-- **`PROP_000149` holds for `RING_000140`.**  `P_149` is a `SymmetricRingProperty`, so this
covers `has_on_left = has_on_right = true`. -/
@[dart_ring_property]
theorem P_149_R_140 : P_149 R_140 := inferInstanceAs (Countable R_140)

end

end DartLean
