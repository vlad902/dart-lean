module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.QuasiFrobenius.CountableCogeneratorMax

@[expose] public section

universe u

namespace DartLean

/-! # `T_101241` — countable ∧ left cogenerator ⟹ left max ring

**Proof** (`CountCogMax.P_148_left_of_P_102_left_of_mk_lt`, which needs only `|R| < 2^ℵ₀`).
Over a left cogenerator ring every injective hull `E(X)` of a simple left module is an injective
left ideal `R f` of `R`, so it has fewer than `2^ℵ₀` elements, and so does every set of maps from a
left ideal into it (Baer: such maps are right multiplications).

1. *Locality.*  `R f` has a local endomorphism ring, so exactly one maximal left ideal contains
   `ann f`.  Every nonzero map out of `R f` therefore reaches the fixed top `R f / J f`.
2. *Lemmas B + C.*  Hulls of pairwise non-isomorphic simples are independent.  If infinitely many
   simple classes received a nonzero map from `E(X)`, their hulls would all map nontrivially into
   the hull of the top of `E(X)`, and Baer extension from their direct sum would give `2^ℵ₀`
   elements of that hull.  So only finitely many classes receive one.
3. *Hulls are Noetherian* (`isNoetherian_hull`).  A strictly increasing chain `F₀ ⊊ F₁ ⊊ ⋯` of left
   ideals inside `E(X)` gives maps `R ⧸ Fₖ → E(Yₖ)` that are nonzero on `Fₖ₊₁`.  By step 2 one class
   `Y` occurs infinitely often.  Along that subsequence the maps `x ↦ Σ_{i ∈ S} x tᵢ` (`S ⊆ ℕ`) on
   `⋃ Fₖ` are pairwise distinct and extend to `R`, again giving `2^ℵ₀` elements of `E(Y)`.  So every
   hull is Noetherian.
4. A nonzero module `M` has a nonzero map into some hull `E(X)`.  Its image is Noetherian and
   nonzero, so it has a maximal submodule, and that submodule pulls back to `M`.

No published source is known: this is the project's own proof.  The cogenerator hypothesis is
used only on left modules, and the conclusion is about left modules, matching DaRT side code `2`
on both.  The mirror `T_101241_right` follows by passing to `Rᵐᵒᵖ`.
-/

/-- **Countable ∧ left cogenerator ⟹ left max ring** (DaRT side code `2`). -/
@[dart_ring_theorem]
theorem T_101241 {R : Type u} [Ring R] : P_102.left R ∧ P_149 R → P_148.left R := by
  rintro ⟨hcog, hc⟩
  have : Countable R := hc
  exact CountCogMax.P_148_left_of_P_102_left_of_countable hcog

/-- Right-handed mirror of `T_101241`. -/
theorem T_101241_right {R : Type u} [Ring R] : P_102.right R ∧ P_149 R → P_148.right R := by
  rintro ⟨hcog, hc⟩
  have : Countable R := hc
  have : Countable Rᵐᵒᵖ := MulOpposite.opEquiv.symm.injective.countable
  exact CountCogMax.P_148_left_of_P_102_left_of_countable (R := Rᵐᵒᵖ) hcog

end DartLean
