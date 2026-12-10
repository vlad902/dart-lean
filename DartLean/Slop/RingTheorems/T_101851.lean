module

public import DartLean.Slop.CountableIBNHelpers
public import DartLean.RingProperties.P_44.Def
public import DartLean.RingProperties.P_149.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101851`: countable, left simple-injective, nonzero left socle ⟹ IBN

**Statement.** *"ring is countable AND ring is simple-injective on the left AND ring has nonzero
socle on the left ===> ring has IBN"* (`T_101851/LOG.yaml`, `symmetric: false`, so the engine also
applies the right-handed mirror `T_101851_right`).

**Proof.** This is the project's own argument; no published source is known.

1. Let `W` be a simple left ideal and `I` its isotypic component in `R`. It is a two-sided
   ideal, and `I ≅ ⊕_ι W` as left modules.
2. Suppose `ι` is infinite. For each `A ⊆ ι`, the map `I → W ⊆ R` that adds the coordinates in
   `A` has image `0` or `W`. By left simple-injectivity it is right multiplication by some
   `a_A ∈ R`. Distinct `A` give distinct `a_A`, which is impossible since `R` is countable and
   `Set ι` is not. So `I` has finite nonzero length.
3. A left isomorphism `Rⁿ ≅ Rᵐ` is right multiplication by a matrix over `R`. Because `I` is
   two-sided it restricts to `Iⁿ ≅ Iᵐ`, and comparing lengths gives `n = m`.

The helpers are in `DartLean/Slop/CountableIBNHelpers.lean`.
-/

variable {R : Type u} [Ring R]

/-- **T_101851** (side codes `0:149 ∧ 2:107 ∧ 2:100 ⟹ 0:44`): *a countable left simple-injective
ring with nonzero left socle has IBN.* -/
@[dart_ring_theorem]
theorem T_101851 : P_149 R ∧ P_107.left R ∧ P_100.left R → P_44 R := by
  rintro ⟨hc, hsi, hs⟩
  have : Countable R := hc
  exact CountableIBN.invariantBasisNumber hsi hs

/-- Mirror of `T_101851` (side codes `0:149 ∧ 3:107 ∧ 3:100 ⟹ 0:44`). -/
theorem T_101851_right : P_149 R ∧ P_107.right R ∧ P_100.right R → P_44 R := by
  rintro ⟨hc, hsi, hs⟩
  exact MulOpposite.invariantBasisNumber_iff.mp (T_101851 (R := Rᵐᵒᵖ) ⟨P_149.symmetric hc, hsi, hs⟩)

end DartLean
