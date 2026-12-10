module

public import DartLean.Slop.Injectivity.FIInjectiveSquareFree

@[expose] public section

universe u

namespace DartLean

/-! # `T_101956` — FI-injective (L) ∧ quasi-duo (L or R) ⟹ McCoy (L)

DaRT readable: "ring is FI-injective on the left AND ring is quasi-duo on the left or right
===> ring is McCoy on the left".  This merges the two one-sided variants
`108L ∧ 96L ⟹ 156L` and `108L ∧ 96R ⟹ 156L` into a single side-4 rule.

**Proof.**  No published source is known; this is this project's own argument.
1. *`R ⧸ J(R)` is reduced.*  Quasi-duo on either side forces this (Yu, *On quasi-duo rings*,
   Glasgow Math. J. 37 (1995), Cor. 2.4, and its mirror).
2. *`_R R` is square free* (`FIInjectiveSquareFree.sqFree_top_of_P_108_left`).  Given disjoint
   left ideals `U ≅ V`, `u ∈ U`, `v = θ u`: P-injectivity gives `v = u d`, `u = v d'`; with `K` a
   complement of `Ru ⊕ Rv`, FI-injectivity makes the projection onto `Ru` right multiplication by
   `c₁`.  Then `c = c₁ d` has `c²` killing the essential `Ru ⊕ Rv ⊕ K`, so `c² ∈ Z(_R R) = J(R)`
   (Nicholson–Yousif, *Quasi-Frobenius Rings*, Thm 5.14), so `c ∈ J(R)`.  Finally
   `u (1 - c d') = 0` gives `u = 0`.
3. *Square free ⟹ left McCoy* (`SquareFreeMcCoy.P_156_left_of_sqFree`).

Only "left FI-injective and `R ⧸ J(R)` reduced" is used
(`FIInjectiveSquareFree.P_156_left_of_P_108_left`).
-/

variable {R : Type u} [Ring R]

/-- **T_101956** (matching `T_101956/LOG.yaml`, `2:108 ∧ 4:96 ⟹ 2:156`): *a left FI-injective
ring that is quasi-duo on the left or right is left McCoy.* -/
@[dart_ring_theorem]
theorem T_101956 : P_108.left R ∧ (P_96.left R ∨ P_96.right R) → P_156.left R
  | ⟨h108, h96⟩ => FIInjectiveSquareFree.P_156_left_of_P_108_left h108
      (FIInjectiveSquareFree.isReduced_quotient_jacobson_of_P_96 h96)

end DartLean
