module

public import DartLean.Slop.Distributive.McCoyRules

@[expose] public section

universe u

namespace DartLean

/-! # `T_100403` — a left or right distributive ring is Armendariz

**Citation** (`T_100403/CITE.yaml`): R. Mazurek and M. Ziembowski, *On a characterization of
distributive rings via saturations and its applications to Armendariz and Gaussian rings*, Rev.
Mat. Iberoam. 30 (2014) 1073–1088, Corollary 4.3 (Theorem 4.1 with `S = ℕ`, via Lemma 4.2).

The statement is exactly the entry.  The source proves more (Armendariz relative to every
unique-product monoid); only the polynomial case is formalized
(`DistributiveArmendariz.P_155_of_P_104_left` in `DartLean/Slop/Distributive/McCoyRules.lean`, using elementwise
`D`-saturations).  It contains `LOG_000423` as a special case. -/

variable {R : Type u} [Ring R]

/-- **T_100403** (Mazurek–Ziembowski 2014, Cor. 4.3): a left or right distributive ring is
Armendariz. -/
@[dart_ring_theorem]
theorem T_100403 (h : P_104.left R ∨ P_104.right R) : P_155 R := by
  rcases h with h | h
  · exact DistributiveArmendariz.P_155_of_P_104_left h
  · exact (SymmetricRingProperty.symmetric_iff R P_155).mpr
      (DistributiveArmendariz.P_155_of_P_104_left (R := Rᵐᵒᵖ) h)

end DartLean
