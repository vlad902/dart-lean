module

public import DartLean.Slop.Socle.MaxRingCountableFree
public import DartLean.RingProperties.P_44.Def
public import DartLean.RingProperties.P_149.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100523` — a countable right max ring has IBN

There is no literature citation: the argument is this project's own. It bears on Hamsher's question
(Faith 1995, *Rings whose modules have maximal submodules*, Publ. Mat. 39, Questions (4)): any max
ring without IBN has cardinality at least `2^ℵ₀`.

**Proof** (`MaxRingIND.invariantBasisNumber_of_countable_of_P_148_left`).  If `R^m ≅ R^n` with
`n < m`, then `F = R^m` has the injective endomorphism `σ : R^m ≅ R^n ↪ R^m` whose range misses the
free cyclic submodule spanned by the last basis vector `y`.  The submodules `R σⁱ y` are then
independent and free, so every family of values in a simple quotient `S` of an injective module
`E ⊇ R` is realised by some map `F → E → S`.  Since `S` is cyclic, it is countable, and
`Hom(F, S) ↪ S^m` is countable, while the prescribed families form `Set ℕ` — Cantor
(`MaxRingIND.false_of_P_148_left_of_injective_endo`).  No passage to a simple quotient ring is
needed.  `Nontrivial` is DaRT's standing assumption (the zero ring is vacuously max and lacks IBN).
-/

variable {R : Type u} [Ring R]

/-- **T_100523** (side codes `0 ∧ 3 ⟹ 0`): *countable ∧ right max ⟹ IBN*. -/
@[dart_ring_theorem]
theorem T_100523 [Nontrivial R] : P_149 R ∧ P_148.right R → P_44 R := by
  rintro ⟨hc, hm⟩
  have : Countable R := hc
  exact MaxRingIND.invariantBasisNumber_of_countable_of_P_148_right hm

/-- Mirror of **T_100523** (side codes `0 ∧ 2 ⟹ 0`): *countable ∧ left max ⟹ IBN*. -/
theorem T_100523_left [Nontrivial R] : P_149 R ∧ P_148.left R → P_44 R := by
  rintro ⟨hc, hm⟩
  have : Countable R := hc
  exact MaxRingIND.invariantBasisNumber_of_countable_of_P_148_left hm

end DartLean
