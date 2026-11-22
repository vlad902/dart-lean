module

public import DartLean.Slop.RingTheorems.T_142
public import DartLean.Slop.FreeField.UniversalField
public import DartLean.RingProperties.P_42.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100130` — a semifir is a stably finite domain

**Citation** (`T_100130/CITE.yaml`): L. H. Rowen, *Ring Theory*, Vol. I, Academic Press (1988),
remark after 3.2.50 (cf. Exercise 3.2.39), p. 374: a semifir is a weakly finite domain (Rowen's
weakly finite is DaRT's stably finite).

**Statement vs. entry.**  Same as the entry.  The proof differs from Rowen's (f.g. projectives
over a semifir are free, plus IBN): it uses that a semifir has a universal field of fractions
(Cohn, *Free Ideal Rings and Localization*, Cor. 7.5.14, formalized as
`FreeField.hasUniversalFieldOfFractions_of_P_15`), so `R` embeds in a division ring and is stably
finite as a subring of one.  The domain conjunct is `T_142`. -/

variable {R : Type u} [Ring R]

/-- A semifir is stably finite: it embeds in a division ring. -/
theorem P_42_of_P_15 (h : P_15 R) : P_42 R := by
  obtain ⟨K, _, ι, hι⟩ := FreeField.hasUniversalFieldOfFractions_of_P_15 h
  exact IsStablyFiniteRing.of_injective ι hι.injective

/-- **T_100130** (DaRT side codes `0 ⟹ 0 ∧ 0`): *semifir ⟹ domain ∧ stably finite*. -/
@[dart_ring_theorem]
theorem T_100130 : P_15 R → P_8 R ∧ P_42 R := fun h => ⟨T_142 h, P_42_of_P_15 h⟩

end DartLean
