module

public import DartLean.Slop.ChainConditions.SemiNoetherianRadical
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_16.Meta

@[expose] public section

universe u

namespace DartLean

/-! # `T_100365` — fully semiprime and right semi-Noetherian ⟹ semiprimitive

**Citation:** none (`citation: []`).  A bounded search (Shock, *Dual generalizations of the
Artinian and Noetherian conditions*, Pacific J. Math. 54 (1974); Faith, *Rings whose modules have
maximal submodules*, Publ. Mat. 39 (1995); Xue, *Quasi-Hamsher modules and quasi-max rings*, Math.
J. Okayama Univ. 39 (1997); web search) found no published statement.

The statement is exactly the entry (`0 ∧ 3 ⟹ 0`), with its mirror `T_100365_left`.  The proof
uses only `J = J²`, which is the general form `SemiNoetherianRadical.jacobson_eq_bot_of_le_mul`
(not DaRT-statable: DaRT has no "`J` idempotent" property).  Proof: in a fully semiprime ring every
proper two-sided ideal is idempotent (`mul_self_eq_of_P_16`), so `J ≤ J * J`; a maximal submodule
`M` of the left ideal `J ≠ 0` would contain `J • J` (`J(R)` kills the simple module `J ⧸ M`). -/

variable {R : Type u} [Ring R]

/-- Mirror of `T_100365` (left-handed form): *fully semiprime ∧ left semi-Noetherian ⟹
semiprimitive*. -/
theorem T_100365_left : P_16 R ∧ P_176.left R → P_6 R := by
  rintro ⟨h16, hP⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  refine SemiNoetherianRadical.jacobson_eq_bot_of_le_mul hP ?_
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  have hne : Ring.jacobson R ≠ ⊤ := ne_top_of_le_ne_top hm.ne_top (Ring.jacobson_le_of_isMaximal m)
  exact (mul_self_eq_of_P_16 h16 _ hne).ge

/-- **T_100365** (DaRT side codes `0 ∧ 3 ⟹ 0`): *fully semiprime ∧ right semi-Noetherian ⟹
semiprimitive*. -/
@[dart_ring_theorem]
theorem T_100365 : P_16 R ∧ P_176.right R → P_6 R := fun ⟨h16, hP⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_6).mpr
    (T_100365_left (R := Rᵐᵒᵖ) ⟨P_16.symmetric h16, hP⟩)

end DartLean
