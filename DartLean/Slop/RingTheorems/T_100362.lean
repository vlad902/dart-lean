module

public import DartLean.Slop.RingProperties.P_153.Def
public import DartLean.Slop.RingTheorems.T_562
public import DartLean.Slop.ChainConditions.SemiNoetherianCommutative

@[expose] public section

universe u

namespace DartLean

/-! # `T_100362` — an almost Dedekind domain is semi-Noetherian on both sides

**Citation.**  None (`citation: []`); no published statement is known.

**Proof.**  The field case is `P_176_of_jacobson_eq_bot`.  Otherwise pick a maximal ideal `𝔪`:
`R_𝔪` is a DVR, hence Noetherian, hence semi-Noetherian (`T_562`), and
`P_176_of_isDomain_of_localization` (`DartLean/Slop/ChainConditions/SemiNoetherianCommutative.lean`) lifts this to `R`:
for `0 ≠ N`, `N R_𝔪 ≠ 0`, so `𝔪 N ≠ N`, and `N / 𝔪N` gives a maximal subideal.

**Generalization over the entry.**  The helper proves *a domain is semi-Noetherian as soon as one
localization at a maximal ideal is*; only one of the DVR localizations is used.  DaRT has no
property for this, so the row is as in the entry. -/

variable {R : Type u} [Ring R]

/-- **T_100362** (DaRT side codes `0 ⟹ 1`): *almost Dedekind domain ⟹ semi-Noetherian (left and
right)*. -/
@[dart_ring_theorem]
theorem T_100362 : P_153 R → P_176.left R ∧ P_176.right R := by
  rintro ⟨hcomm, hd, hp⟩
  let : CommRing R := IsMulCommutative.instCommRing
  have hleft : P_176.left R := by
    rcases hp with hfield | hloc
    · let := hfield.toField
      refine P_176_of_jacobson_eq_bot (eq_bot_iff.mpr ?_)
      rw [Ring.jacobson_eq_sInf_isMaximal]
      exact sInf_le Ideal.bot_isMaximal
    · obtain ⟨m, hm⟩ := Ideal.exists_maximal R
      have := hm.isPrime
      have hdvr := hloc m hm
      exact P_176_of_isDomain_of_localization m (T_562 (inferInstance : IsNoetherianRing _))
  exact ⟨hleft, RingProperty.right_of_isMulCommutative hcomm hleft⟩

end DartLean
