module

public import DartLean.Slop.RingTheorems.T_100467.JohnsCoherentArtinian
public import DartLean.Slop.Injectivity.IkedaNakayama
public import DartLean.RingProperties.P_63.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100467` — right Johns + left coherent ⟹ right Artinian

**Citation** (`T_100467/CITE.yaml`): Jianlong Chen, Nanqing Ding and Mohamed F. Yousif, *On
Noetherian rings with essential socle*, J. Aust. Math. Soc. 76 (2004) 39–49, Theorem 2.13: a right
Johns (right Noetherian, every right ideal a right annihilator), left coherent ring is right
Artinian.

**Generalization.**  `T_100467_acc` replaces right Noetherian by ACC on right annihilators
(`P_89.right`); in a right dual ring every right ideal is a right annihilator, so the two agree
(`IkedaNakayama.isNoetherianRing_op_of_p91_right`), but DaRT does not know this, so `LOG.yaml`
records the `P_89` form.  The proof (`DartLean/Slop/RingTheorems/T_100467/JohnsCoherentArtinian.lean`) avoids Vámos'
lemma and the flat-module factorization of the paper: coherence makes every right ideal
`T = r(b₁, …, bₘ)`, and the chain condition is pulled back from the finite-length module
`Sr^m` along `x ↦ (bⱼ x)`. -/

variable {R : Type u} [Ring R]

/-- **T_100467, generalized**: ACC on right annihilators ∧ right dual ∧ left coherent ⟹ right
Artinian. -/
@[dart_ring_theorem]
theorem T_100467 : P_89.right R ∧ P_91.right R ∧ P_87.left R → P_63.right R :=
  fun ⟨h89, h91, h87⟩ =>
    JohnsCoherent.isArtinianRing_op (IkedaNakayama.isNoetherianRing_op_of_p91_right h91 h89) h91 h87

/-- **T_100467**: right Noetherian ∧ right dual ∧ left coherent ⟹ right Artinian. -/
theorem T_100467_noetherian : P_64.right R ∧ P_91.right R ∧ P_87.left R → P_63.right R :=
  fun ⟨h64, h91, h87⟩ => JohnsCoherent.isArtinianRing_op h64 h91 h87

/-- The mirror of `T_100467_acc` (hence `symmetric: false`). -/
theorem T_100467_mirror : P_89.left R ∧ P_91.left R ∧ P_87.right R → P_63.left R :=
  fun ⟨h89, h91, h87⟩ => (RingProperty.left_iff_right_op R).mpr
    (T_100467 (R := Rᵐᵒᵖ) ⟨(RingProperty.left_iff_right_op R).mp h89,
      (RingProperty.left_iff_right_op R).mp h91, h87⟩)

end DartLean
