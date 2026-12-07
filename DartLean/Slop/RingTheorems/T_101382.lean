module

public import DartLean.Slop.RingTheorems.T_101375
public import DartLean.Slop.RingProperties.P_95.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101382` — left perfect, left P-injective, f.g. right socle, right Kasch ⟹ left Kasch

**Statement** (`T_101382/LOG.yaml`): *left perfect ∧ left P-injective ∧ finitely generated right
socle ∧ right Kasch ⟹ left Kasch.*

**Proof.**  The argument of `T_101375` uses left simple-injectivity only through left
mininjectivity (`MinInjKasch.MinInjective`), which left P-injectivity also gives
(`MinInjKasch.minInjective_of_P_95`).  So: `Jᴺ l(J) = 0` for some `N`
(`PerfectSIKasch.exists_mulIter_eq_bot`), every maximal right ideal is `r(k)` for a minimal left
ideal `Rk` (`PerfectSIKasch.exists_isAtom_rightAnn_eq`), and the counting argument
`DualKaschSocle.P_81_left_of_P_24_of_rightAnn` gives left Kasch.

Literature search as for `T_101375`: no published source for this implication was found.
-/

variable {R : Type u} [Ring R]

/-- **T_101382** (matching `T_101382/LOG.yaml`, side codes `2:82 ∧ 2:95 ∧ 3:99 ∧ 3:81 ⟹ 2:81`):
*left perfect ∧ left P-injective ∧ finitely generated right socle ∧ right Kasch ⟹ left Kasch.* -/
@[dart_ring_theorem]
theorem T_101382 : P_82.left R ∧ P_95.left R ∧ P_99.right R ∧ P_81.right R → P_81.left R := by
  rintro ⟨⟨h24, hT⟩, h95, h99, h81⟩
  obtain ⟨N, hN⟩ := PerfectSIKasch.exists_mulIter_eq_bot h24 (isLeftTNilpotent_iff_old.mpr hT) h99
  exact DualKaschSocle.P_81_left_of_P_24_of_rightAnn h24 (MinInjKasch.minInjective_of_P_95 h95)
    fun T hT => PerfectSIKasch.exists_isAtom_rightAnn_eq h24 hN h81 hT

end DartLean
