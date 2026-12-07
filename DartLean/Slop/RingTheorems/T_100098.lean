module

public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingProperties.P_170.Def
public import DartLean.Slop.Completion.LinearCompactPerfect
public import DartLean.Slop.Completion.LinearCompactSemiperfect
public import DartLean.Slop.Radicals.Levitzki

@[expose] public section

universe u

namespace DartLean

/-! # `T_100098` — a linearly compact one-sided perfect ring is Artinian

**Citation** (`T_100098/CITE.yaml`): T. Y. Lam, *Exercises in Modules and Rings*, Problem Books
in Mathematics, Springer (2007), Exercise 19.30, p. 397 (Osofsky–Sandomierski): if `R_R` is
linearly compact and `R` is left or right perfect, then `R` is right Artinian.  The two halves
are Ex. 19.28 and Ex. 19.29 of the same book.

**Generalization over the entry.**  The entry is two rows, `P_170.right ∧ P_82.right ⟹ P_63.right`
and `P_170.right ∧ P_82.left ⟹ P_63.right`; they are proved as `T_100098_perfect` and
`T_100098_2_perfect`.  Perfect is `P_24 ∧ P_97` (semilocal ∧ T-nilpotent radical), and a linearly
compact ring is already semilocal (`isSemisimpleRing_quotient_jacobson`; DaRT has
`170 ⟹ 25 ⟹ 24`), so only the T-nilpotence half of perfectness is used.  The rows recorded in
`LOG.yaml` / `LOG_2.yaml` and proved as `T_100098`_2` therefore have `P_97` in place
of `P_82`; this goes beyond the source's wording but not its argument.

Proof (left-handed, `R` left linearly compact, `J = J(R)`):
* `J` left T-nilpotent (`T_100098_2_left`): every left ideal `P` is linearly compact, `P ⧸ J P` is
  semisimple and linearly compact, hence finitely generated, and `J P` is superfluous; so `R` is
  left Noetherian, `J` (nil) is nilpotent by Levitzki, `R` is semiprimary, and Hopkins–Levitzki
  gives left Artinian (`IsLinearlyCompact.isNoetherian_of_isLeftTNilpotent`).
* `J` right T-nilpotent (`T_100098_left`): every nonzero left module has a simple submodule, and
  the socle of a linearly compact module is of finite length and essential, so descending chains
  stop (`IsLinearlyCompact.isArtinian_of_isRightTNilpotent`). -/

variable {R : Type u} [Ring R]

/-- Left-handed `T_100098`: left linearly compact ∧ (right-handed) T-nilpotent radical
`P_97.right` ⟹ left Artinian. -/
theorem T_100098_left : P_170.left R ∧ P_97.right R → P_63.left R := by
  rintro ⟨hlc, hT⟩
  have h : IsLinearlyCompact R R := hlc
  have := isSemisimpleRing_quotient_jacobson h
  exact h.isArtinian_of_isRightTNilpotent
    (isRightTNilpotent_of_isLeftTNilpotent_op (isLeftTNilpotent_iff_old.mpr hT))

/-- Left-handed `T_100098_2`: left linearly compact ∧ `P_97.left` ⟹ left Artinian. -/
theorem T_100098_2_left : P_170.left R ∧ P_97.left R → P_63.left R := by
  rintro ⟨hlc, hT⟩
  have h : IsLinearlyCompact R R := hlc
  have hss := isSemisimpleRing_quotient_jacobson h
  have hnoeth : IsNoetherianRing R :=
    h.isNoetherian_of_isLeftTNilpotent hss (isLeftTNilpotent_iff_old.mpr hT)
  have : IsSemiprimaryRing R :=
    ⟨hss, Levitzki.isNilpotent_jacobson fun _ ha =>
      TauCeti.IsLeftTNilpotent.isNilpotent (isLeftTNilpotent_iff_old.mpr hT) ha⟩
  exact IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp hnoeth

/-- **T_100098, first row, generalized** (derivable, no LOG row; sides `3, 3 ⟹ 3`): *right linearly compact ∧
right T-nilpotent radical ⟹ right Artinian*. -/
theorem T_100098_2 : P_170.right R ∧ P_97.right R → P_63.right R :=
  T_100098_2_left (R := Rᵐᵒᵖ)

/-- **T_100098, second row, generalized** (`LOG.yaml`, sides `3, 2 ⟹ 3`): *right linearly compact ∧
left T-nilpotent radical ⟹ right Artinian*. -/
@[dart_ring_theorem]
theorem T_100098 : P_170.right R ∧ P_97.left R → P_63.right R := fun ⟨hlc, hT⟩ =>
  T_100098_left (R := Rᵐᵒᵖ) ⟨hlc, (RingProperty.left_iff_right_op R).mp hT⟩

/-- **T_100098, first row as proposed** (Lam, *Exercises in Modules and Rings* Ex. 19.30): *right
linearly compact ∧ right perfect ⟹ right Artinian*. -/
theorem T_100098_perfect : P_170.right R ∧ P_82.right R → P_63.right R :=
  fun ⟨hlc, hperf⟩ => T_100098_2 ⟨hlc, hperf.2⟩

/-- **T_100098, second row as proposed**: *right linearly compact ∧ left perfect ⟹ right Artinian*. -/
theorem T_100098_2_perfect : P_170.right R ∧ P_82.left R → P_63.right R :=
  fun ⟨hlc, hperf⟩ => T_100098 ⟨hlc, hperf.2⟩

end DartLean
