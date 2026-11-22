module

public import DartLean.Slop.RingTheorems.T_100165
public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.Slop.RingProperties.P_97.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100478` — PI, top regular, T-nilpotent radical ⟹ max ring

**Citation.**  E. P. Armendariz and J. W. Fisher, *Regular P.I.-rings*, Proc. Amer. Math. Soc. 39
(1973), no. 2, 247–251, **Theorem 2(a)**: for a P.I.-ring `R`, if `R ⧸ J(R)` is von Neumann
regular and `J(R)` is left T-nilpotent, then every left `R`-module has a maximal submodule.

**Proof.**  `Q = R ⧸ J` is semiprime (`MarkovMaxPI.P_11_quotient_jacobson`), PI
(`P_51_of_surjective`) and von Neumann regular, hence π-regular, so it satisfies Markov's
condition (4) (`MarkovMaxPI.centerRegularQuot_of_P_46`); Markov's core theorem
(`MarkovMaxPICore.coreMax`, V. T. Markov, *On B-rings with a polynomial identity*, Trudy Sem.
Petrovsk. 7 (1981) 232–238, Lemma 2.5) makes `Q` left max.  With `J` left T-nilpotent the second
max theorem (`MarkovMaxPI.P_148_left_of_quotient_jacobson`, Bass) lifts this to `R`.  (The paper
instead uses that simple modules over a regular PI ring are injective.)

**Generalization over the entry.**  (1) The T-nilpotence hypothesis may be on either side: for a
PI ring left and right T-nilpotence of `J` coincide (`P_97_right_iff_left_of_P_51`, Markov 1981
Prop. 1.7).  (2) The conclusion is two-sided (`T_100165`: PI left max ⟺ right max).  Both go
beyond the cited Theorem 2(a), which is one-sided. -/

variable {R : Type u} [Ring R]

/-- PI ∧ top regular ∧ left T-nilpotent radical ⟹ left max (Armendariz–Fisher Thm 2(a)). -/
theorem P_148_left_of_P_51_of_P_31_of_P_97_left (h51 : P_51 R) (h31 : P_31 R)
    (h97 : P_97.left R) : P_148.left R := by
  have h46 : P_46 (R ⧸ Ring.jacobson R) := fun a => by
    obtain ⟨y, hy⟩ := h31 a
    exact ⟨y, 1, one_pos, by simpa using hy.symm⟩
  exact MarkovMaxPI.P_148_left_of_quotient_jacobson
    (MarkovMaxPICore.coreMax _ MarkovMaxPI.P_11_quotient_jacobson
      (P_51_of_surjective _ Ideal.Quotient.mk_surjective h51)
      (MarkovMaxPI.centerRegularQuot_of_P_46 h46)) h97

/-- **T_100478**: a PI ring (`PROP_000051`) that is top regular (`PROP_000031`) with T-nilpotent
Jacobson radical (`PROP_000097`, left or right) is a max ring (`PROP_000148`) on both sides.
The entry is the case `P_97.left`, conclusion `P_148.left`. -/
@[dart_ring_theorem]
theorem T_100478 :
    P_51 R ∧ P_31 R ∧ (P_97.left R ∨ P_97.right R) → P_148.left R ∧ P_148.right R :=
  fun ⟨h51, h31, h97⟩ => by
  have hl : P_97.left R := h97.elim id (P_97_right_iff_left_of_P_51 h51).mp
  have hmax := P_148_left_of_P_51_of_P_31_of_P_97_left h51 h31 hl
  exact ⟨hmax, ((and_congr_right_iff.mp T_100165 h51)).mpr hmax⟩

end DartLean
