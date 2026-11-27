module

public import DartLean.Slop.FPF.LeftPIRRightFPFPrime
public import DartLean.Slop.FPF.LeftPIRRightFPFPrimary
public import DartLean.Slop.Divisibility.LeftPIRCoherent
public import DartLean.Slop.NewMetaProperties.MP_100001
public import DartLean.Slop.RingProperties.P_66.Meta
public import DartLean.RingTheorems.T_8
public import DartLean.Slop.RingTheorems.T_94
public import DartLean.Slop.RingTheorems.T_162
public import DartLean.Slop.RingTheorems.T_106
public import DartLean.Slop.RingTheorems.T_49
public import DartLean.Slop.RingTheorems.T_221
public import DartLean.Slop.RingTheorems.T_120
public import DartLean.Slop.RingTheorems.T_100836
public import DartLean.Slop.RingTheorems.T_101296
public import DartLean.Slop.RingTheorems.T_101202
public import DartLean.Slop.RingTheorems.T_551
public import DartLean.Slop.RingTheorems.T_552
public import DartLean.Slop.RingTheorems.T_100171
public import DartLean.Slop.RingTheorems.T_100870
public import DartLean.Slop.RingTheorems.T_100353

@[expose] public section

universe u

namespace DartLean

/-! # `T_101385` — left PIR ∧ right FPF ⟹ right PIR

**Source.** No published source is known.  The domain case is `T_100826`
(Beauregard 1988).

**Proof.**  By Johnson's decomposition (A. V. Jategaonkar, *Left Principal Ideal Rings*, LNM 123
(1970), II.4.1–4.2; `PIRSocleFactor.exists_primary_decomposition`) a left PIR `R` is a finite
product of primary left PIRs `B` (a nilpotent two-sided `W` with `B ⧸ W` prime).  Right FPF passes
to the factors (`MP_100001_P_79`) and right PIR comes back from them (`MP_5_P_66`).
1. *`W = 0`, `B` prime* (`DartLean/Slop/FPF/LeftPIRRightFPFPrime.lean`).  `B` is right Ore, right
   nonsingular (`T_606`, `T_253`, `T_100738`) and right bounded (right FPF); every nonzero
   two-sided ideal is `B a = a B` with `a` regular, each prime factor ring `B ⧸ P` is simple
   Artinian, and Noetherian induction on two-sided ideals makes every `B ⧸ I` (`I ≠ 0`) right
   Noetherian; with right boundedness, `B` is right Noetherian.  It is right Bézout (`T_100353`),
   hence a right PIR (`T_49`).
2. *`W ≠ 0`* (`DartLean/Slop/FPF/LeftPIRRightFPFPrimary.lean`).  The top power `T = Wᵏ` is a
   module over the classical quotient ring `Q` of `B ⧸ W`; if `B ⧸ W ≠ Q`, a `D`-lattice in `T`
   (`DartLean/Slop/FPF/DivisibleLattice.lean`) gives a faithful cyclic right module that is not a
   generator.  So `B ⧸ W` is simple Artinian and `B` is left Artinian; then the DaRT rules
   `T_8`, `T_94`, `T_162`, `T_106`, `T_100836`, `T_101296`, `T_101202`, `T_551`, `T_552`,
   `T_100171`, `T_100870` and `T_221` give right PIR.
-/

open MulOpposite

variable {R : Type u} [Ring R]

/-- A left Artinian left PIR that is right FPF is a right PIR (a chain of existing rules). -/
theorem T_101385.P_66_right_of_artinian (h66 : P_66.left R) (h79 : P_79.{u}.right R)
    (h63 : P_63.left R) : P_66.right R := by
  have h20 := T_8 (R := R) (Or.inl h63)
  obtain ⟨h82l, h82r⟩ := T_94 (R := R) h20
  have h88r : P_88.right R := T_162 (R := Rᵐᵒᵖ) h82r
  have h25 := T_106 (R := R) (Or.inl h82l)
  obtain ⟨h64l, h67l⟩ := (T_49 (R := R)).mp h66
  have h86l := T_10 (R := R) h64l
  have h89l := ((T_116_mirror (R := R)).mp h86l).1
  have h90r := (T_120_mirror (R := R)).mp h89l
  have h77l := T_100836 (R := R) ⟨h25, h67l⟩
  have h107l := T_101296_mirror (R := R) ⟨h77l, h79, h90r⟩
  have h107r := T_101202 (R := R) ⟨h66, h107l⟩
  have h101r := T_552 (R := R) (T_551 (R := R) h82l)
  have h95l := (T_100171 (R := R) ⟨h25, h107r, h101r⟩).2.1
  have h67r := (T_100870 (R := R) ⟨h25, h67l, h95l⟩).1
  exact (T_221 (R := Rᵐᵒᵖ)).mpr ⟨h88r, h67r⟩

/-- A prime left PIR that is right FPF is a right PIR. -/
theorem T_101385.P_66_right_of_prime (h66 : P_66.left R) (h79 : P_79.{u}.right R)
    (h9 : P_9 R) : P_66.right R := by
  have : IsPrincipalIdealRing R := h66
  obtain ⟨h64l, h67l⟩ := (T_49 (R := R)).mp h66
  have h86l := T_10 (R := R) h64l
  have h86r := (T_606 (R := R) ⟨h9, h79⟩).2
  have h11 := T_29 (R := R) h9
  have h73r := ((T_253 (R := R)).mpr ⟨h86r, h11⟩).2.1
  have h85r := ((T_116 (R := R)).mp h86r).2
  have h89l := ((T_116_mirror (R := R)).mp h86l).1
  have h94r := (T_100738 (R := R) ⟨h79, h85r, h89l⟩).2
  by_cases hnt : Nontrivial R
  · have hnoeth : IsNoetherianRing Rᵐᵒᵖ := LPIRFPFPrime.isNoetherianRing_op h9
      (fun x s hs => PIRPrimaryOre.exists_of_P_94_right h94r x s hs)
      (LPIRFPFPrime.exists_core h79 h73r)
    have h67r : P_67.right R := T_100353 (R := Rᵐᵒᵖ)
      ⟨(SymmetricRingProperty.symmetric_iff' R P_11).mp h11, h86r,
        (RingProperty.left_iff_right_op R).mp h67l⟩
    exact (T_49 (R := Rᵐᵒᵖ)).mpr ⟨hnoeth, h67r⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton Rᵐᵒᵖ := inferInstance
    exact ⟨fun I => ⟨⟨0, Subsingleton.elim _ _⟩⟩⟩

/-- **T_101385**: a left principal ideal ring that is right FPF is a right principal ideal ring. -/
@[dart_ring_theorem]
theorem T_101385 : P_66.left R ∧ P_79.{u}.right R → P_66.right R := by
  rintro ⟨h66, h79⟩
  have : IsPrincipalIdealRing R := h66
  by_cases hnt : Nontrivial R
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton Rᵐᵒᵖ := inferInstance
    exact ⟨fun I => ⟨⟨0, Subsingleton.elim _ _⟩⟩⟩
  obtain ⟨ι, hfin, T, hT, ⟨φ⟩, hprim⟩ := PIRSocleFactor.exists_primary_decomposition (R := R)
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact one_ne_zero (φ.injective (Subsingleton.elim _ _))
  refine LeftPIRCoherent.right_of_ringEquiv φ.symm
    (LeftPIRCoherent.right_pi MP_5_P_66 fun i => ?_)
  have h79i : P_79.{u}.right (R ⧸ T i) :=
    LeftPIRCoherent.right_of_pi MP_100001_P_79 (LeftPIRCoherent.right_of_ringEquiv φ h79) i
  have : IsPrincipalIdealRing (R ⧸ T i) :=
    IsPrincipalIdealRing.of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨W, hW2, ⟨s, hs⟩, hWprime⟩ := hprim i
  by_cases hW : W = ⊥
  · subst hW
    refine T_101385.P_66_right_of_prime this h79i fun a b hab => ?_
    simpa using hWprime a b (by simpa using hab)
  · exact T_101385.P_66_right_of_artinian this h79i
      (LPIRFPFPrimary.isArtinianRing_of_P_79_right h79i W hs hW hWprime)

/-- Mirror of **T_101385**: a right PIR that is left FPF is a left PIR. -/
theorem T_101385_left : P_66.right R ∧ P_79.{u}.left R → P_66.left R := by
  rintro ⟨h66, h79⟩
  exact (RingProperty.left_iff_right_op R).mpr
    (T_101385 (R := Rᵐᵒᵖ) ⟨h66, (RingProperty.left_iff_right_op R).mp h79⟩)

end DartLean
