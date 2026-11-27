module

public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.Excellence.ExcellenceRulesBasic
public import DartLean.Slop.Excellence.NotJ2Constructions

@[expose] public section

universe u

namespace DartLean

/-! # `T_100394` — a countable commutative π-regular J-2 ring is Artinian

**Citation.** No published source identified; the argument is this project's own.

**Proof.** `R` is zero-dimensional, so it has finitely many maximal ideals (BOOL)
and `R → R_𝔪` is surjective.  Each `R_𝔪` is a countable zero-dimensional local J-2 ring.  If its
maximal ideal were not finitely generated, enumerate it as `t₀, t₁, …` and put
`J n = (t₀, …, t_{n-1})`: `R_𝔪[y] ⧸ (J_n Q_0 ⋯ Q_n)` (`Q` = Euclid's sequence of pairwise
comaximal monic polynomials) has non-open regular locus (NN,
`NotJ2.fg_maximalIdeal_of_isJ2_of_countable`).  So `R_𝔪` is Noetherian (Cohen), hence `R` is
Noetherian and zero-dimensional, i.e. Artinian (`NotJ2.isArtinianRing_of_isJ2_of_forall`).

**Generalization.** The proof uses π-regularity only through "zero-dimensional"; in the NN
construction the countability of `R` is used only to write each `𝔪R_𝔪` as a countable union of
finitely generated ideals. -/

/-- **`T_100394`**: "ring is $\pi$-regular AND ring is countable AND ring is J-2 ===> ring is
Artinian on the left and right" (J-2 is commutative-only, so `R` is commutative). -/
@[dart_ring_theorem]
theorem T_100394 {R : Type u} [Ring R] (h : P_46 R ∧ P_149 R ∧ P_134 R) :
    P_63.left R ∧ P_63.right R := by
  obtain ⟨hpi, hcount, ⟨hc, hJ⟩⟩ := h
  have hc' : IsMulCommutative R := hc
  let _ : CommRing R := IsMulCommutative.instCommRing
  have := ExcellenceRulesBasic.krullDimLE_zero_of_piRegular (R := R) hpi
  have : Countable R := hcount
  have hart : IsArtinianRing R := by
    refine NotJ2.isArtinianRing_of_isJ2_of_forall hJ fun P _ => ?_
    have hmin : P ∈ minimalPrimes R := Ideal.mem_minimalPrimes_of_krullDimLE_zero P
    have : Ring.KrullDimLE 0 (Localization.AtPrime P) :=
      Ring.KrullDimLE.of_isLocalization P hmin _
    have : Countable (Localization.AtPrime P) :=
      (NotJ2.algebraMap_localization_surjective P).countable
    exact NotJ2.isNoetherianRing_of_fg_maximalIdeal
      (NotJ2.fg_maximalIdeal_of_isJ2_of_countable (hJ.of_isLocalization P.primeCompl _))
  exact ⟨hart, (RingEquiv.toOpposite R).isArtinianRing⟩

end DartLean
