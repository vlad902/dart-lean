module

public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.Excellence.NotJ2Constructions

@[expose] public section

universe u

namespace DartLean

/-! # `T_100393` — a max ring that is J-2 is Artinian

**Source** (extended here, so not the rule's citation): R. M. Hamsher, *Commutative rings over which every module has
a maximal submodule*, Proc. Amer. Math. Soc. 18 (1967) 1133–1137, Theorem, p. 1135 (a commutative
max ring has `R ⧸ J` von Neumann regular, so it is zero-dimensional).  The J-2 part of the
argument is not in Hamsher.

**Proof.**
* `R` is zero-dimensional: every prime quotient `R ⧸ P` is a semiprime image of a max ring, so it
  is von Neumann regular (`MarkovMaxPI.centerRegularQuot_of_P_148_left`, the formalized part of
  Hamsher's theorem), hence a field (`NotJ2.krullDimLE_zero_of_P_148`).
* So `R` has finitely many maximal ideals (BOOL) and `R → R_𝔪` is surjective; each `R_𝔪` is a
  local zero-dimensional max ring that is J-2.
* `𝔪/𝔪²` is finite-dimensional: otherwise a strictly increasing exhausting chain of subspaces
  pulls back to ideals `𝔪² ⊆ J n ⊊ 𝔪`, and `R_𝔪[y] ⧸ (J_n Q_0 ⋯ Q_n)` has non-open regular
  locus (NN; this replaces the SOC construction of the entry).
* Lift a basis to a finitely generated `I ⊆ 𝔪` with `𝔪 = I + 𝔪²`.  In the max ring `R_𝔪 ⧸ I` the
  maximal ideal `𝔫 = 𝔫²` has no maximal submodule, so `𝔫 = 0` and `𝔪 = I`
  (`NotJ2.maximalIdeal_le_of_P_148`).
* So every `R_𝔪` is Noetherian (Cohen), `R` is Noetherian and zero-dimensional, i.e. Artinian.

No countability is needed (compare `T_100394`).  The statement is exactly the entry. -/

/-- **`T_100393`**: *ring is max ring on the left AND ring is J-2 ===> ring is Artinian on the
left and right.*  Hamsher's commutativity hypothesis is implied by J-2 (`T_101289_11`). -/
@[dart_ring_theorem]
theorem T_100393 {R : Type u} [Ring R] (h : P_148.left R ∧ P_134 R) :
    P_63.left R ∧ P_63.right R := by
  obtain ⟨hmax, ⟨hc, hJ⟩⟩ := h
  have hc' : IsMulCommutative R := hc
  let _ : CommRing R := IsMulCommutative.instCommRing
  have := NotJ2.krullDimLE_zero_of_P_148 (R := R) hmax
  have hart : IsArtinianRing R := by
    refine NotJ2.isArtinianRing_of_isJ2_of_forall hJ fun P _ => ?_
    have hmin : P ∈ minimalPrimes R := Ideal.mem_minimalPrimes_of_krullDimLE_zero P
    have : Ring.KrullDimLE 0 (Localization.AtPrime P) :=
      Ring.KrullDimLE.of_isLocalization P hmin _
    have hJL : IsJ2 (Localization.AtPrime P) := hJ.of_isLocalization P.primeCompl _
    have hmaxL : P_148.left (Localization.AtPrime P) :=
      MarkovMaxPI.P_148_left_of_surjective _ (NotJ2.algebraMap_localization_surjective P) hmax
    have := NotJ2.finite_cotangentSpace_of_isJ2 hJL
    obtain ⟨I, hIfg, hI𝔪, hsup⟩ :=
      NotJ2.exists_fg_sup_sq_of_finite_cotangentSpace (R := Localization.AtPrime P)
    have heq : IsLocalRing.maximalIdeal (Localization.AtPrime P) = I :=
      le_antisymm (NotJ2.maximalIdeal_le_of_P_148 hmaxL I hI𝔪 hsup) hI𝔪
    exact NotJ2.isNoetherianRing_of_fg_maximalIdeal (heq ▸ hIfg)
  exact ⟨hart, (RingEquiv.toOpposite R).isArtinianRing⟩

end DartLean
