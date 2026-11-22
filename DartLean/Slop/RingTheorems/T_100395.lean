module

public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.RingProperties.P_153.Def
public import DartLean.Slop.RingTheorems.T_405
public import DartLean.Slop.Excellence.NotJ2Constructions

@[expose] public section

universe u

namespace DartLean

/-! # `T_100395` — an almost Dedekind domain that is J-2 is Dedekind

**Citation.** No published source identified; the argument is this project's own.

**Proof.** An almost Dedekind domain has dimension `≤ 1`
(`NotJ2.dimensionLEOne_of_forall_isPrincipalIdealRing`).  For `a ≠ 0` the ring `R ⧸ (a)` is
zero-dimensional and J-2, so it has finitely many primes (BOOL); hence `R` has finite character
(`NotJ2.finite_setOf_isMaximal_mem_of_isJ2`), and with Noetherian localizations it is Noetherian
(Nagata's criterion, `isNoetherianRing_of_finiteCharacter`).  A Noetherian almost Dedekind domain
is Dedekind (`T_405`).

**Generalization.** `NotJ2.isNoetherianRing_of_isJ2_of_dimensionLEOne`: a J-2 domain of
dimension `≤ 1` whose localizations at maximal ideals are Noetherian is Noetherian. -/

/-- **`T_100395`**: almost Dedekind domain ∧ J-2 ⟹ Dedekind domain. -/
@[dart_ring_theorem]
theorem T_100395 {R : Type u} [Ring R] (h : P_153 R ∧ P_134 R) : P_111 R := by
  obtain ⟨⟨hc, hd, hcase⟩, ⟨_, hJ⟩⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hc, ?_⟩
  rcases hcase with hf | hloc
  · let _ := hf.toField
    infer_instance
  · have hpid : ∀ (m : Ideal R) [m.IsMaximal], IsPrincipalIdealRing (Localization.AtPrime m) :=
      fun m hm => (hloc m hm).toIsPrincipalIdealRing
    have : Ring.DimensionLEOne R := NotJ2.dimensionLEOne_of_forall_isPrincipalIdealRing hpid
    have : IsNoetherianRing R := NotJ2.isNoetherianRing_of_isJ2_of_dimensionLEOne hJ
      fun m _ => have := hpid m; inferInstance
    exact T_405.isDedekindDomain_of_almostDedekind hloc

end DartLean
