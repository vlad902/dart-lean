module

public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Dimension.AlmostDedekindDimOne
public import DartLean.Slop.CommutativeAlgebra.GoldmanDimension
public import DartLean.Slop.RingProperties.P_153.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100690` — commutative ∧ almost Dedekind domain ∧ ¬Jacobson ⟹ Goldman domain

**Proof.**  The standard G-domain argument; no literature source is known for this exact
statement, so this is this project's own proof.  A field is Jacobson, so `D` is an almost
Dedekind domain that is not a field: every localization at a maximal ideal is a DVR, hence `D` has
Krull dimension `≤ 1` (`AlmostDedekindDim.krullDimLE_one_of_forall_dvr`).  A maximal ideal equals its
own Jacobson radical, so the prime `Q` with `jac Q ≠ Q` witnessing ¬Jacobson is not maximal, hence
`Q = (0)`, and `J(D) = jac (0) ≠ 0`.  A nonzero `u ∈ J(D)` lies in every nonzero prime (all are
maximal), which makes `D` a Goldman domain (`P_145_of_dimensionLEOne_of_mem_jacobson`).

**Generalization.**  Only "domain of Krull dimension `≤ 1`" is used, not the DVR localizations:
`T_100690_of_krullDimLE_one` proves *domain ∧ dim ≤ 1 ∧ ¬Jacobson ⟹ Goldman domain*.
-/

namespace AlmostDedekindGoldman

variable {R : Type u} [CommRing R] [IsDomain R]

/-- **A non-Jacobson domain of Krull dimension `≤ 1` is a Goldman domain.** -/
theorem P_145_of_krullDimLE_one_of_not_isJacobsonRing [Ring.KrullDimLE 1 R]
    (hJ : ¬ IsJacobsonRing R) : P_145 R := by
  have : Ring.DimensionLEOne R := ⟨fun hne hp ↦ hp.isMaximal_of_ne_bot hne⟩
  rw [isJacobsonRing_iff_prime_eq] at hJ
  push Not at hJ
  obtain ⟨Q, hQ, hQne⟩ := hJ
  have hQ0 : Q = ⊥ := by
    by_contra h0
    have := Ring.DimensionLEOne.maximalOfPrime h0 hQ
    exact hQne Ideal.jacobson_eq_self_of_isMaximal
  subst hQ0
  have hlt : (⊥ : Ideal R) < (⊥ : Ideal R).jacobson := lt_of_le_of_ne Ideal.le_jacobson hQne.symm
  obtain ⟨u, hu, hu0⟩ := IsConcreteLE.exists_of_lt hlt
  refine P_145_of_dimensionLEOne_of_mem_jacobson u (by simpa using hu0) ?_
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro I hI
  rw [Ideal.jacobson, Submodule.mem_sInf] at hu
  exact hu I ⟨bot_le, hI⟩

end AlmostDedekindGoldman

/-- **Generalized T_100690**: a commutative domain of Krull dimension `≤ 1` that is not Jacobson is a
Goldman domain. -/
theorem T_100690_of_krullDimLE_one {R : Type u} [CommRing R] [IsDomain R] [Ring.KrullDimLE 1 R]
    (hJ : ¬ P_125 R) : P_145 R :=
  AlmostDedekindGoldman.P_145_of_krullDimLE_one_of_not_isJacobsonRing
    fun h => hJ ⟨inferInstance, h⟩

/-- **T_100690** (matching `T_100690/LOG.yaml`, side codes `0:1 ∧ 0:153 ∧ ¬0:125 ⟹ 0:145`):
*commutative ∧ almost Dedekind domain ∧ ¬Jacobson ⟹ Goldman domain.* -/
@[dart_ring_theorem]
theorem T_100690 {R : Type u} [Ring R] : P_1 R ∧ P_153 R ∧ ¬ P_125 R → P_145 R := by
  rintro ⟨h1, ⟨hc, hdom, hfield | hloc⟩, hJ⟩
  · exfalso
    let _ : CommRing R := IsMulCommutative.instCommRing
    let _ : Field R := hfield.toField
    exact hJ ⟨hc, inferInstance⟩
  · let _ : CommRing R := IsMulCommutative.instCommRing
    have : Ring.KrullDimLE 1 R := AlmostDedekindDim.krullDimLE_one_of_forall_dvr hloc
    exact AlmostDedekindGoldman.P_145_of_krullDimLE_one_of_not_isJacobsonRing
      fun h => hJ ⟨hc, h⟩

end DartLean
