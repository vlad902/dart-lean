module

public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.CommutativeAlgebra.NishimuraKrull
public import DartLean.Slop.RingTheorems.T_285

@[expose] public section

universe u

namespace DartLean

/-! # `T_100186` — a Krull domain of dimension `≤ 1` is a Dedekind domain

**Citation** (`T_100186/CITE.yaml`): H. Matsumura, *Commutative Ring Theory*, Cambridge (1986),
Theorem 12.5, p. 89 (a one-dimensional Krull domain is a Dedekind domain; more precisely
Matsumura: *a Noetherian domain of dimension 1 is Krull iff normal iff Dedekind*, and a Krull
domain of dimension 1 is Noetherian).

**Proof.**  Dedekind = Noetherian + `dim ≤ 1` + integrally closed domain.
* integrally closed: a Krull domain is a normal domain (`T_285`);
* `dim ≤ 1`: given;
* Noetherian: by Nishimura's theorem (`Nishimura.isNoetherianRing_of_isKrullDomainPred`,
  `DartLean/Slop/CommutativeAlgebra/NishimuraKrull.lean`) it suffices that `R ⧸ P` is Noetherian for every height-one
  prime `P`; in dimension `≤ 1` such a `P` is a nonzero prime, hence maximal, so `R ⧸ P` is a
  field.

**Statement vs entry:** generalized from `DIM_000001 = 1` to `≤ 1` (`T_100186_le_one`); the row
form `T_100186` is the `= 1` instance.  (The `dim = 0` case is a field, already covered by DaRT.) -/

/-- **A Krull domain of Krull dimension `≤ 1` is a Dedekind domain.** -/
theorem isDedekindDomain_of_isKrullDomainPred (R : Type u) [CommRing R] [IsDomain R]
    (hK : IsKrullDomainPred R) (hdim : ringKrullDim R ≤ 1) : IsDedekindDomain R := by
  have hle : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by exact_mod_cast hdim)
  have hmax := (Ring.krullDimLE_one_iff_of_noZeroDivisors (R := R)).mp hle
  have hnoeth : IsNoetherianRing R := by
    refine Nishimura.isNoetherianRing_of_isKrullDomainPred hK fun P hP hht => ?_
    have : P.IsMaximal := hmax P (Ideal.ne_bot_of_height_eq_one hht) hP
    let _ : Field (R ⧸ P) := Ideal.Quotient.field P
    infer_instance
  have hic : IsIntegrallyClosed R := by
    have h := T_285 (R := R) ⟨inferInstance, inferInstance, hK⟩
    obtain ⟨_, _, hic⟩ := h
    exact hic
  exact { maximalOfPrime := fun h0 hp => hmax _ h0 hp }

variable {R : Type u} [Ring R]

/-- **T_100186, uniform form**: Krull domain ∧ classical Krull dimension `≤ 1` ⟹ Dedekind domain. -/
theorem T_100186_le_one (h130 : P_130 R) (hdim : ringClassicalKrullDim R ≤ 1) : P_111 R := by
  dsimp only [P_130, P_111, SymmetricRingProperty.coe_apply] at *
  obtain ⟨hcomm, hdom, hK⟩ := h130
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hcomm, isDedekindDomain_of_isKrullDomainPred R hK ?_⟩
  rwa [← ringClassicalKrullDim_eq_ringKrullDim]

/-- **T_100186** (DaRT side codes `0 ⟹ 0`): *Krull domain ∧ Krull dimension (classical) `= 1` ⟹
Dedekind domain*. -/
@[dart_ring_theorem]
theorem T_100186 : P_130 R ∧ ringClassicalKrullDim R = 1 → P_111 R := fun ⟨h, hdim⟩ =>
  T_100186_le_one h hdim.le

end DartLean
