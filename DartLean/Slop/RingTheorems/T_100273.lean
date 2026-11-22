module

public import DartLean.RingProperties.P_54.Def
public import DartLean.Slop.Dimension.AlmostDedekindDimOne
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.RingTheorems.T_404

@[expose] public section

universe u

namespace DartLean

/-! # `T_100273` — an almost Dedekind domain that is not a field is Prüfer of dimension one

**Citation** (`T_100273/CITE.yaml`): R. Gilmer, *Multiplicative Ideal Theory*, Queen's Papers in
Pure and Applied Math. 90 (1992), Theorem 36.5, (1) ⟹ (3) (an almost Dedekind domain is a
one-dimensional Prüfer domain with no idempotent maximal ideals; the last clause is not expressible
in DaRT and is dropped).

**Statement vs entry:** same.  The Prüfer half is DaRT's `LOG_000404` (`T_404`).  The dimension:
every localization at a maximal ideal is a DVR, of dimension `1`, so `dim R ≤ 1`
(`AlmostDedekindDim.krullDimLE_one_of_forall_dvr`), and a domain that is not a field has
dimension `≥ 1`. -/

variable {R : Type u} [Ring R]

/-- **T_100273**: not a field ∧ almost Dedekind domain ⟹ Prüfer domain ∧ classical Krull dimension
`= 1`. -/
@[dart_ring_theorem]
theorem T_100273 : ¬ P_54 R ∧ P_153 R → P_112 R ∧ ringClassicalKrullDim R = 1 := by
  rintro ⟨h54, h153⟩
  refine ⟨T_404 h153, ?_⟩
  dsimp only [P_54, P_153, SymmetricRingProperty.coe_apply] at h54 h153
  obtain ⟨hcomm, hdom, hcase⟩ := h153
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hnf : ¬ IsField R := h54
  have hloc := hcase.resolve_left hnf
  have : Ring.KrullDimLE 1 R := AlmostDedekindDim.krullDimLE_one_of_forall_dvr hloc
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  exact AlmostDedekindDim.ringKrullDim_eq_one_of_krullDimLE_one hnf

end DartLean
