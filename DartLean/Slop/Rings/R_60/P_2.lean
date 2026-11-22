module

public import DartLean.RingProperties.P_2.Def
public import DartLean.Slop.Rings.R_60.Def
public import DartLean.Slop.Rings.R_60.P_23

@[expose] public section

namespace DartLean

/-! ## `R_60` is not a division ring (`¬ PROP_000002`)

`R_60 prm` is a domain (`Slop/Rings/R_60/Def.lean`).  The monomial `Xᵍ` for `g = gen prm 0 ≠ 0`
is a nonzero non-unit: it is nonzero in the ambient algebra (`AddMonoidAlgebra.single_ne_zero`),
hence nonzero in the localization `R_60 prm` (`algebraMap_injective`); it is not a unit because
its constant term is `0` (`constTerm_mono`), so it lies in the maximal ideal `ker(constTerm)`
rather than in the localizing set `T` (`IsLocalization.isUnit_to_map_iff`).

Combined with `R_60` already being proved a domain (`P_8`), this one fact lets DaRT's rule base
derive both `DIM_000002` cells (`∞` on each side, the right one free by commutativity) itself —
they are not proved by hand here. -/

theorem R_60.mono_ne_zero (prm : R_60.Param) (m : ℚ≥0) : R_60.mono prm m ≠ 0 := by
  rw [R_60.mono, AddMonoidAlgebra.of'_apply]
  exact AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero

/-- The witness element `X^{gen prm 0} ∈ S prm`. -/
noncomputable def R_60.witness (prm : R_60.Param) : R_60.S prm :=
  ⟨R_60.mono prm (R_60.gen prm 0), R_60.mono_mem_S (R_60.gen_mem_M prm 0)⟩

theorem R_60.witness_ne_zero (prm : R_60.Param) : R_60.witness prm ≠ 0 := by
  intro h
  exact R_60.mono_ne_zero prm (R_60.gen prm 0) (Subtype.ext_iff.mp h)

theorem R_60.algebraMap_witness_ne_zero (prm : R_60.Param) :
    algebraMap (R_60.S prm) (R_60 prm) (R_60.witness prm) ≠ 0 := by
  intro h
  exact R_60.witness_ne_zero prm
    (R_60.algebraMap_injective prm (by simpa using h))

theorem R_60.algebraMap_witness_not_isUnit (prm : R_60.Param) :
    ¬ IsUnit (algebraMap (R_60.S prm) (R_60 prm) (R_60.witness prm)) := by
  have h : IsLocalization (RingHom.ker (R_60.constTerm prm)).primeCompl (R_60 prm) :=
    R_60.T_eq_primeCompl prm ▸ (inferInstance : IsLocalization (R_60.T prm) (R_60 prm))
  rw [IsLocalization.AtPrime.isUnit_to_map_iff (R_60 prm) (RingHom.ker (R_60.constTerm prm)),
    ← R_60.T_eq_primeCompl, R_60.mem_T_iff]
  have hc : R_60.constTerm prm (R_60.witness prm) = 0 := by
    change R_60.constTerm prm ⟨R_60.mono prm (R_60.gen prm 0), _⟩ = 0
    rw [R_60.constTerm_mono (R_60.gen_mem_M prm 0)]
    simp [R_60.gen_ne_zero prm 0]
  simp [hc]

@[dart_ring_property]
theorem not_P_2_R_60 (prm : R_60.Param) : ¬ P_2 (R_60 prm) := fun h =>
  R_60.algebraMap_witness_not_isUnit prm
    (h.forall_isUnit _ (R_60.algebraMap_witness_ne_zero prm))

end DartLean
