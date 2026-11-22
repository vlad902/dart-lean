module

public import DartLean.Slop.RingProperties.P_129.Def
public import DartLean.Slop.CommutativeAlgebra.CompleteIntersectionDimOne
public import DartLean.Slop.Rings.R_128.NotJapanese

@[expose] public section

open IsLocalRing

namespace DartLean

/-! # `RING_000128 × PROP_000129` (local complete intersection): **has**

`R = C_M` is a one-dimensional Noetherian local domain (Reid's Theorem (iii)) with
`𝔪 = (2, x₀)` (`R_128.maximalIdeal_eq_span`), so `μ(𝔪) ≤ 2`; `μ(𝔪) ≤ 1` would make `R` a DVR,
hence integrally closed, contradicting Reid's Theorem (iv) (`R_128.not_module_finite_integralClosure`).
So `μ(𝔪) = 2` and `CIDimOne.isCompleteIntersectionLocalRing_of_dim_one` applies.  (The source's
route — `R ⧸ 2R = 𝔽₂[e]/(e²)` and lifting along the nonzerodivisor `2` — is replaced by a direct
argument on the Cohen presentation of the completion.) -/

/-- **`RING_000128` is a local complete intersection.** -/
@[dart_ring_property]
theorem P_129_R_128 (prm : R_128.Param) : P_129 (R_128 prm) := by
  have : IsNoetherianRing (R_128 prm) := P_64_left_R_128 prm
  dsimp [P_129]
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  refine CIDimOne.isCompleteIntersectionLocalRing_of_dim_one (((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans (R_128_krullDim_eq prm))) ?_
  have hm0 : maximalIdeal (R_128 prm) ≠ ⊥ := by
    rw [R_128.maximalIdeal_eq_span]
    intro h
    have : (2 : R_128 prm) ∈ (⊥ : Ideal (R_128 prm)) := h ▸ Ideal.subset_span (by simp)
    rw [Ideal.mem_bot] at this
    have h2 := congrArg (R_128.emb prm) this
    rw [map_ofNat, map_zero] at h2
    exact two_ne_zero h2
  have hle : (maximalIdeal (R_128 prm)).spanFinrank ≤ 2 := by
    rw [R_128.maximalIdeal_eq_span]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans ?_
    exact (Set.ncard_insert_le _ _).trans (by simp)
  have hne0 : (maximalIdeal (R_128 prm)).spanFinrank ≠ 0 := by
    rw [Ne, Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal _).fg_of_isNoetherianRing]
    exact hm0
  have hne1 : (maximalIdeal (R_128 prm)).spanFinrank ≠ 1 := by
    rw [Ne, Submodule.spanFinrank_eq_one_iff]
    rintro ⟨hprin, -⟩
    have hic' : IsIntegrallyClosed (R_128 prm) ∧ ∀ P : Ideal (R_128 prm), P ≠ ⊥ → P.IsPrime →
        P = maximalIdeal (R_128 prm) :=
      ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R_128 prm)).out 5 4).mp hprin
    have hic : IsIntegrallyClosed (R_128 prm) := hic'.1
    apply R_128.not_module_finite_integralClosure (prm := prm)
    rw [IsIntegrallyClosed.integralClosure_eq_bot]
    infer_instance
  omega

end DartLean
