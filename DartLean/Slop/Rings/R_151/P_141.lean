module

public import DartLean.Slop.Rings.R_151.Ultra
public import DartLean.Slop.Excellence.UltraJ1Transfer

@[expose] public section

open NumberField IsDedekindDomain

namespace DartLean

/-! # `RING_000151` (`𝔸_ℚ`) is not J-1 (`PROP_000141`, **lacks**)

`𝔸_ℚ` surjects onto the ultraproduct `V = ∏_𝒰 𝒪_v` (`R_151.ψ`), and the kernel of `ψ` dies in the
stalk at `ψ⁻¹(P̄)` for every prime `P ⊇ nilGerm 𝒰` of `∏ 𝒪_v`: an adele `a ∈ ker ψ` vanishes on a
set `Z ∈ 𝒰` of places, so it is killed by the finite-adele indicator `e_Z`, and `ψ(e_Z) = [1_Z]`
lies outside `P̄` (`UPi.ind_notMem_of_nilGerm_le`).  So the regular locus of `𝔸_ℚ` near the nil-germ
point looks like that of `∏ 𝒪_v`, which accumulates non-regular points (`PiPrimeOrderJ1`, as for
`R_105`); `UltraJ1.not_isOpen_regularLocus_of_surjective_ultra` packages the transfer. -/

namespace R_151

open UPi

theorem ker_dies (P : Ideal (∀ v, O v)) (hP : P.IsPrime) (hle : nilGerm (R := O) U ≤ P)
    (a : R_151) (ha : ψ a = 0) :
    ∃ (s : R_151) (t : ∀ v, O v), ψ s = UltraJ1.mkN U t ∧ t ∉ P ∧ s * a = 0 := by
  classical
  rw [ψ_apply, Ideal.Quotient.eq_zero_iff_mem, mem_nilGerm] at ha
  set Z : Set Pl := {v | toInt (R_151.equiv a).2 v = 0} ∩ {v | (R_151.equiv a).2 v ∈ OS v}
  have hZ : Z ∈ U := Filter.inter_mem ha (integral_mem _)
  have hzero : ∀ v ∈ Z, (R_151.equiv a).2 v = 0 := by
    rintro v ⟨h1, h2⟩
    rw [← coe_toInt_of_mem h2]
    simp only [Set.mem_ofPred_eq] at h1
    rw [h1]; rfl
  refine ⟨R_151.equiv.symm (0, ofInt (ind O Z)), ind O Z, ?_,
    ind_notMem_of_nilGerm_le hP hle hZ, ?_⟩
  · rw [ψ_apply, RingEquiv.apply_symm_apply, toInt_ofInt]
  · apply R_151.equiv.injective
    rw [map_mul, RingEquiv.apply_symm_apply, map_zero]
    refine Prod.ext (zero_mul _) (FiniteAdeleRing.ext ℚ fun v => ?_)
    change ((ind O Z v : O v) : v.adicCompletion ℚ) * (R_151.equiv a).2 v = 0
    by_cases hv : v ∈ Z
    · rw [hzero v hv, mul_zero]
    · rw [ind_apply_eq_zero hv]; simp

end R_151

open R_151 in
/-- **`𝔸_ℚ` is not J-1**: its regular locus is not open. -/
@[dart_ring_property]
theorem not_P_141_R_151 : ¬ P_141 R_151 := by
  rintro ⟨_, hopen⟩
  exact UltraJ1.not_isOpen_regularLocus_of_surjective_ultra (A := O) ϖ U ϖ_prime
    ϖ_finiteMultiplicity tail_mem ψ ψ_surjective 1
    (fun g h1 => (PiPrimeOrderJ1.Q_isPrime ϖ_prime g).ne_top ((Ideal.eq_top_iff_one _).mpr h1))
    (fun P hP hle _ a ha => ker_dies P hP hle a ha) hopen

end DartLean
