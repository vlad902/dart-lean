module

public import DartLean.Slop.Endomorphism.EndRankOneSocle

@[expose] public section

namespace DartLean

/-! # Rank-one maps generate minimal one-sided ideals inside a subring

`EndRankOneSocle.isAtom_span_smulRight` proves that `ψ.smulRight u` generates a minimal left ideal
of the *full* ring `End_K(ι →₀ K)`, and `isAtom_span_of_rankOne` does the subring version but only
for the **column-form** rank-one maps `rankOne i w`.  Rings such as `RING_000070` (eventually
Toeplitz column-finite matrices) contain *every* rank-one map `ψ.smulRight u` with `u` finitely
supported — including those whose "row" `ψ` is not a coordinate functional — and the socle argument
for them needs the general form, since a finite-rank matrix need not be a finite sum of
column-supported ones.

Both one-sided versions are proved: the left ideal `S ρ` and (in `Sᵐᵒᵖ`) the right ideal `ρ S`. -/

namespace EndFinsupp

section SubringAtom

variable {K ι : Type*} [Field K] {S : Type*} [Ring S] (φ : S →+* Module.End K (ι →₀ K))

/-- **A rank-one map generates a minimal left ideal of any subring containing all rank-one
maps.** -/
theorem isAtom_span_smulRight_sub (hinj : Function.Injective φ)
    (hrange : ∀ (θ : (ι →₀ K) →ₗ[K] K) (w : ι →₀ K), θ.smulRight w ∈ Set.range φ)
    {ρ : S} {ψ : (ι →₀ K) →ₗ[K] K} {u : ι →₀ K} (hψ : ψ ≠ 0) (hu : u ≠ 0)
    (hρ : φ ρ = ψ.smulRight u) : IsAtom (Ideal.span ({ρ} : Set S)) := by
  refine isAtom_span_singleton (fun hc => ?_) (fun y hy hy0 => ?_)
  · rw [hc, map_zero] at hρ
    exact smulRight_ne_zero hψ hu hρ.symm
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hy
    have hφy : φ y = ψ.smulRight (φ c u) := by
      rw [← hc, smul_eq_mul, map_mul, hρ, mul_smulRight]
    have hcu : φ c u ≠ 0 := by
      intro h
      refine hy0 (hinj ?_)
      rw [hφy, h, map_zero]
      exact LinearMap.ext fun v => by simp
    obtain ⟨θ, hθ⟩ := exists_linearMap_apply_eq_one hcu
    obtain ⟨d, hd⟩ := hrange θ u
    refine Submodule.mem_span_singleton.2 ⟨d, hinj ?_⟩
    rw [smul_eq_mul, map_mul, hd, hφy, mul_smulRight, LinearMap.smulRight_apply, hθ, one_smul, hρ]

/-- **A rank-one map generates a minimal right ideal**, stated as an atom in `Sᵐᵒᵖ`. -/
theorem isAtom_span_smulRight_sub_op (hinj : Function.Injective φ)
    (hrange : ∀ (θ : (ι →₀ K) →ₗ[K] K) (w : ι →₀ K), θ.smulRight w ∈ Set.range φ)
    {ρ : S} {ψ : (ι →₀ K) →ₗ[K] K} {u : ι →₀ K} (hψ : ψ ≠ 0) (hu : u ≠ 0)
    (hρ : φ ρ = ψ.smulRight u) :
    IsAtom (Ideal.span ({MulOpposite.op ρ} : Set Sᵐᵒᵖ)) := by
  refine isAtom_span_singleton (fun hc => ?_) (fun y hy hy0 => ?_)
  · have hρ0 : ρ = 0 := MulOpposite.op_injective (by rw [hc, MulOpposite.op_zero])
    rw [hρ0, map_zero] at hρ
    exact smulRight_ne_zero hψ hu hρ.symm
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hy
    have hyunop : y.unop = ρ * c.unop := by
      have := congrArg MulOpposite.unop hc
      simpa [smul_eq_mul] using this.symm
    have hφy : φ y.unop = (ψ.comp (φ c.unop)).smulRight u := by
      rw [hyunop, map_mul, hρ, smulRight_mul]
    have hne : ψ.comp (φ c.unop) ≠ 0 := by
      intro h
      refine hy0 (MulOpposite.unop_injective (hinj ?_))
      rw [hφy, h, MulOpposite.unop_zero, map_zero]
      exact LinearMap.ext fun v => by simp
    obtain ⟨w, hw⟩ := exists_apply_eq_one_of_ne_zero hne
    obtain ⟨d, hd⟩ := hrange ψ w
    refine Submodule.mem_span_singleton.2 ⟨MulOpposite.op d, MulOpposite.unop_injective (hinj ?_)⟩
    have huno : (MulOpposite.op d • y).unop = y.unop * d := by
      simp [smul_eq_mul]
    rw [huno, map_mul, hd, hφy, smulRight_mul, MulOpposite.unop_op, hρ]
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.smulRight_apply, LinearMap.comp_apply]
    congr 1
    rw [map_smul, map_smul, smul_eq_mul, show ψ (φ (MulOpposite.unop c) w) = 1 from hw, mul_one]

end SubringAtom

end EndFinsupp

end DartLean
