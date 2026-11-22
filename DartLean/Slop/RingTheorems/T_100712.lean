module

public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.Completion.IdempotentMaximalCompletion
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

universe u

open IsLocalRing

namespace DartLean

/-! # `T_100712` — analytically unramified ∧ nil radical ⟹ analytically normal

**Proof.**  Elementary; no literature source is known.  `R`
is commutative local (`P_120`) with `𝔪 = J(R)` nil (`P_22`).  For `x ∈ 𝔪`, `xᵏ = 0`, so the image
of `x` in the reduced ring `R̂` is `0`, i.e. `x ∈ ⋂ 𝔪ⁿ ⊆ 𝔪²`.  So `𝔪 = 𝔪²`, the `𝔪`-adic
filtration is constant and `R̂ = R/𝔪` is a field, a normal ring
(`P_119_of_maximalIdeal_le_sq`).  No Noetherian hypothesis is used (DaRT's `P_119`/`P_120` have
none).

**Statement vs. entry.**  Same as the entry. -/

/-- In a local ring with nil maximal ideal and reduced `𝔪`-adic completion, `𝔪 ≤ 𝔪²`. -/
theorem maximalIdeal_le_sq_of_isReduced_adicCompletion {A : Type u} [CommRing A] [IsLocalRing A]
    (hnil : ∀ x ∈ maximalIdeal A, IsNilpotent x)
    (hred : IsReduced (AdicCompletion (maximalIdeal A) A)) :
    maximalIdeal A ≤ maximalIdeal A ^ 2 := by
  intro x hx
  have h0 : AdicCompletion.of (maximalIdeal A) A x = 0 :=
    IsReduced.eq_zero _ ((hnil x hx).map (algebraMap A (AdicCompletion (maximalIdeal A) A)))
  have h2 := congrArg (fun z : AdicCompletion (maximalIdeal A) A => z.val 2) h0
  simp only [AdicCompletion.of_apply, Submodule.mkQ_apply] at h2
  have h3 : x ∈ (maximalIdeal A ^ 2 • ⊤ : Submodule A A) :=
    (Submodule.Quotient.mk_eq_zero _).mp h2
  simpa [smul_eq_mul, Ideal.mul_top] using h3

variable {R : Type u} [Ring R]

/-- **T_100712** (matching `T_100712/LOG.yaml`, side codes `0:120 ∧ 0:22 ⟹ 0:119`):
*analytically unramified ∧ nil radical ⟹ analytically normal.* -/
@[dart_ring_theorem]
theorem T_100712 : P_120 R ∧ P_22 R → P_119 R := by
  rintro ⟨⟨hc, hloc, hred⟩, h22⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hnil : ∀ x ∈ maximalIdeal R, IsNilpotent x := fun x hx =>
    h22 x (by
      by_contra hJ
      exact (mem_maximalIdeal x).mp hx (isUnit_iff_notMem_jacobson_of_isLocalRing.mpr hJ))
  exact ⟨hc, hloc, isNormalRing_adicCompletion_of_maximalIdeal_le_sq
    (maximalIdeal_le_sq_of_isReduced_adicCompletion hnil hred)⟩

end DartLean
