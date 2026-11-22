module

public import DartLean.Slop.Rings.R_56.GlobalDim
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # The left global dimension of `RING_000056` is `3`

`R = T(S, D)` with `S = D ⊗_F F(x)` and `t = 1 ⊗ x - a ⊗ 1 ∈ S`, which kills `1 ∈ D` from the right.

**Upper bound.**  `R` is countable (`P_149_R_56`) and `w.gl.dim R = 2` (`R_56.weakGlobalDim_eq_two`),
so Jensen's bound `l.gl.dim ≤ w.gl.dim + 1` for countable rings
(`CountableWeakGlobalDimTwo.globalDimension_le_three_of_countable_of_weakGlobalDim_le_two`) gives
`l.gl.dim R ≤ 3`.

**Lower bound.**  Let `τ = (t, 0)`.  Since `S` is a domain, `r τ = 0` forces `r ∈ 0 ⊕ D`, and
`(0, 1) τ = (0, 1 · t) = 0`; so `K = ker (r ↦ r τ)` is a nonzero left ideal inside `J = 0 ⊕ D`.  It
is not projective: `J K = 0`, while a projective module `P` with `J P = 0` is `0` (a dual-basis
coordinate `c` of an element of `P` satisfies `J c = 0`, i.e. `c ∈ J` because `D_S` is faithful,
so the element lies in `J P = 0`).  Hence `pd (R ⧸ K) = pd (R τ) ≥ 2` and `pd (R ⧸ R τ) ≥ 3`.
-/

namespace DartLean

universe u

open CategoryTheory _root_.TrivSqZeroExt MulOpposite

namespace R_56

variable (prm : R_56.Param.{u})

/-- The trivial extension underlying `R_56 prm`. -/
local notation "𝓡" => TrivSqZeroExt (S prm) prm.D

/-- `τ = (t, 0)`. -/
noncomputable def τ : 𝓡 := inl (t prm)

/-- `K = {r | r τ = 0}`. -/
noncomputable def Kτ : Ideal 𝓡 := LinearMap.ker (LinearMap.toSpanSingleton 𝓡 𝓡 (τ prm))

theorem mem_Kτ (r : 𝓡) : r ∈ Kτ prm ↔ r * τ prm = 0 := by
  simp [Kτ]

theorem fst_eq_zero_of_mem_Kτ {r : 𝓡} (hr : r ∈ Kτ prm) : r.fst = 0 := by
  have h := congrArg fst ((mem_Kτ prm r).mp hr)
  rw [fst_mul, τ, fst_inl, fst_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (t_ne_zero prm)

theorem inr_one_mem_Kτ : (inr 1 : 𝓡) ∈ Kτ prm := by
  rw [mem_Kτ, τ, inr_mul_inl, op_t_smul_one, inr_zero]

theorem mul_eq_zero_of_fst {x y : 𝓡} (hx : x.fst = 0) (hy : y.fst = 0) : x * y = 0 := by
  ext
  · rw [fst_mul, hx, zero_mul, fst_zero]
  · rw [snd_mul, hx, hy, zero_smul, op_zero, zero_smul, add_zero, snd_zero]

/-- **`K` is not a projective left `R`-module.** -/
theorem not_projective_Kτ : ¬ Module.Projective 𝓡 (Kτ prm) := by
  intro hP
  obtain ⟨s, hs⟩ := Module.projective_def.mp hP
  have hfaith : FaithfulSMul (S prm)ᵐᵒᵖ prm.D := faithfulSMul_op_of_isSimpleRing
  -- every dual-basis coordinate lies in `J = 0 ⊕ D`
  have hcoord : ∀ (x : Kτ prm) (i : Kτ prm), (s x i).fst = 0 := by
    intro x i
    have hJ : ∀ d : prm.D, (inr d : 𝓡) • x = 0 := fun d ↦
      Subtype.ext (mul_eq_zero_of_fst prm (fst_inr _ d) (fst_eq_zero_of_mem_Kτ prm x.property))
    have hop : ∀ d : prm.D, op (s x i).fst • d = op (0 : S prm) • d := by
      intro d
      have h1 := congrArg (fun f ↦ f i) (show s ((inr d : 𝓡) • x) = 0 by rw [hJ d, map_zero])
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero,
        Pi.zero_apply] at h1
      have h2 := congrArg snd h1
      rw [snd_mul, fst_inr, zero_smul, zero_add, snd_inr, snd_zero] at h2
      rw [h2, op_zero, zero_smul]
    exact op_injective (hfaith.eq_of_smul_eq_smul hop)
  have hzero : ∀ x : Kτ prm, x = 0 := by
    intro x
    rw [← hs x, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun i _ ↦ Subtype.ext ?_
    exact mul_eq_zero_of_fst prm (hcoord x i) (fst_eq_zero_of_mem_Kτ prm i.property)
  have := congrArg Subtype.val (hzero ⟨inr 1, inr_one_mem_Kτ prm⟩)
  exact one_ne_zero (inr_injective (R := S prm) (this.trans (inr_zero (R := S prm) (M := prm.D)).symm))

/-- `R τ ≅ R ⧸ K`. -/
noncomputable def spanτEquiv : (𝓡 ⧸ Kτ prm) ≃ₗ[𝓡] Ideal.span {τ prm} :=
  (LinearMap.quotKerEquivRange (LinearMap.toSpanSingleton 𝓡 𝓡 (τ prm))).trans
    (LinearEquiv.ofEq _ _ (LinearMap.span_singleton_eq_range 𝓡 𝓡 (τ prm)).symm)

/-- **`pd (R ⧸ R τ) ≥ 3`.** -/
theorem not_hasPDLT_quot_spanτ :
    ¬ HasProjectiveDimensionLT (ModuleCat.of 𝓡 (𝓡 ⧸ Ideal.span {τ prm})) 3 := by
  intro h
  have : HasProjectiveDimensionLT (idealShortComplex (Ideal.span {τ prm})).X₂ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      (inferInstanceAs (Projective (ModuleCat.of 𝓡 𝓡)))
  have h₂ : HasProjectiveDimensionLT (idealShortComplex (Ideal.span {τ prm})).X₂ 2 :=
    hasProjectiveDimensionLT_of_ge _ 1 2 (by norm_num)
  have hI : HasProjectiveDimensionLT (ModuleCat.of 𝓡 (Ideal.span {τ prm})) 2 :=
    (idealShortComplex_shortExact (Ideal.span {τ prm})).hasProjectiveDimensionLT_X₁ 2 h₂ h
  have hQ : HasProjectiveDimensionLT (ModuleCat.of 𝓡 (𝓡 ⧸ Kτ prm)) 2 :=
    hasProjectiveDimensionLT_of_iso (spanτEquiv prm).symm.toModuleIso 2
  exact not_projective_Kτ prm (projective_of_hasProjectiveDimensionLE_quotient (Kτ prm) hQ)

end R_56

end DartLean
