module

public import DartLean.Slop.Rings.R_134.Properties
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Rings.R_134.GlobalDim
public import DartLean.Slop.RingTheorems.T_100462
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_134.Uniform

@[expose] public section

namespace DartLean

/-- **`#R_134 = ℵ₀`** (DART `DIM_000003`): countable and infinite (`R_134` surjects onto a polynomial ring). -/
@[dart_ring_fact]
theorem R_134_card_eq : Cardinal.mk R_134 = Cardinal.aleph0 := by
  have : Countable R_134 := P_149_R_134
  exact Cardinal.mk_eq_aleph0 R_134

/-- **DART's `DIM_000001` for `RING_000134`: `1`.**  `R_134 ↠ F₂[c]` kills `a, b` and has
square-zero kernel `F₂a + F₂b` (`R_134.mul_eq_zero_of_toPoly_eq_zero`), so the classical Krull
dimension is that of `F₂[c]`, namely `1`. -/
@[dart_ring_fact]
theorem R_134_krullDim_eq : ringClassicalKrullDim R_134 = 1 := by
  rw [ringClassicalKrullDim_eq_of_surjective_of_ker_mul R_134.toPoly R_134.toPoly_surjective
      (fun _ _ hx hy => R_134.mul_eq_zero_of_toPoly_eq_zero hx hy),
    ringClassicalKrullDim_eq_ringKrullDim, Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field (ZMod 2)]
  rfl

/-- **`DIM_000004` (left) for `RING_000134`: global dimension `3`.**  `pd ≤ 2` for every left
ideal (`R_134.hasPDLT_ideal`) and `pd (R ⧸ I₀) = 3` for `I₀ = R c + N`
(`R_134.not_globalDimension_le_two`); see `DartLean/Slop/Rings/R_134/GlobalDim.lean`. -/
@[dart_ring_fact]
theorem R_134_globalDimension_eq : globalDimension.{0} R_134 = 3 := by
  have hle := R_134.globalDimension_le_three
  have hnot := R_134.not_globalDimension_le_two
  induction h : globalDimension.{0} R_134 with
  | bot => rw [h] at hnot; exact absurd bot_le hnot
  | coe y =>
    rw [h] at hle hnot
    induction y with
    | top => exact absurd hle (by decide)
    | coe k =>
      have h1' : (k : ℕ∞) ≤ 3 := WithBot.coe_le_coe.mp hle
      have h1 : k ≤ 3 := by exact_mod_cast h1'
      have h2 : ¬ k ≤ 2 := fun hk => hnot (WithBot.coe_le_coe.mpr (by exact_mod_cast hk))
      have : k = 3 := by omega
      subst this; rfl

/-- **`DIM_000005` for `RING_000134`: weak global dimension `3`** (left Noetherian, `T_100462`). -/
@[dart_ring_fact]
theorem R_134_weakGlobalDim_eq : weakGlobalDim R_134 = 3 := by
  rw [T_100462 P_64_left_R_134, R_134_globalDimension_eq]

/-- **`DIM_000004` (right) for `RING_000134`: `3`** — `R_134` is right Noetherian, so its right
global dimension is its weak global dimension (`T_100462`). -/
@[dart_ring_fact]
theorem R_134_globalDimension_op_eq : globalDimension.{0} R_134ᵐᵒᵖ = 3 := by
  rw [← T_100462_right P_64_right_R_134, R_134_weakGlobalDim_eq]

section
open R_134 Polynomial in
/-- **DART's `DIM_000006` for `RING_000134`**, left: uniform dimension `2`. -/
@[dart_ring_fact]
theorem R_134_udim_eq : udim R_134 R_134 = 2 := by
  refine udim_eq_of_isUniformSum (UDC.isUniformSum_two isUniform_Lc isUniform_Nideal
    disjoint_Lc_Nideal) (DartLean.isEssential_of_forall_exists_smul fun x hx0 => ?_)
  obtain ⟨m, hm, hx⟩ := eq_evalc_add_of_mem_N x
  by_cases hp : toPoly x = 0
  · refine ⟨1, by rwa [one_smul], ?_⟩
    rw [one_smul]
    exact Submodule.mem_sup_right (mem_N_iff_toPoly.mpr hp)
  · refine ⟨c, ?_, ?_⟩
    · rw [smul_eq_mul]; intro h
      have := congrArg toPoly h
      rw [map_mul, toPoly_c, map_zero] at this
      exact hp ((mul_eq_zero.mp this).resolve_left X_ne_zero)
    · have h1 : c * evalc (toPoly x) ∈ Lc := ⟨toPoly x, by rw [map_mul, evalc_X]⟩
      rw [smul_eq_mul, hx, mul_add]
      exact Submodule.add_mem_sup h1 (c_mul_mem_N hm)
end

section
open R_134 Polynomial MulOpposite in
/-- **DART's `DIM_000006` for `RING_000134`**, right: uniform dimension `3`. -/
@[dart_ring_fact]
theorem R_134_udim_op_eq : udim R_134ᵐᵒᵖ R_134ᵐᵒᵖ = 3 := by
  have hA := isUniform_lineR a_mem_N a_ne_zero
  have hB := isUniform_lineR b_mem_N (fun h => a_ne_b (by
    have := congrArg coB h; simp at this))
  have hAB : Disjoint (lineR a a_mem_N) (lineR b b_mem_N) := by
    rw [Submodule.disjoint_def]
    rintro w ⟨α, hα⟩ ⟨β, hβ⟩
    have h1 := congrArg coA (hα.symm.trans hβ)
    simp only [coA_algebraMap_mul, coA_a, coA_b, mul_one, mul_zero] at h1
    apply unop_injective
    rw [hα, h1]; simp
  have hle : ∀ w ∈ lineR a a_mem_N ⊔ lineR b b_mem_N, w.unop ∈ N := by
    intro w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
    rw [unop_add]; exact N_add (lineR_le _ u hu) (lineR_le _ v hv)
  have hW : Disjoint Wr (lineR a a_mem_N ⊔ lineR b b_mem_N) := by
    rw [Submodule.disjoint_def]
    rintro w ⟨p, hp⟩ hw
    have := mem_N_iff_toPoly.mp (hle w hw)
    rw [hp, toPoly_evalc] at this
    apply unop_injective
    rw [hp, this, map_zero, unop_zero]
  refine udim_eq_of_isUniformSum (UDC.isUniformSum_three isUniform_Wr hA hB hAB hW)
    (DartLean.isEssential_of_forall_exists_smul fun x hx0 => ?_)
  obtain ⟨m, hm, hx⟩ := eq_evalc_add_of_mem_N x.unop
  by_cases hp : toPoly x.unop = 0
  · refine ⟨1, by rwa [one_smul], ?_⟩
    rw [one_smul]
    have hxN : x.unop ∈ N := mem_N_iff_toPoly.mpr hp
    have hdec : x = op (algebraMap (ZMod 2) R_134 (coA x.unop) * a) +
        op (algebraMap (ZMod 2) R_134 (coB x.unop) * b) := by
      apply unop_injective
      rw [unop_add, unop_op, unop_op]
      exact eq_coords_of_mem_N hxN
    rw [hdec]
    exact Submodule.mem_sup_right (Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩)
  · refine ⟨op (evalc (X * (1 + X ^ 2))), ?_, Submodule.mem_sup_left ⟨toPoly x.unop * X, ?_⟩⟩
    · rw [Ne, ← unop_eq_zero_iff, smul_eq_mul, unop_mul, unop_op]
      intro h
      have := congrArg toPoly h
      rw [map_mul, toPoly_evalc, map_zero] at this
      refine (mul_eq_zero.mp this).elim hp fun h' => ?_
      have := congrArg (AddMonoidAlgebra.coeff · 1) h'
      simp at this
    · rw [smul_eq_mul, unop_mul, unop_op]
      conv_lhs => rw [hx]
      rw [add_mul, N_mul_evalc_eq_zero hm (by simp), add_zero, ← map_mul]
      congr 1; ring
end

end DartLean
