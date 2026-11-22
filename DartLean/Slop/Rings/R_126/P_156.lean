module

public import DartLean.Slop.Rings.R_126.Basic
public import DartLean.Slop.Rings.R_206.Properties

@[expose] public section

namespace DartLean

/-- **`RING_000126` is not left McCoy** (`PROP_000156`): the Peirce trick
(`R_206.not_P_156_left_of_peirce`) with `E = E₁₁` and `u = (1 + M) E₁₂`; `r (1 - E) = 0 = r u`
forces `r = a E₁₁` with `a · (1 + M) = 0` in the `ℚ`-space `N`, so `a = 0`. -/
@[dart_ring_property]
theorem not_P_156_left_R_126 (prm : R_126.Param) : ¬ P_156.left (R_126 prm) := by
  set E : R_126 prm := R_126.inl prm ((1 : ℤ), (0 : R_66)) with hE
  set u : R_126 prm := R_126.inr prm (R_126.v1 prm) with hu
  have hEu : E * u = u := by
    rw [hE, hu, R_126.inl_mul_inr, R_126.diag_smul]; simp
  have huE : u * E = 0 := by
    rw [hE, hu, R_126.inr_mul_inl]; simp
  refine R_206.not_P_156_left_of_peirce (E := E) (u := u) ?_ hEu huE ?_ ?_
  · rw [IsIdempotentElem, hE, R_126.inl_mul_inl]; simp
  · rw [hu, Ne, R_126.inr_eq_zero]; exact R_126.v1_ne_zero prm
  · intro r h0 h1
    have hre : r = r * E := by
      rw [mul_sub, mul_one, sub_eq_zero] at h0
      exact h0
    have hrE : r * E = R_126.inl prm (r.fst.1, (0 : R_66)) := by
      rw [R_126.mul_eq]
      refine TrivSqZeroExt.ext ?_ ?_
      · simp [hE, Prod.ext_iff]
      · simp [hE, R_126.op_diag_smul]
    rw [hrE] at hre
    rw [hre, hu, R_126.inl_mul_inr, R_126.inr_eq_zero, R_126.smul_def] at h1
    have ha : r.fst.1 = 0 := by
      by_contra ha
      exact R_126.v1_ne_zero prm (R_126.int_smul_eq_zero prm ha h1)
    rw [hre, ha]
    exact R_126.ext' prm rfl rfl

namespace R_126

variable (prm : R_126.Param)

/-- The `(1,1)`-entry, read on `Rᵐᵒᵖ` (a ring hom since `ℤ` is commutative). -/
noncomputable def opZ : (R_126 prm)ᵐᵒᵖ →+* ℤ where
  toFun x := x.unop.fst.1
  map_one' := rfl
  map_mul' x y := by
    change (y.unop * x.unop).fst.1 = x.unop.fst.1 * y.unop.fst.1
    rw [R_126.fst_mul, Prod.fst_mul, mul_comm]
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The `(2,2)`-entry, read on `Rᵐᵒᵖ`. -/
noncomputable def opS : (R_126 prm)ᵐᵒᵖ →+* R_66ᵐᵒᵖ where
  toFun x := MulOpposite.op x.unop.fst.2
  map_one' := rfl
  map_mul' x y := by
    change MulOpposite.op (y.unop * x.unop).fst.2 = _
    rw [R_126.fst_mul, Prod.snd_mul, MulOpposite.op_mul]
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem opZ_apply (x : (R_126 prm)ᵐᵒᵖ) : opZ prm x = x.unop.fst.1 := rfl

@[simp] theorem opS_apply (x : (R_126 prm)ᵐᵒᵖ) : opS prm x = MulOpposite.op x.unop.fst.2 := rfl

@[simp] theorem fst_intCast' (k : ℤ) : (k : R_126 prm).fst = (k : ℤ × R_66) := rfl

theorem intCast_op_injective :
    Function.Injective (Int.castRingHom (R_126 prm)ᵐᵒᵖ) := fun a b h => by
  have := congrArg (fun z : (R_126 prm)ᵐᵒᵖ => z.unop.fst.1) h
  simpa [MulOpposite.unop_intCast] using this

end R_126

open Polynomial in
/-- **`RING_000126` is right McCoy** (`PROP_000156`).  In `R[X]`-terms: `G F = 0` with `F, G ≠ 0`
needs `s ≠ 0` with `G s = 0`.  If `G`'s `ℤ`-part vanishes, `s = E₁₁`; if its `S`-part vanishes,
`s = σ E₂₂` with `σ ≠ 0` a common annihilator of the finitely many `(1,2)`-coefficients of `G`
(`S` is a left Ore domain, `R_126.exists_ne_zero_smul_eq_zero`).  Otherwise the domains `ℤ[t]`,
`S[t]` force `F`'s diagonal parts to vanish, so `G F = G_ℤ F`, and comparing top coefficients in
the torsion-free `N` gives `F = 0`. -/
@[dart_ring_property]
theorem P_156_right_R_126 (prm : R_126.Param) : P_156.right (R_126 prm) := by
  intro f g hf hg hfg
  classical
  by_cases hZ : g.map (R_126.opZ prm) = 0
  · -- `s = E₁₁`
    refine ⟨MulOpposite.op (R_126.inl prm ((1 : ℤ), (0 : R_66))), ?_, ?_⟩
    · rw [Ne, MulOpposite.op_eq_zero_iff]
      intro h
      simpa using congrArg (fun p : R_126 prm => p.fst.1) h
    · ext i
      rw [coeff_C_mul, coeff_zero]
      have hi : (g.coeff i).unop.fst.1 = 0 := by
        have := congrArg (AddMonoidAlgebra.coeff · i) hZ
        simpa using this
      apply MulOpposite.unop_injective
      rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero, R_126.mul_eq]
      refine R_126.ext' prm ?_ ?_
      · simp [Prod.ext_iff, hi]
      · simp [R_126.op_diag_smul]
  by_cases hS : g.map (R_126.opS prm) = 0
  · -- `s = σ E₂₂`
    obtain ⟨t, ht0, ht⟩ := R_126.exists_ne_zero_smul_eq_zero prm
      (g.support.image fun i => (g.coeff i).unop.snd)
    refine ⟨MulOpposite.op (R_126.inl prm ((0 : ℤ), t.unop)), ?_, ?_⟩
    · rw [Ne, MulOpposite.op_eq_zero_iff]
      intro h
      apply ht0
      have := congrArg (fun p : R_126 prm => p.fst.2) h
      simpa using congrArg MulOpposite.op this
    · ext i
      rw [coeff_C_mul, coeff_zero]
      by_cases hi0 : g.coeff i = 0
      · rw [hi0, mul_zero]
      have hi : (g.coeff i).unop.fst.2 = 0 := by
        have := congrArg (AddMonoidAlgebra.coeff · i) hS
        simpa using this
      have hti : t • (g.coeff i).unop.snd = 0 :=
        ht _ (Finset.mem_image.mpr ⟨i, mem_support_iff.mpr hi0, rfl⟩)
      apply MulOpposite.unop_injective
      rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero, R_126.mul_eq]
      refine R_126.ext' prm ?_ ?_
      · simp [Prod.ext_iff, hi]
      · simpa [R_126.op_diag_smul] using hti
  · exfalso
    have : IsDomain R_66 := R_66_isDomain
    -- the diagonal parts of `f` vanish
    have hfZ : f.map (R_126.opZ prm) = 0 := by
      have := congrArg (Polynomial.map (R_126.opZ prm)) hfg
      rw [Polynomial.map_mul, Polynomial.map_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hZ
    have hfS : f.map (R_126.opS prm) = 0 := by
      have := congrArg (Polynomial.map (R_126.opS prm)) hfg
      rw [Polynomial.map_mul, Polynomial.map_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hS
    have hfi : ∀ i, f.coeff i = MulOpposite.op (R_126.inr prm (f.coeff i).unop.snd) := by
      intro i
      have h1 : (f.coeff i).unop.fst.1 = 0 := by
        simpa using congrArg (AddMonoidAlgebra.coeff · i) hfZ
      have h2 : (f.coeff i).unop.fst.2 = 0 := by
        simpa using congrArg (AddMonoidAlgebra.coeff · i) hfS
      exact MulOpposite.unop_injective (R_126.ext' prm (Prod.ext h1 h2) rfl)
    -- replace `g` by its `ℤ`-part
    set g' := (g.map (R_126.opZ prm)).map (Int.castRingHom (R_126 prm)ᵐᵒᵖ) with hg'
    have hterm : ∀ i j, f.coeff i * g'.coeff j = f.coeff i * g.coeff j := by
      intro i j
      rw [hg', coeff_map, coeff_map, hfi i]
      apply MulOpposite.unop_injective
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op]
      rw [R_126.mul_eq, R_126.mul_eq]
      refine R_126.ext' prm ?_ ?_
      · simp
      · simp [R_126.smul_def, MulOpposite.unop_intCast]
    have hfg' : f * g' = 0 := by
      ext n
      rw [coeff_mul, coeff_zero, ← coeff_zero (R := (R_126 prm)ᵐᵒᵖ) n, ← hfg, coeff_mul]
      exact Finset.sum_congr rfl fun x _ => hterm x.1 x.2
    have htop := coeff_mul_degree_add_degree f g'
    rw [hfg', coeff_zero, hg', leadingCoeff_map_of_injective (R_126.intCast_op_injective prm),
      leadingCoeff, hfi] at htop
    set k := (g.map (R_126.opZ prm)).leadingCoeff with hk
    have hk0 : k ≠ 0 := leadingCoeff_ne_zero.mpr hZ
    set m := (f.coeff f.natDegree).unop.snd with hm
    have hm0 : m ≠ 0 := by
      intro h0
      apply hf
      rw [← leadingCoeff_eq_zero, leadingCoeff, hfi, ← hm, h0]
      simp
    have := congrArg (fun z : (R_126 prm)ᵐᵒᵖ => z.unop.snd) htop
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero,
      R_126.snd_zero'] at this
    rw [R_126.mul_eq] at this
    simp only [R_126.snd_add', R_126.snd_inl', R_126.snd_inr', zero_add, eq_intCast,
      MulOpposite.unop_intCast] at this
    have h3 : k • m = 0 := by
      convert this.symm using 1
      simp [R_126.smul_def]
    exact hm0 (R_126.int_smul_eq_zero prm hk0 h3)

end DartLean
