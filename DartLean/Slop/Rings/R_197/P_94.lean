module

public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.Localization.MenalOre
public import DartLean.Slop.Rings.R_197.Idempotents

@[expose] public section

/-! # `RING_000197` is neither left nor right Ore (Menal)

`a = X = (x_ij)` and `b = X' = (x'_ij)`, viewed in `M₂(R_196)`, are regular: on the `F`-parts
because `X` is invertible over `W ⊆ D`, and on the `D/W`-parts because `Y = X⁻¹` has its entries in
`W`, so `X d ∈ W²` forces `d = Y (X d) ∈ W²` (and symmetrically on the right). Then `d X = n X'`
(left Ore) or `X d = X' n` (right Ore) forces, by freeness of `F` ((F1)/(F2)), the `F`-parts of `d`
to vanish, so `d² = 0` and `d` is not regular. -/

namespace DartLean

universe u

open FreeField R196 R_196 TrivSqZeroExt MulOpposite _root_.Matrix

namespace R_197

variable {prm : R_197.Param.{u}}

/-- A matrix over `F`, embedded in `M₂(R_196)`. -/
noncomputable def Xin (N : Matrix (Fin 2) (Fin 2) A8) : DartLean.R_196.M2T prm := N.map inl

theorem isUnit_Xmat_W : IsUnit (Xmat.map toW) :=
  UnivLoc.isUnit_map_toLoc (Sig := SigW) ⟨rfl, Or.inl (by simp)⟩

theorem isUnit_Xmat'_W : IsUnit (Xmat'.map toW) :=
  UnivLoc.isUnit_map_toLoc (Sig := SigW) ⟨rfl, Or.inr (by simp)⟩

theorem eq_zero_of_mulVec {S : Type*} [Ring S] {A : Matrix (Fin 2) (Fin 2) S} (hA : IsUnit A)
    {v : Fin 2 → S} (h : A *ᵥ v = 0) : v = 0 := by
  obtain ⟨U, rfl⟩ := hA
  rw [← one_mulVec v, ← U.inv_mul, ← mulVec_mulVec, h, mulVec_zero]

theorem eq_zero_of_vecMul {S : Type*} [Ring S] {A : Matrix (Fin 2) (Fin 2) S} (hA : IsUnit A)
    {v : Fin 2 → S} (h : v ᵥ* A = 0) : v = 0 := by
  obtain ⟨U, rfl⟩ := hA
  rw [← vecMul_one v, ← U.mul_inv, ← vecMul_vecMul, h, zero_vecMul]

theorem map_φ (N : Matrix (Fin 2) (Fin 2) A8) : N.map (φ prm) = (N.map toW).map prm.j := rfl

/-- `Y = X⁻¹` has entries in `W`: if `X d ∈ j(W)²` then `d ∈ j(W)²`. -/
theorem D_left {N : Matrix (Fin 2) (Fin 2) A8} (hN : IsUnit (N.map toW)) (d : Fin 2 → prm.D)
    (w : Fin 2 → W) (hw : prm.j ∘ w = N.map (φ prm) *ᵥ d) : d = prm.j ∘ ((↑hN.unit⁻¹ : Matrix _ _ W) *ᵥ w) := by
  funext k
  rw [Function.comp_apply, RingHom.map_mulVec, hw, map_φ, mulVec_mulVec, ← Matrix.map_mul,
    show (↑hN.unit⁻¹ : Matrix (Fin 2) (Fin 2) W) * N.map toW = 1 from hN.unit.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]

theorem D_right {N : Matrix (Fin 2) (Fin 2) A8} (hN : IsUnit (N.map toW)) (d : Fin 2 → prm.D)
    (w : Fin 2 → W) (hw : prm.j ∘ w = d ᵥ* N.map (φ prm)) : d = prm.j ∘ (w ᵥ* (↑hN.unit⁻¹ : Matrix _ _ W)) := by
  funext k
  rw [Function.comp_apply, RingHom.map_vecMul, hw, map_φ, vecMul_vecMul, ← Matrix.map_mul,
    show N.map toW * (↑hN.unit⁻¹ : Matrix (Fin 2) (Fin 2) W) = 1 from hN.unit.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), vecMul_one]

theorem isUnit_map_φ {N : Matrix (Fin 2) (Fin 2) A8} (hN : IsUnit (N.map toW)) :
    IsUnit (N.map (φ prm)) := by
  rw [map_φ]; exact hN.map prm.j.mapMatrix

/-- Column regularity: `X · z = 0` in `R_196²` forces `z = 0`. -/
theorem col_left {N : Matrix (Fin 2) (Fin 2) A8} (hN : IsUnit (N.map toW)) (z : Fin 2 → T prm)
    (h : ∀ i, inl (N i 0) * z 0 + inl (N i 1) * z 1 = 0) : z = 0 := by
  -- `F`-parts
  have hf : N.map (φ prm) *ᵥ (φ prm ∘ fun k => (z k).fst) = 0 := by
    funext i
    have := congrArg (fun x => φ prm (fst x)) (h i)
    simp only [fst_add, fst_mul, fst_inl, fst_zero, map_add, map_mul, map_zero] at this
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
  have hf0 := eq_zero_of_mulVec (isUnit_map_φ hN) hf
  -- `D/W`-parts
  choose d hd using fun k => mk_surjective (z k).snd
  have hs : ∀ i, ∃ w, prm.j w = (N.map (φ prm) *ᵥ d) i := by
    intro i
    have := congrArg snd (h i)
    simp only [snd_add, snd_mul, fst_inl, snd_inl, smul_zero, add_zero, snd_zero, ← hd,
      smul_mk] at this
    rw [← QuotientAddGroup.mk_add, mk_eq_zero] at this
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
  choose w hw using hs
  have hd0 := D_left hN d w (funext hw)
  funext k
  refine TrivSqZeroExt.ext ?_ ?_
  · exact φ_injective (by simpa using congrFun hf0 k)
  · rw [← hd, Pi.zero_apply, snd_zero, mk_eq_zero, hd0]; exact ⟨_, rfl⟩

/-- Row regularity: `z · X = 0` in `R_196²` forces `z = 0`. -/
theorem row_right {N : Matrix (Fin 2) (Fin 2) A8} (hN : IsUnit (N.map toW)) (z : Fin 2 → T prm)
    (h : ∀ j, z 0 * inl (N 0 j) + z 1 * inl (N 1 j) = 0) : z = 0 := by
  have hf : (φ prm ∘ fun k => (z k).fst) ᵥ* N.map (φ prm) = 0 := by
    funext i
    have := congrArg (fun x => φ prm (fst x)) (h i)
    simp only [fst_add, fst_mul, fst_inl, fst_zero, map_add, map_mul, map_zero] at this
    simpa [vecMul, dotProduct, Fin.sum_univ_two] using this
  have hf0 := eq_zero_of_vecMul (isUnit_map_φ hN) hf
  choose d hd using fun k => mk_surjective (z k).snd
  have hs : ∀ i, ∃ w, prm.j w = (d ᵥ* N.map (φ prm)) i := by
    intro i
    have := congrArg snd (h i)
    simp only [snd_add, snd_mul, fst_inl, snd_inl, smul_zero, zero_add, snd_zero, ← hd,
      op_smul_mk] at this
    rw [← QuotientAddGroup.mk_add, mk_eq_zero] at this
    simpa [vecMul, dotProduct, Fin.sum_univ_two] using this
  choose w hw using hs
  have hd0 := D_right hN d w (funext hw)
  funext k
  refine TrivSqZeroExt.ext ?_ ?_
  · exact φ_injective (by simpa using congrFun hf0 k)
  · rw [← hd, Pi.zero_apply, snd_zero, mk_eq_zero, hd0]; exact ⟨_, rfl⟩

/-- `X` (and `X'`) are regular in `M₂(R_196)`. -/
theorem Xin_mem_nonZeroDivisors {N : Matrix (Fin 2) (Fin 2) A8} (hN : IsUnit (N.map toW)) :
    Xin (prm := prm) N ∈ nonZeroDivisors (DartLean.R_196.M2T prm) := by
  refine mem_nonZeroDivisors_iff.mpr ⟨fun Z hZ => ?_, fun Z hZ => ?_⟩
  · refine Matrix.ext fun i j => ?_
    have := col_left hN (fun k => Z k j) fun i => by
      simpa [Xin, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hZ i) j
    simpa using congrFun this i
  · refine Matrix.ext fun i j => ?_
    have := row_right hN (fun k => Z i k) fun j => by
      simpa [Xin, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hZ i) j
    simpa using congrFun this j

/-- A matrix all of whose entries lie in `0 ⋉ D/W` squares to zero. -/
theorem mul_self_eq_zero {Z : DartLean.R_196.M2T prm} (h : ∀ i j, (Z i j).fst = 0) : Z * Z = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_two, mul_eq_zero_of_fst (h _ _) (h _ _),
    mul_eq_zero_of_fst (h _ _) (h _ _), add_zero, Matrix.zero_apply]

theorem not_mem_nonZeroDivisors {Z : DartLean.R_196.M2T prm} (h : ∀ i j, (Z i j).fst = 0) :
    Z ∉ nonZeroDivisors (DartLean.R_196.M2T prm) := by
  intro hZ
  have hL := (mem_nonZeroDivisors_iff.mp hZ).1
  have hz0 : Z = 0 := hL Z (mul_self_eq_zero h)
  exact one_ne_zero (hL 1 (by rw [hz0, zero_mul]))

theorem Xmat_apply (i j : Fin 2) : Xmat i j = gen ⟨2 * i + j, by omega⟩ := rfl
theorem Xmat'_apply (i j : Fin 2) : Xmat' i j = gen ⟨4 + 2 * i + j, by omega⟩ := rfl

end R_197

/-- `PROP_000094` for `RING_000197`, **left**: not left Ore. With `r = X`, `s = X'`, the Ore
relation `d X = n X'` has, in column `0`, `d_{i0} x₁₁ + d_{i1} x₂₁ = n_{i0} x'₁₁ + n_{i1} x'₂₁` on
`F`-parts, so (F2) kills the `F`-parts of `d`, and `d² = 0`. -/
@[dart_ring_property]
theorem not_P_94_left_R_197 (prm : R_197.Param) : ¬ P_94.left (R_197 prm) := by
  rintro ⟨inst⟩
  change OreLocalization.OreSet (nonZeroDivisors (DartLean.R_196.M2T prm)) at inst
  set s : nonZeroDivisors (DartLean.R_196.M2T prm) :=
    ⟨R_197.Xin Xmat', R_197.Xin_mem_nonZeroDivisors R_197.isUnit_Xmat'_W⟩
  have hore := inst.ore_eq (R_197.Xin Xmat) s
  set dd := inst.oreDenom (R_197.Xin Xmat) s
  set nn := inst.oreNum (R_197.Xin Xmat) s
  refine R_197.not_mem_nonZeroDivisors (Z := (dd : DartLean.R_196.M2T prm)) (fun i j => ?_) dd.property
  have hfst := congrArg fst (congrFun (congrFun hore i) 0)
  simp only [s, R_197.Xin, Matrix.mul_apply, Fin.sum_univ_two, map_apply, fst_add, fst_mul,
    fst_inl, R_197.Xmat_apply, R_197.Xmat'_apply] at hfst
  obtain ⟨e1, e2, -, -⟩ := mul_gen_pair_eq (a := 0) (b := 2) (a' := 4) (b' := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfst
  fin_cases j
  · exact e1
  · exact e2

/-- `PROP_000094` for `RING_000197`, **right**: not right Ore. In `M₂(R_196)ᵐᵒᵖ` the Ore relation
reads `X d = X' n`; row `0` on `F`-parts is `x₁₁ d₀ⱼ + x₁₂ d₁ⱼ = x'₁₁ n₀ⱼ + x'₁₂ n₁ⱼ`, so (F1) kills
the `F`-parts of `d`, and `d² = 0`. -/
@[dart_ring_property]
theorem not_P_94_right_R_197 (prm : R_197.Param) : ¬ P_94.right (R_197 prm) := by
  change ¬ Nonempty (OreLocalization.OreSet (nonZeroDivisors (DartLean.R_196.M2T prm)ᵐᵒᵖ))
  refine Menal.not_nonempty_oreSet_op_aux (R := DartLean.R_196.M2T prm) (X := R_197.Xin Xmat)
    (X' := R_197.Xin Xmat') (R_197.Xin_mem_nonZeroDivisors R_197.isUnit_Xmat'_W) ?_
  intro D N hDN
  refine R_197.mul_self_eq_zero fun i j => ?_
  have hfst := congrArg fst (congrFun (congrFun hDN 0) j)
  simp only [R_197.Xin, Matrix.mul_apply, Fin.sum_univ_two, map_apply, fst_add, fst_mul,
    fst_inl, R_197.Xmat_apply, R_197.Xmat'_apply] at hfst
  obtain ⟨e1, e2, -, -⟩ := gen_mul_pair_eq (a := 0) (b := 1) (a' := 4) (b' := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfst
  fin_cases i
  · exact e1
  · exact e2

end DartLean
