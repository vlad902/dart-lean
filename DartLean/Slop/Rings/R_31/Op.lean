module

public import DartLean.RingProperty
public import DartLean.Slop.Rings.R_31.Basis

@[expose] public section

namespace DartLean

universe u

/-! # The opposite ring of `RING_000031`: `R(K, p)ᵐᵒᵖ ≅ R(K, -p)`

Chatters–Hajarnavis, *Rings with Chain Conditions*, Research Notes in Mathematics **44**, Pitman
(1980), Example 1.36, p. 30, prove the left-handed properties of `R = KS/cKS` "similarly,
basically by replacing the ordering `f ⪰ g` … by the ordering defined by `f ⪰ g` if and only if
`g⁻¹(p) ≥ f⁻¹(p)`".  This file makes that symmetry an actual ring isomorphism.

Let `ι(x) = -x`.  Conjugation `f ↦ ι f ι` (`AnalyticTrans.negConj`) is an automorphism of `W`
which fixes `c` and preserves `G` (on a generator, `ι (x + g(x)) ι = x - g(-x)`, and `-g(-x)` is
again a rational truncated Fourier series).  Hence `ψ g = ι g⁻¹ ι` is an *anti*-automorphism of
`G` with `ψ(g)(-p) = -g⁻¹(p)`; it maps `S(p)` onto `S(-p)`, fixes `c`, and so induces

* `R_31.Param.neg prm` — the same field, the point `-p` (still separating);
* `R_31.opEquiv prm : (R_31 prm)ᵐᵒᵖ ≃+* R_31 prm.neg`;
* `R_31.left_iff_right_neg` / `R_31.right_iff_left_neg`: every `RingProperty` transports.
-/

namespace AnalyticTrans

/-- Conjugation by `x ↦ -x`: `negConj f x = -f(-x)`. -/
noncomputable def negConj (f : AnalyticTrans) : AnalyticTrans where
  toFun x := -f (-x)
  analyticAt' x := ((f.analyticAt (-x)).comp analyticAt_id.neg).neg
  deriv_pos' x := by
    have h1 : HasDerivAt (fun y : ℝ => f (-y)) (deriv f (-x) * (-1)) x :=
      (f.differentiableAt (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
    have h2 : HasDerivAt (fun y : ℝ => -f (-y)) (-(deriv f (-x) * (-1))) x := h1.neg
    rw [h2.deriv]
    have := f.deriv_pos (-x)
    linarith
  surjective' y := by
    obtain ⟨x, hx⟩ := f.surjective (-y)
    exact ⟨-x, by simp [hx]⟩
  map_add_one' x := by
    have h := f.map_sub_one (-x)
    rw [show -(x + 1) = -x - 1 by ring, h]
    ring

@[simp] theorem negConj_apply (f : AnalyticTrans) (x : ℝ) : negConj f x = -f (-x) := rfl

@[simp] theorem negConj_mul (f g : AnalyticTrans) : negConj (f * g) = negConj f * negConj g :=
  ext fun x => by simp

@[simp] theorem negConj_one : negConj 1 = 1 := ext fun x => by simp

@[simp] theorem negConj_negConj (f : AnalyticTrans) : negConj (negConj f) = f :=
  ext fun x => by simp

/-- `negConj` as a monoid endomorphism of `W`. -/
noncomputable def negConjHom : AnalyticTrans →* AnalyticTrans where
  toFun := negConj
  map_one' := negConj_one
  map_mul' := negConj_mul

@[simp] theorem negConj_inv (f : AnalyticTrans) : negConj f⁻¹ = (negConj f)⁻¹ :=
  map_inv negConjHom f

@[simp] theorem negConj_c : negConj c = c⁻¹ := ext fun x => by simp; ring

theorem negConj_injective : Function.Injective negConj := fun f g h => by
  rw [← negConj_negConj f, h, negConj_negConj]

/-- The reflection of a rational truncated Fourier series: `x ↦ -g(-x)` is again one. -/
theorem neg_comp_neg_mem_F {g : ℝ → ℝ} (hg : g ∈ F) : (fun x => -g (-x)) ∈ F := by
  obtain ⟨n, a, b, rfl⟩ := hg
  refine ⟨n, -a, b, ?_⟩
  funext x
  simp only [fourierSum, Pi.neg_apply, Rat.cast_neg]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show 2 * Real.pi * (k : ℕ) * -x = -(2 * Real.pi * (k : ℕ) * x) by ring, Real.cos_neg,
    Real.sin_neg]
  ring

theorem negConj_mem_bergmanGen {f : AnalyticTrans} (hf : f ∈ BergmanGen) :
    negConj f ∈ BergmanGen := by
  obtain ⟨g, hg, hfg⟩ := hf
  refine ⟨fun x => -g (-x), neg_comp_neg_mem_F hg, fun x => ?_⟩
  rw [negConj_apply, hfg]
  ring

/-- **`G` is stable under conjugation by `x ↦ -x`.** -/
theorem negConj_mem_bergmanG {f : AnalyticTrans} (hf : f ∈ BergmanG) : negConj f ∈ BergmanG := by
  have hle : BergmanG ≤ BergmanG.comap negConjHom :=
    (Subgroup.closure_le _).2 fun g hg =>
      Subgroup.subset_closure (negConj_mem_bergmanGen hg)
  exact hle hf

end AnalyticTrans

/-- If `p` separates `G`, so does `-p`: `u(-p) = v(-p)` gives `(ι u ι)(p) = (ι v ι)(p)`. -/
theorem SeparatesAt.neg {p : ℝ} (hp : SeparatesAt p) : SeparatesAt (-p) := by
  intro u hu v hv huv h
  refine hp _ (AnalyticTrans.negConj_mem_bergmanG hu) _ (AnalyticTrans.negConj_mem_bergmanG hv)
    (fun he => huv (AnalyticTrans.negConj_injective he)) ?_
  simp [h]

namespace R_31

open AnalyticTrans MulOpposite

/-- The reflected parameter: same field, the point `-p`. -/
abbrev Param.neg (prm : Param.{u}) : Param.{u} where
  K := prm.K
  p := -prm.p
  hp := prm.hp.neg

@[simp] theorem Param.neg_p (prm : Param.{u}) : prm.neg.p = -prm.p := rfl

/-- The `K`-algebra structure of `R(K, -p)`, keyed on `prm.K` rather than `prm.neg.K`. -/
noncomputable instance algebraNeg (prm : Param.{u}) : Algebra prm.K (R_31 prm.neg) :=
  inferInstanceAs (Algebra prm.neg.K (R_31 prm.neg))

variable (prm : Param.{u})

/-- `ψ : S(p) → S(-p)`, `s ↦ ι s⁻¹ ι`. -/
noncomputable def toNeg (s : S prm) : S prm.neg :=
  ⟨negConj (s : AnalyticTrans)⁻¹, by
    refine mem_S_of ?_ (negConj_mem_bergmanG (inv_mem (coe_mem_bergmanG s)))
    have h1 : ((s : AnalyticTrans)⁻¹) prm.p ≤ prm.p := by
      refine AnalyticTrans.le_iff_le (f := (s : AnalyticTrans)).mp ?_
      rw [apply_inv_apply]
      exact p_le_valP s
    simp only [negConj_apply, neg_neg]
    linarith⟩

/-- `ψ' : S(-p) → S(p)`, `h ↦ ι h⁻¹ ι`. -/
noncomputable def ofNeg (h : S prm.neg) : S prm :=
  ⟨negConj (h : AnalyticTrans)⁻¹, by
    refine mem_S_of ?_ (negConj_mem_bergmanG (inv_mem (coe_mem_bergmanG h)))
    have hh : -prm.p ≤ (h : AnalyticTrans) (-prm.p) := p_le_valP h
    have h1 : ((h : AnalyticTrans)⁻¹) (-prm.p) ≤ -prm.p := by
      refine AnalyticTrans.le_iff_le (f := (h : AnalyticTrans)).mp ?_
      rw [apply_inv_apply]
      exact hh
    simp only [negConj_apply]
    linarith⟩

@[simp] theorem coe_toNeg (s : S prm) :
    (toNeg prm s : AnalyticTrans) = negConj (s : AnalyticTrans)⁻¹ := rfl

@[simp] theorem coe_ofNeg (h : S prm.neg) :
    (ofNeg prm h : AnalyticTrans) = negConj (h : AnalyticTrans)⁻¹ := rfl

theorem toNeg_ofNeg (h : S prm.neg) : toNeg prm (ofNeg prm h) = h :=
  Subtype.ext (by simp)

theorem ofNeg_toNeg (s : S prm) : ofNeg prm (toNeg prm s) = s :=
  Subtype.ext (by simp)

theorem toNeg_mul (a b : S prm) : toNeg prm (a * b) = toNeg prm b * toNeg prm a :=
  Subtype.ext (by simp)

theorem ofNeg_mul (a b : S prm.neg) : ofNeg prm (a * b) = ofNeg prm b * ofNeg prm a :=
  Subtype.ext (by simp)

theorem toNeg_cS : toNeg prm (cS prm) = cS prm.neg := Subtype.ext (by simp)

theorem ofNeg_cS : ofNeg prm (cS prm.neg) = cS prm := Subtype.ext (by simp)

/-- `ψ` maps `T(p)` onto `T(-p)`. -/
theorem toNeg_mem_T_iff (s : S prm) : toNeg prm s ∈ T prm.neg ↔ s ∈ T prm := by
  rw [mem_T, mem_T, coe_toNeg, negConj_apply, Param.neg_p, neg_neg]
  constructor
  · intro h
    have h1 : prm.p - 1 < ((s : AnalyticTrans)⁻¹) prm.p := by linarith
    have h2 := (AnalyticTrans.lt_iff_lt (f := (s : AnalyticTrans))).2 h1
    rw [apply_inv_apply, map_sub_one] at h2
    linarith
  · intro h
    have h1 : (s : AnalyticTrans) (prm.p - 1) < (s : AnalyticTrans) (((s : AnalyticTrans)⁻¹) prm.p) := by
      rw [apply_inv_apply, map_sub_one]; linarith
    have h2 := (AnalyticTrans.lt_iff_lt (f := (s : AnalyticTrans))).1 h1
    linarith

/-- The monoid hom `S(-p) → R(p)ᵐᵒᵖ`, `h ↦ op (ψ' h)`. -/
noncomputable def negToOpMon : S prm.neg →* (R_31 prm)ᵐᵒᵖ where
  toFun h := op (basisElem prm (ofNeg prm h))
  map_one' := by
    have : ofNeg prm 1 = 1 := Subtype.ext (by simp)
    rw [this, basisElem_one, op_one]
  map_mul' a b := by
    rw [ofNeg_mul, ← basisElem_mul_eq, op_mul]

/-- The monoid hom `S(p) → R(-p)ᵐᵒᵖ`, `s ↦ op (ψ s)`. -/
noncomputable def toNegOpMon : S prm →* (R_31 prm.neg)ᵐᵒᵖ where
  toFun s := op (basisElem prm.neg (toNeg prm s))
  map_one' := by
    have : toNeg prm 1 = 1 := Subtype.ext (by simp)
    rw [this, basisElem_one, op_one]
  map_mul' a b := by
    rw [toNeg_mul, ← basisElem_mul_eq, op_mul]

theorem cKS_le_ker {R₁ A : Type u} [CommSemiring R₁] [Ring A] [Algebra R₁ (KS prm)]
    [Algebra R₁ A] (f : KS prm →ₐ[R₁] A)
    (hf : f (cAlg prm) = 0) : ∀ a ∈ cKS prm, f a = 0 := by
  intro a ha
  have hle : cKS prm ≤ RingHom.ker (f : KS prm →+* A) :=
    Ideal.span_le.2 (Set.singleton_subset_iff.2 hf)
  exact hle ha

/-- `R(-p) → R(p)ᵐᵒᵖ`. -/
noncomputable def negToOp : R_31 prm.neg →ₐ[prm.K] (R_31 prm)ᵐᵒᵖ :=
  Ideal.Quotient.liftₐ (cKS prm.neg) (MonoidAlgebra.lift prm.K (R_31 prm)ᵐᵒᵖ _ (negToOpMon prm))
    (cKS_le_ker prm.neg _ (by
      rw [cAlg, MonoidAlgebra.lift_single, one_smul]
      change op (basisElem prm (ofNeg prm (cS prm.neg))) = 0
      rw [ofNeg_cS, basisElem_eq_zero_of_notMem_T cS_notMem_T, op_zero]))

/-- `R(p) → R(-p)ᵐᵒᵖ`. -/
noncomputable def toNegOp : R_31 prm →ₐ[prm.K] (R_31 prm.neg)ᵐᵒᵖ :=
  Ideal.Quotient.liftₐ (cKS prm) (MonoidAlgebra.lift prm.K (R_31 prm.neg)ᵐᵒᵖ _ (toNegOpMon prm))
    (cKS_le_ker prm _ (by
      rw [cAlg, MonoidAlgebra.lift_single, one_smul]
      change op (basisElem prm.neg (toNeg prm (cS prm))) = 0
      rw [toNeg_cS, basisElem_eq_zero_of_notMem_T cS_notMem_T, op_zero]))

theorem negToOp_basisElem (h : S prm.neg) :
    negToOp prm (basisElem prm.neg h) = op (basisElem prm (ofNeg prm h)) := by
  change MonoidAlgebra.lift prm.K (R_31 prm)ᵐᵒᵖ _ (negToOpMon prm) (MonoidAlgebra.single h 1) = _
  rw [MonoidAlgebra.lift_single, one_smul]
  rfl

theorem toNegOp_basisElem (s : S prm) :
    toNegOp prm (basisElem prm s) = op (basisElem prm.neg (toNeg prm s)) := by
  change MonoidAlgebra.lift prm.K (R_31 prm.neg)ᵐᵒᵖ _ (toNegOpMon prm) (MonoidAlgebra.single s 1) = _
  rw [MonoidAlgebra.lift_single, one_smul]
  rfl

theorem unop_negToOp_unop_toNegOp (x : R_31 prm) :
    unop (negToOp prm (unop (toNegOp prm x))) = x := by
  have key : (AlgHom.opComm (negToOp prm)).comp (toNegOp prm) = AlgHom.id prm.K (R_31 prm) := by
    refine Ideal.Quotient.algHom_ext _ (MonoidAlgebra.algHom_ext (fun s => ?_) (Subsingleton.elim _ _))
    change unop (negToOp prm (unop (toNegOp prm (basisElem prm s)))) = basisElem prm s
    rw [toNegOp_basisElem, unop_op, negToOp_basisElem, unop_op, ofNeg_toNeg]
  exact congrArg (fun φ : R_31 prm →ₐ[prm.K] R_31 prm => φ x) key

theorem unop_toNegOp_unop_negToOp (x : R_31 prm.neg) :
    unop (toNegOp prm (unop (negToOp prm x))) = x := by
  have key : (AlgHom.opComm (toNegOp prm)).comp (negToOp prm) =
      AlgHom.id prm.K (R_31 prm.neg) := by
    refine Ideal.Quotient.algHom_ext _ (MonoidAlgebra.algHom_ext (fun s => ?_) (Subsingleton.elim _ _))
    change unop (toNegOp prm (unop (negToOp prm (basisElem prm.neg s)))) = basisElem prm.neg s
    rw [negToOp_basisElem, unop_op, toNegOp_basisElem, unop_op, toNeg_ofNeg]
  exact congrArg (fun φ : R_31 prm.neg →ₐ[prm.K] R_31 prm.neg => φ x) key

/-- **`R(K, p)ᵐᵒᵖ ≅ R(K, -p)`.** -/
noncomputable def opEquiv : (R_31 prm)ᵐᵒᵖ ≃+* R_31 prm.neg where
  toFun x := unop (toNegOp prm (unop x))
  invFun y := negToOp prm y
  left_inv x := by
    change negToOp prm (unop (toNegOp prm (unop x))) = x
    apply unop_injective
    exact unop_negToOp_unop_toNegOp prm (unop x)
  right_inv y := unop_toNegOp_unop_negToOp prm y
  map_mul' x y := by simp
  map_add' x y := by simp

theorem opEquiv_op_basisElem (s : S prm) :
    opEquiv prm (op (basisElem prm s)) = basisElem prm.neg (toNeg prm s) := by
  change unop (toNegOp prm (basisElem prm s)) = _
  rw [toNegOp_basisElem, unop_op]

/-- **Transport, left to right**: a left property of `R(K, p)` is the right property of
`R(K, -p)`. -/
theorem left_iff_right_neg (P : RingProperty.{u}) : P.left (R_31 prm) ↔ P.right (R_31 prm.neg) :=
  ⟨fun h => P.well_defined ((RingEquiv.opOp (R_31 prm)).trans (opEquiv prm).op) h,
    fun h => P.well_defined ((RingEquiv.opOp (R_31 prm)).trans (opEquiv prm).op).symm h⟩

/-- **Transport, right to left**: a right property of `R(K, p)` is the left property of
`R(K, -p)`. -/
theorem right_iff_left_neg (P : RingProperty.{u}) : P.right (R_31 prm) ↔ P.left (R_31 prm.neg) :=
  ⟨fun h => P.well_defined (opEquiv prm) h, fun h => P.well_defined (opEquiv prm).symm h⟩

end R_31

end DartLean
