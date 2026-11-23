module

public import DartLean.Slop.Socle.LoewyModuleOps
public import DartLean.Slop.Socle.R93Tensor
public import DartLean.Slop.Rings.R_143.Def

@[expose] public section

namespace DartLean

variable (prm : R_143.Param)

/-! # Loewy lengths of `RING_000143 = T = [[A, A/L], [0, ℚ]]` (`DIM_000007`)

`A = R_142 = B ⊗_ℚ B` has Loewy length `3` on both sides, with (two-sided) socle `C ⊗ C`, and every
nonzero two-sided ideal of `A` contains `C ⊗ C`.  `L = prm.L` is DaRT's free parameter, a left ideal
of projective dimension `1`; both values depend on it, and DaRT records neither.

* **Right** (`R_143_loewyLength_op_eq`): `3` if `C ⊗ C ⊆ L`, else `4`.  The right socle of `T` is
  `π⁻¹(X)` (`π : T ↠ A` the corner map) with `X = {a ∈ C ⊗ C | a (A/L) = 0}`
  (`R_143_mem_socle_op_iff`); `X` is a right ideal killing `A/L`, so `A X ⊆ L`, and `X ≠ 0` forces
  `C ⊗ C ⊆ A X ⊆ L`.  So `X = C ⊗ C` if `C ⊗ C ⊆ L` and `X = 0` otherwise, and
  `ℓ(T_T) = 1 + ℓ(T / Soc) = 1 + ℓ(A_A / X)`, which is `1 + 2` or `1 + 3`.
* **Left** (`R_143_loewyLength_eq`): `4` if the left `A`-module `A/L` has Loewy length `3`, else
  `3`.  `T = Te₁ ⊕ Te₂` as left modules; `Te₁ ≅ A` (through `π`) has length `3`; `Te₂ = [[0, A/L],
  [0, ℚ]]` contains `K = [[0, A/L], [0, 0]] ≅ A/L` and every submodule of `Te₂` lies in `K` or is
  `Te₂` (an element with nonzero `ℚ`-entry generates `Te₂`), so `ℓ(Te₂) = ℓ(A/L) + 1`.  As
  `ℓ(A/L) ≤ ℓ(A) = 3`, `ℓ(T) = max 3 (ℓ(A/L) + 1)`. -/

open MulOpposite LoewyOps

namespace R_143

/-- The corner map `π : T ↠ A`, `[[a, n], [0, b]] ↦ a`. -/
noncomputable def piA : R_143 prm →+* R_142 where
  toFun t := t.fst.1
  map_one' := rfl
  map_mul' p q := by
    change (p * q).fst.1 = p.fst.1 * q.fst.1
    rw [R_143.fst_mul prm]
    rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem piA_surjective : Function.Surjective (piA prm) := fun a => ⟨R_143.diag prm (a, 0), rfl⟩

/-! ## The right Loewy length -/

/-- `πᵒᵖ : Tᵒᵖ ↠ Aᵒᵖ`. -/
noncomputable abbrev piOp : (R_143 prm)ᵐᵒᵖ →+* R_142ᵐᵒᵖ := RingHom.op (piA prm)

theorem piOp_surjective : Function.Surjective (piOp prm) := fun a =>
  ⟨op (R_143.diag prm (a.unop, 0)), rfl⟩

/-- `πᵒᵖ` as a semilinear map of left modules. -/
noncomputable def piOpSL : (R_143 prm)ᵐᵒᵖ →ₛₗ[piOp prm] R_142ᵐᵒᵖ where
  toFun := piOp prm
  map_add' := map_add (piOp prm)
  map_smul' t x := map_mul (piOp prm) t x

/-- If `Soc(T_T) = π⁻¹(X)`, then `T_T / Soc` and `A_A / X` have the same Loewy length. -/
theorem loewyLength_quot_socle_eq {X : Submodule R_142ᵐᵒᵖ R_142ᵐᵒᵖ}
    (hX : ∀ x : (R_143 prm)ᵐᵒᵖ, x ∈ Ring.socle (R_143 prm)ᵐᵒᵖ ↔ piOp prm x ∈ X) :
    loewyLength (R_143 prm)ᵐᵒᵖ ((R_143 prm)ᵐᵒᵖ ⧸ TauCeti.socle (R_143 prm)ᵐᵒᵖ (R_143 prm)ᵐᵒᵖ) =
      loewyLength R_142ᵐᵒᵖ (R_142ᵐᵒᵖ ⧸ X) := by
  let g := (TauCeti.socle (R_143 prm)ᵐᵒᵖ (R_143 prm)ᵐᵒᵖ).liftQ
      (X.mkQ.comp (piOpSL prm)) (fun x hx => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact (hX x).1 hx)
  refine loewyLength_eq_of_semilinear (piOp_surjective prm) g ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
    rw [LinearMap.mem_ker] at hz
    change X.mkQ (piOp prm x) = 0 at hz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (hX x).2 hz
  · intro z
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨x, rfl⟩ := piOp_surjective prm a
    exact ⟨Submodule.mkQ _ x, rfl⟩

theorem loewyLength_op_le_succ_iff {X : Submodule R_142ᵐᵒᵖ R_142ᵐᵒᵖ}
    (hX : ∀ x : (R_143 prm)ᵐᵒᵖ, x ∈ Ring.socle (R_143 prm)ᵐᵒᵖ ↔ piOp prm x ∈ X) (k : ℕ) :
    loewyLengthRight (R_143 prm) ≤ ((k + 1 : ℕ) : WithTop Ordinal) ↔
      loewyLength R_142ᵐᵒᵖ (R_142ᵐᵒᵖ ⧸ X) ≤ (k : WithTop Ordinal) := by
  rw [loewyLengthRight, loewyLengthLeft, loewyLength_le_succ_iff_quotient_socle,
    loewyLength_quot_socle_eq prm hX]

/-- The two-sided ideal of `A` killing `A/L`. -/
noncomputable def annN : TwoSidedIdeal R_142 :=
  TwoSidedIdeal.mk' {a | ∀ m : R_143N prm, a • m = 0} (fun m => zero_smul _ m)
    (fun ha hb m => by rw [add_smul, ha m, hb m, add_zero])
    (fun ha m => by rw [neg_smul, ha m, neg_zero])
    (fun {a b} hb m => by rw [mul_smul, hb m, smul_zero])
    (fun {a b} ha m => by rw [mul_smul, ha (b • m)])

theorem mem_annN {a : R_142} : a ∈ annN prm ↔ ∀ m : R_143N prm, a • m = 0 := by
  rw [annN, TwoSidedIdeal.mem_mk']
  rfl

/-- `C ⊗ C ⊆ L` iff some nonzero `a ∈ A` kills `A/L`, i.e. iff `annN ≠ 0`. -/
theorem socle_le_of_annN {a : R_142} (ha : a ≠ 0) (hann : ∀ m : R_143N prm, a • m = 0) :
    Ring.socle R_142 ≤ prm.L := by
  have hI : annN prm ≠ ⊥ := fun h => ha (by
    have : a ∈ annN prm := (mem_annN prm).2 hann
    rwa [h, TwoSidedIdeal.mem_bot] at this)
  intro c hc
  have hcI : c ∈ annN prm := R_142.mem_of_ne_bot hI ((R_142.mem_socle_iff c).1 hc)
  have := (mem_annN prm).1 hcI (Submodule.Quotient.mk 1)
  rwa [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at this

theorem smul_eq_zero_of_isBot (hCC : Ring.socle R_142 ≤ prm.L) {a : R_142} (ha : R_142.IsBot a)
    (m : R_143N prm) : a • m = 0 := by
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ m
  rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    smul_eq_mul]
  exact hCC ((R_142.mem_socle_iff _).2 (R_142.isBot_mul_right ha b))

end R_143

open R_143

/-! ## The left Loewy length -/

namespace R_143

/-- `e₁ = [[1, 0], [0, 0]]`. -/
noncomputable def e1 : R_143 prm := TrivSqZeroExt.inl ((1 : R_142), (0 : ℚ))

/-- `e₂ = [[0, 0], [0, 1]]`. -/
noncomputable def e2 : R_143 prm := TrivSqZeroExt.inl ((0 : R_142), (1 : ℚ))

theorem e1_add_e2 : e1 prm + e2 prm = 1 := by
  rw [e1, e2, ← TrivSqZeroExt.inl_add]
  exact congrArg TrivSqZeroExt.inl (Prod.ext (add_zero 1) (zero_add 1))

/-- `Te₁`, the first column `[[a, 0], [0, 0]]`. -/
noncomputable def C1 : Submodule (R_143 prm) (R_143 prm) where
  carrier := {x | x.fst.2 = 0 ∧ x.snd = 0}
  add_mem' {x y} hx hy := ⟨by
    change x.fst.2 + y.fst.2 = 0
    rw [hx.1, hy.1, add_zero], by
    change x.snd + y.snd = 0
    rw [hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' t x hx := ⟨by
    change (t * x).fst.2 = 0
    rw [R_143.fst_mul prm]
    change t.fst.2 * x.fst.2 = 0
    rw [hx.1, mul_zero], by
    change (t * x).snd = 0
    rw [R_143.snd_mul prm, hx.2, smul_zero, R_143.op_smul_def prm]
    change (0 : R_143N prm) + x.fst.2 • t.snd = 0
    rw [hx.1, zero_smul, add_zero]⟩

/-- `Te₂`, the second column `[[0, n], [0, b]]`. -/
noncomputable def C2 : Submodule (R_143 prm) (R_143 prm) where
  carrier := {x | x.fst.1 = 0}
  add_mem' {x y} hx hy := by
    change x.fst.1 + y.fst.1 = 0
    rw [hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' t x hx := by
    change (t * x).fst.1 = 0
    rw [R_143.fst_mul prm]
    change t.fst.1 * x.fst.1 = 0
    rw [hx, mul_zero]

/-- `K = [[0, n], [0, 0]] ⊆ Te₂`, a copy of `A/L`. -/
noncomputable def K : Submodule (R_143 prm) (C2 prm) where
  carrier := {x | x.val.fst.2 = 0}
  add_mem' {x y} hx hy := by
    change x.val.fst.2 + y.val.fst.2 = 0
    rw [hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' t x hx := by
    change (t * x.val).fst.2 = 0
    rw [R_143.fst_mul prm]
    change t.fst.2 * x.val.fst.2 = 0
    rw [hx, mul_zero]

theorem fst_eq_zero_of_mem_K (x : K prm) : x.val.val.fst = 0 := Prod.ext x.val.property x.property

/-- `Te₁ ≅ A` through `π`. -/
noncomputable def fC1 : C1 prm →ₛₗ[piA prm] R_142 where
  toFun x := x.val.fst.1
  map_add' _ _ := rfl
  map_smul' t x := by
    change (t * x.val).fst.1 = t.fst.1 * x.val.fst.1
    rw [R_143.fst_mul prm]
    rfl

theorem fC1_bijective : Function.Bijective (fC1 prm) := by
  refine ⟨fun x y h => Subtype.ext (TrivSqZeroExt.ext (Prod.ext h (x.property.1.trans y.property.1.symm))
    (x.property.2.trans y.property.2.symm)), fun a => ⟨⟨TrivSqZeroExt.inl (a, 0), rfl, rfl⟩, rfl⟩⟩

/-- `K ≅ A/L` through `π`. -/
noncomputable def fK : K prm →ₛₗ[piA prm] (R_143N prm) where
  toFun x := x.val.val.snd
  map_add' _ _ := rfl
  map_smul' t x := by
    change (t * x.val.val).snd = t.fst.1 • x.val.val.snd
    rw [R_143.snd_mul prm, fst_eq_zero_of_mem_K prm x, op_zero, zero_smul, add_zero,
      R_143.smul_def prm]

theorem fK_bijective : Function.Bijective (fK prm) := by
  refine ⟨fun x y h => Subtype.ext (Subtype.ext (TrivSqZeroExt.ext
    ((fst_eq_zero_of_mem_K prm x).trans (fst_eq_zero_of_mem_K prm y).symm)
    (h : x.val.val.snd = y.val.val.snd))), fun n =>
      ⟨⟨⟨TrivSqZeroExt.inr n, rfl⟩, rfl⟩, rfl⟩⟩

/-- An element of `Te₂` with nonzero `ℚ`-entry generates `Te₂`. -/
theorem local_C2 (U : Submodule (R_143 prm) (C2 prm)) : U ≤ K prm ∨ U = ⊤ := by
  by_cases hU : U ≤ K prm
  · exact Or.inl hU
  refine Or.inr (eq_top_iff.2 fun y _ => ?_)
  obtain ⟨x, hxU, hxK⟩ := Set.not_subset.1 hU
  set b : ℚ := x.val.fst.2 with hb
  have hb0 : b ≠ 0 := hxK
  let t : R_143 prm := ((0, y.val.fst.2 * b⁻¹), b⁻¹ • y.val.snd)
  have : t • x = y := by
    refine Subtype.ext (TrivSqZeroExt.ext (Prod.ext ?_ ?_) ?_)
    · change (t * x.val).fst.1 = y.val.fst.1
      rw [R_143.fst_mul prm, y.property]
      change (0 : R_142) * x.val.fst.1 = 0
      rw [zero_mul]
    · change (t * x.val).fst.2 = y.val.fst.2
      rw [R_143.fst_mul prm]
      change y.val.fst.2 * b⁻¹ * x.val.fst.2 = y.val.fst.2
      rw [← hb, mul_assoc, inv_mul_cancel₀ hb0, mul_one]
    · change (t * x.val).snd = y.val.snd
      rw [R_143.snd_mul prm, R_143.smul_def prm, R_143.op_smul_def prm]
      change (0 : R_142) • x.val.snd + x.val.fst.2 • (b⁻¹ • y.val.snd) = y.val.snd
      rw [zero_smul, zero_add, ← hb, smul_smul, mul_inv_cancel₀ hb0, one_smul]
  rw [← this]
  exact U.smul_mem t hxU

theorem K_ne_top : K prm ≠ ⊤ := fun h => by
  have : (⟨e2 prm, rfl⟩ : C2 prm) ∈ K prm := h ▸ Submodule.mem_top
  exact one_ne_zero (α := ℚ) this

theorem loewySeries_quot_K : loewySeries (R_143 prm) (C2 prm ⧸ K prm) ((1 : ℕ) : Ordinal) = ⊤ := by
  have : IsCoatom (K prm) := ⟨K_ne_top prm,
      fun U hU => (local_C2 prm U).resolve_left (not_le_of_gt hU)⟩
  have : IsSimpleModule (R_143 prm) (C2 prm ⧸ K prm) := isSimpleModule_iff_isCoatom.2 this
  rw [Nat.cast_one, loewySeries_one, TauCeti.socle_eq_top_iff]
  infer_instance

/-- Right multiplication by `e` as a map onto a column. -/
noncomputable def toCol (C : Submodule (R_143 prm) (R_143 prm)) (e : R_143 prm)
    (he : ∀ t, t * e ∈ C) :
    (R_143 prm) →ₗ[R_143 prm] C :=
  LinearMap.codRestrict C (LinearMap.toSpanSingleton (R_143 prm) (R_143 prm) e) he

theorem toCol_surjective {C : Submodule (R_143 prm) (R_143 prm)}
    {e : R_143 prm} (he : ∀ t, t * e ∈ C)
    (hid : ∀ y ∈ C, y * e = y) : Function.Surjective (toCol prm C e he) :=
  fun y => ⟨y.val, Subtype.ext (hid y.val y.property)⟩

theorem mul_e1_mem (t : R_143 prm) : t * e1 prm ∈ C1 prm := by
  refine ⟨?_, ?_⟩
  · rw [R_143.fst_mul prm]
    change t.fst.2 * 0 = 0
    rw [mul_zero]
  · rw [R_143.snd_mul prm, R_143.op_smul_def prm]
    change t.fst • (0 : R_143N prm) + (0 : ℚ) • t.snd = 0
    rw [smul_zero, zero_smul, add_zero]

theorem mul_e1_of_mem (y : R_143 prm) (hy : y ∈ C1 prm) : y * e1 prm = y := by
  refine TrivSqZeroExt.ext (Prod.ext ?_ ?_) ?_
  · rw [R_143.fst_mul prm]
    change y.fst.1 * 1 = y.fst.1
    rw [mul_one]
  · rw [R_143.fst_mul prm]
    change y.fst.2 * 0 = y.fst.2
    rw [mul_zero, hy.1]
  · rw [R_143.snd_mul prm, R_143.op_smul_def prm]
    change y.fst • (0 : R_143N prm) + (0 : ℚ) • y.snd = y.snd
    rw [smul_zero, zero_smul, add_zero, hy.2]

theorem mul_e2_mem (t : R_143 prm) : t * e2 prm ∈ C2 prm := by
  change (t * e2 prm).fst.1 = 0
  rw [R_143.fst_mul prm]
  change t.fst.1 * 0 = 0
  rw [mul_zero]

theorem mul_e2_of_mem (y : R_143 prm) (hy : y ∈ C2 prm) : y * e2 prm = y := by
  refine TrivSqZeroExt.ext (Prod.ext ?_ ?_) ?_
  · rw [R_143.fst_mul prm]
    change y.fst.1 * 0 = y.fst.1
    rw [mul_zero]
    exact hy.symm
  · rw [R_143.fst_mul prm]
    change y.fst.2 * 1 = y.fst.2
    rw [mul_one]
  · rw [R_143.snd_mul prm, R_143.op_smul_def prm]
    change y.fst • (0 : R_143N prm) + (1 : ℚ) • y.snd = y.snd
    rw [smul_zero, one_smul, zero_add]

theorem C1_sup_C2 : C1 prm ⊔ C2 prm = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x = x * e1 prm + x * e2 prm := by rw [← mul_add, e1_add_e2 prm, mul_one]
  rw [hx]
  exact Submodule.add_mem_sup (mul_e1_mem prm x) (mul_e2_mem prm x)

theorem series_C1_iff (n : ℕ) :
    loewySeries (R_143 prm) (C1 prm) n = ⊤ ↔ loewySeries R_142 R_142 n = ⊤ := by
  rw [← loewyLength_le_nat_iff, ← loewyLength_le_nat_iff,
    loewyLength_eq_of_semilinear (piA_surjective prm) (fC1 prm) (fC1_bijective prm)]

theorem series_K_iff (n : ℕ) :
    loewySeries (R_143 prm) (K prm) n = ⊤ ↔ loewySeries R_142 (R_143N prm) n = ⊤ := by
  rw [← loewyLength_le_nat_iff, ← loewyLength_le_nat_iff,
    loewyLength_eq_of_semilinear (piA_surjective prm) (fK prm) (fK_bijective prm)]

theorem series_T_of (n : ℕ) (h1 : loewySeries R_142 R_142 n = ⊤)
    (h2 : loewySeries R_142 (R_143N prm) ((n - 1 : ℕ) : Ordinal) = ⊤) (hn : 1 ≤ n) :
    loewySeries (R_143 prm) (R_143 prm) n = ⊤ := by
  refine loewySeries_eq_top_of_sup (C1_sup_C2 prm) ((series_C1_iff prm n).2 h1) ?_
  have := loewySeries_eq_top_of_submodule ((series_K_iff prm (n - 1)).2 h2) (loewySeries_quot_K prm)
  rwa [Nat.sub_add_cancel hn] at this

end R_143

end DartLean
