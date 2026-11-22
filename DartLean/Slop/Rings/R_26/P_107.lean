module

public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.Rings.R_26.Iso
public import DartLean.Slop.Rings.R_26.R30Hom
public import DartLean.Slop.Rings.R_30.Socle

@[expose] public section

namespace DartLean

open IdealHomExtension

/-! # `RING_000026` (`≅ RING_000030`) is neither left nor right simple-injective (`PROP_000107`)

In `R_30 = [[ℤ, F₂], [0, F₂]]`, with `u₁ = E₁₂`:

* **Left.**  On the left ideal `T = R·(2E₁₁) = {2k E₁₁}`, `f(2k E₁₁) = k̄ u₁` is left linear with
  simple image `F₂ u₁` (the Jacobson radical, a minimal left ideal), but every extension is right
  multiplication by some `c`, and `2E₁₁ · c = [[2c₁₁, 0], [0, 0]] ≠ u₁`.
* **Right.**  On the right ideal `T = {[[0, n], [0, β]]}`, `f(n u₁ + β E₂₂) = n E₂₂` is right
  linear with simple image `F₂ E₂₂`, but every extension is left multiplication by some `c`, and
  `c · u₁ = c̄₁₁ u₁ ≠ E₂₂`.

Both are transported to `R_26` along `R_26_ringEquiv_R_30`. -/

namespace R_30

/-- The left ideal `R·(2E₁₁) = {[[2k, 0], [0, 0]]}`. -/
noncomputable def twoE11 : Ideal R_30 := Ideal.span {mk 2 0 0}

theorem mem_twoE11 {x : R_30} : x ∈ twoE11 ↔ ∃ k : ℤ, x = mk (k * 2) 0 0 := by
  rw [twoE11, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨r.fst.1, ?_⟩
    rw [mul_mk_zero]
    have : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [mk_eq_mk_iff]
    exact ⟨rfl, rfl, by rw [mul_zero]⟩
  · rintro ⟨k, rfl⟩
    refine ⟨mk k 0 0, ?_⟩
    rw [mk_mul_mk, mk_eq_mk_iff]
    refine ⟨rfl, by ring, ?_⟩
    have : ((2 : ℤ) : ZMod 2) = 0 := by decide
    simp

/-- `2k E₁₁ ↦ k̄ E₁₂`. -/
noncomputable def halfOff : twoE11 →ₗ[R_30] R_30 where
  toFun x := mk 0 0 (((x : R_30).fst.1 / 2 : ℤ) : ZMod 2)
  map_add' x y := by
    obtain ⟨k, hk⟩ := mem_twoE11.mp x.property
    obtain ⟨l, hl⟩ := mem_twoE11.mp y.property
    simp only [Submodule.coe_add, hk, hl, mk_add_mk, fst_mk, mk_eq_mk_iff]
    refine ⟨by ring, by ring, ?_⟩
    rw [show (k * 2 + l * 2) / 2 = k + l by omega, show k * 2 / 2 = k by omega,
      show l * 2 / 2 = l by omega]
    push_cast; ring
  map_smul' c x := by
    obtain ⟨k, hk⟩ := mem_twoE11.mp x.property
    simp only [Submodule.coe_smul, smul_eq_mul, hk, RingHom.id_apply, mul_mk_zero, fst_mk]
    rw [mk_eq_mk_iff]
    refine ⟨by ring, rfl, ?_⟩
    rw [show c.fst.1 * (k * 2) / 2 = c.fst.1 * k by
      rw [← mul_assoc, Int.mul_ediv_cancel _ two_ne_zero], show k * 2 / 2 = k by omega]
    push_cast; ring

theorem range_halfOff : LinearMap.range halfOff = Ring.jacobson R_30 := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact R_30_mem_jacobson_iff_mk.mpr ⟨_, rfl⟩
  · intro y hy
    obtain ⟨q, rfl⟩ := R_30_mem_jacobson_iff_mk.mp hy
    refine ⟨⟨mk ((q.val : ℤ) * 2) 0 0, mem_twoE11.mpr ⟨_, rfl⟩⟩, ?_⟩
    change mk 0 0 ((((mk ((q.val : ℤ) * 2) 0 0).fst.1 / 2 : ℤ)) : ZMod 2) = mk 0 0 q
    rw [fst_mk, show (q.val : ℤ) * 2 / 2 = q.val by omega]
    simp

end R_30

theorem not_P_107_left_R_30_aux : ¬ P_107.left R_30 := by
  intro h
  have hsimple : IsSimpleModule R_30 (LinearMap.range R_30.halfOff) := by
    rw [R_30.range_halfOff, isSimpleModule_iff_isAtom]
    exact R_30_isAtom_jacobson
  obtain ⟨g, hg⟩ := h _ R_30.halfOff hsimple
  have hmem : R_30.mk 2 0 0 ∈ R_30.twoE11 := Ideal.subset_span rfl
  have h1 := hg _ hmem
  have h2 : g (R_30.mk 2 0 0) = R_30.mk 2 0 0 * g 1 := by
    conv_lhs => rw [← mul_one (R_30.mk 2 0 0)]
    rw [← smul_eq_mul, map_smul, smul_eq_mul]
  rw [h2] at h1
  change R_30.mk 2 0 0 * g 1 = R_30.mk 0 0 ((((R_30.mk 2 0 0).fst.1 / 2 : ℤ)) : ZMod 2) at h1
  rw [R_30.mk_mul, R_30.fst_mk, R_30.mk_eq_mk_iff] at h1
  have h3 : ((2 : ℤ) : ZMod 2) * (g 1).entry + 0 * (g 1).fst.2 = (((2 : ℤ) / 2 : ℤ) : ZMod 2) :=
    h1.2.2
  have : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [this] at h3
  norm_num at h3

namespace R_30

/-- `[[0, n], [0, β]] ↦ [[0, 0], [0, n]]`, a right-linear map on the right ideal `rightK`. -/
noncomputable def offToDiag : rightK →ₗ[R_30ᵐᵒᵖ] R_30ᵐᵒᵖ where
  toFun X := MulOpposite.op (mk 0 (X : R_30ᵐᵒᵖ).unop.entry 0)
  map_add' X Y := by
    simp only [Submodule.coe_add, MulOpposite.unop_add]
    rw [← MulOpposite.op_add, mk_add_mk, ← entryHom_apply, map_add]
    simp
  map_smul' C X := by
    obtain ⟨c, rfl⟩ : ∃ c : R_30, C = MulOpposite.op c := ⟨C.unop, rfl⟩
    have hX : (X : R_30ᵐᵒᵖ).unop.fst.1 = 0 := X.property
    simp only [Submodule.coe_smul, smul_eq_mul, RingHom.id_apply, MulOpposite.unop_mul]
    rw [← MulOpposite.op_mul, MulOpposite.op_inj, MulOpposite.unop_op, mul_eq, hX, mk_mul,
      entry_mk, mk_eq_mk_iff]
    refine ⟨by ring, by simp, by simp⟩

theorem range_offToDiag : LinearMap.range offToDiag = Ideal.span ({xDiag} : Set R_30ᵐᵒᵖ) := by
  apply le_antisymm
  · rintro _ ⟨X, rfl⟩
    exact mem_span_xDiag.mpr ⟨_, rfl⟩
  · intro Y hY
    obtain ⟨b, rfl⟩ := mem_span_xDiag.mp hY
    have hmem : MulOpposite.op (mk 0 0 b) ∈ rightK := by
      change (MulOpposite.op (mk 0 0 b)).unop.fst.1 = 0
      rw [MulOpposite.unop_op, fst_mk]
    refine ⟨⟨_, hmem⟩, ?_⟩
    change MulOpposite.op (mk 0 (MulOpposite.op (mk 0 0 b)).unop.entry 0) = _
    rw [MulOpposite.unop_op, entry_mk]

end R_30

theorem not_P_107_right_R_30_aux : ¬ P_107.right R_30 := by
  intro h
  have hsimple : IsSimpleModule R_30ᵐᵒᵖ (LinearMap.range R_30.offToDiag) := by
    rw [R_30.range_offToDiag, isSimpleModule_iff_isAtom]
    exact R_30.isAtom_span_xDiag
  obtain ⟨g, hg⟩ := h _ R_30.offToDiag hsimple
  have hmem : MulOpposite.op (R_30.mk 0 0 1) ∈ R_30.rightK := by
    change (MulOpposite.op (R_30.mk 0 0 1)).unop.fst.1 = 0
    rw [MulOpposite.unop_op, R_30.fst_mk]
  have h1 := hg _ hmem
  have h2 : g (MulOpposite.op (R_30.mk 0 0 1)) = MulOpposite.op (R_30.mk 0 0 1) * g 1 := by
    conv_lhs => rw [← mul_one (MulOpposite.op (R_30.mk 0 0 1))]
    rw [← smul_eq_mul, map_smul, smul_eq_mul]
  rw [h2] at h1
  change MulOpposite.op (R_30.mk 0 0 1) * g 1
    = MulOpposite.op (R_30.mk 0 (MulOpposite.op (R_30.mk 0 0 1)).unop.entry 0) at h1
  rw [R_30.op_mul, MulOpposite.op_inj, MulOpposite.unop_op, R_30.entry_mk, R_30.mul_mk,
    R_30.mk_eq_mk_iff] at h1
  have h3 := h1.2.1
  simp at h3

/-- **`RING_000026` is not left simple-injective** (`PROP_000107`), via `R_26 ≅ R_30`. -/
@[dart_ring_property]
theorem not_P_107_left_R_26 : ¬ P_107.left R_26 :=
  fun h => not_P_107_left_R_30_aux (P_107.well_defined R_26_ringEquiv_R_30 h)

/-- **`RING_000026` is not right simple-injective** (`PROP_000107`), via `R_26 ≅ R_30`. -/
@[dart_ring_property]
theorem not_P_107_right_R_26 : ¬ P_107.right R_26 :=
  fun h => not_P_107_right_R_30_aux (P_107.well_defined (RingEquiv.op R_26_ringEquiv_R_30) h)

end DartLean
