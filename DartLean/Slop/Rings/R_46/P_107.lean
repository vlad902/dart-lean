module

public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.Rings.R_46.P_156
public import DartLean.Slop.Rings.R_46.Properties

@[expose] public section

namespace DartLean

open IdealHomExtension

namespace R_46

/-- The first row `T = {[[a, n], [0, 0]]} = R e₁₁ + R e₁₂`. -/
noncomputable def T : Ideal R_46 := DartLean.R_46.K1 ⊔ L2

theorem mem_T {x : R_46} (hx : x ∈ T) : ∃ a n : ZMod 2, x = R_46.mk a 0 n := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c, rfl⟩ := DartLean.R_46.mem_K1 hy
  obtain ⟨d, rfl⟩ := mem_L2 hz
  exact ⟨c, d, by rw [R_46.mk_add_mk]; simp⟩

theorem mk_mem_T (a n : ZMod 2) : R_46.mk a 0 n ∈ T := by
  have h1 : R_46.mk a 0 0 ∈ DartLean.R_46.K1 := by
    have : R_46.mk a 0 0 = R_46.mk a 0 0 • R_46.mk 1 0 0 := by
      rw [smul_eq_mul, R_46.mk_mul_mk]; simp
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have h2 : R_46.mk 0 0 n ∈ L2 := by
    have : R_46.mk 0 0 n = R_46.mk n 0 0 • R_46.mk 0 0 1 := by
      rw [smul_eq_mul, R_46.mk_mul_mk]; simp
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have := Submodule.add_mem_sup h1 h2
  rw [R_46.mk_add_mk] at this
  simpa [T] using this

/-- `[[a, n], [0, 0]] ↦ [[n, 0], [0, 0]]`: left linear on the first row, with simple image. -/
noncomputable def f : T →ₗ[R_46] R_46 where
  toFun x := R_46.mk (DartLean.R_46.nn x.val) 0 0
  map_add' x y := by
    obtain ⟨a, n, hx⟩ := mem_T x.property
    obtain ⟨a', n', hy⟩ := mem_T y.property
    simp only [Submodule.coe_add, hx, hy, R_46.mk_add_mk, DartLean.R_46.nn_mk]
    simp
  map_smul' r x := by
    obtain ⟨a, n, hx⟩ := mem_T x.property
    obtain ⟨a', b', n', rfl⟩ := R_46.exists_mk r
    simp only [Submodule.coe_smul, hx, smul_eq_mul, RingHom.id_apply, R_46.mk_mul_mk, DartLean.R_46.nn_mk]
    simp

theorem range_f : LinearMap.range f = DartLean.R_46.K1 := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change R_46.mk (DartLean.R_46.nn x.val) 0 0 ∈ DartLean.R_46.K1
    have : R_46.mk (DartLean.R_46.nn x.val) 0 0 = R_46.mk (DartLean.R_46.nn x.val) 0 0 • R_46.mk 1 0 0 := by
      rw [smul_eq_mul, R_46.mk_mul_mk]; simp
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · intro y hy
    obtain ⟨c, rfl⟩ := DartLean.R_46.mem_K1 hy
    exact ⟨⟨R_46.mk 0 0 c, mk_mem_T 0 c⟩, by simp [f, DartLean.R_46.nn_mk]⟩

end R_46

/-- `RING_000046` lacks (left) simple-injectivity (`PROP_000107`): `f(e₁₁) = 0`, `f(e₁₂) = e₁₁` on
the first row `T = F₂e₁₁ + F₂e₁₂` has simple image `F₂ e₁₁`, but an extension is right
multiplication by some `c`, and `e₁₂ c` has zero `(1,1)`-entry. -/
@[dart_ring_property]
theorem not_P_107_left_R_46 : ¬ P_107.left R_46 := by
  intro h
  have hsimple : IsSimpleModule R_46 (LinearMap.range R_46.f) := by
    rw [R_46.range_f, isSimpleModule_iff_isAtom]
    exact R_46.isAtom_L1
  obtain ⟨g, hg⟩ := h _ R_46.f hsimple
  obtain ⟨α, β, ν, hc⟩ := R_46.exists_mk (g 1)
  have h1 := hg (R_46.mk 0 0 1) (R_46.mk_mem_T 0 1)
  have h2 : g (R_46.mk 0 0 1) = R_46.mk 0 0 1 * g 1 := by
    conv_lhs => rw [← mul_one (R_46.mk 0 0 1)]
    rw [← smul_eq_mul, map_smul, smul_eq_mul]
  rw [h2, ← hc, R_46.mk_mul_mk] at h1
  have h3 : R_46.mk (0 * α) (0 * β) (0 * ν + 1 * R_46residue β) =
      R_46.mk (DartLean.R_46.nn (R_46.mk 0 0 1)) 0 0 := h1
  rw [DartLean.R_46.nn_mk] at h3
  have := (R_46.mk_eq_mk_iff.mp h3).1
  simp at this

namespace R_46.Op

open MulOpposite

/-- `half' y = b` if `y = 2 b` (unique, `ℤ_(2)` being a domain), else `0`. -/
noncomputable def half' (y : R_69) : R_69 := by
  classical
  exact if h : ∃ b, y = 2 * b then h.choose else 0

theorem half'_two_mul (b : R_69) : half' (2 * b) = b := by
  classical
  have h : ∃ c, 2 * b = 2 * c := ⟨b, rfl⟩
  unfold half'
  simp only [h, ↓reduceDIte]
  exact mul_left_cancel₀ R_69_two_ne_zero h.choose_spec.symm

/-- The right ideal `{[[a, n], [0, 2b]]}`. -/
noncomputable def T' : Ideal R_46ᵐᵒᵖ := E ⊔ rspan (R_46.mk 0 2 0)

theorem mem_T' {z : R_46ᵐᵒᵖ} (hz : z ∈ T') : ∃ (a n : ZMod 2) (b : R_69),
    z = op (R_46.mk a (2 * b) n) := by
  obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨y0, rfl⟩ : ∃ y0 : R_46, op y0 = y := ⟨y.unop, rfl⟩
  obtain ⟨w0, rfl⟩ : ∃ w0 : R_46, op w0 = w := ⟨w.unop, rfl⟩
  obtain ⟨a, n, rfl⟩ := mem_E_iff.mp hy
  obtain ⟨r, rfl⟩ := mem_rspan.mp hw
  obtain ⟨a', b', n', rfl⟩ := R_46_exists_mk r
  refine ⟨a, n, b', ?_⟩
  rw [← op_add, R_46.mk_mul_mk, R_46.mk_add_mk]
  simp

theorem mk_mem_T' (a n : ZMod 2) (b : R_69) : op (R_46.mk a (2 * b) n) ∈ T' := by
  have h1 : op (R_46.mk a 0 n) ∈ E := mem_E_iff.mpr ⟨a, n, rfl⟩
  have h2 : op (R_46.mk 0 (2 * b) 0) ∈ rspan (R_46.mk 0 2 0) :=
    mem_rspan.mpr ⟨R_46.mk 0 b 0, by
      rw [R_46.mk_mul_mk]; simp⟩
  have := Submodule.add_mem_sup h1 h2
  rw [← op_add, R_46.mk_add_mk] at this
  simpa [T'] using this

/-- `[[a, n], [0, 2b]] ↦ [[0, b̄], [0, 0]]`: right linear with simple image. -/
noncomputable def fR : T' →ₗ[R_46ᵐᵒᵖ] R_46ᵐᵒᵖ where
  toFun z := op (R_46.mk 0 0 (R_46residue (half' z.val.unop.fst.2)))
  map_add' z z' := by
    obtain ⟨a, n, b, hz⟩ := mem_T' z.property
    obtain ⟨a', n', b', hz'⟩ := mem_T' z'.property
    simp only [Submodule.coe_add, hz, hz', ← op_add, unop_op, R_46.mk_add_mk, R_46_fst_mk]
    rw [show (2 * b + 2 * b' : R_69) = 2 * (b + b') by ring, half'_two_mul, half'_two_mul,
      half'_two_mul, map_add]
    simp
  map_smul' r z := by
    obtain ⟨a, n, b, hz⟩ := mem_T' z.property
    obtain ⟨a', b', n', hr⟩ := R_46_exists_mk r.unop
    have hr' : r = op (R_46.mk a' b' n') := by rw [← hr]; rfl
    simp only [Submodule.coe_smul, hz, hr', smul_eq_mul, ← op_mul, unop_op, RingHom.id_apply,
      R_46.mk_mul_mk, R_46_fst_mk]
    rw [show (2 * b * b' : R_69) = 2 * (b * b') by ring, half'_two_mul, half'_two_mul, map_mul]
    simp

theorem half'_zero : half' 0 = 0 := by simpa using half'_two_mul 0

theorem fR_apply (a n : ZMod 2) (b : R_69) :
    fR ⟨op (R_46.mk a (2 * b) n), mk_mem_T' a n b⟩ = op (R_46.mk 0 0 (R_46residue b)) := by
  change op (R_46.mk 0 0 (R_46residue (half' (R_46.mk a (2 * b) n).fst.2))) = _
  rw [R_46_fst_mk, half'_two_mul]

theorem range_fR : LinearMap.range fR = N := by
  have hle : LinearMap.range fR ≤ N := by
    rintro _ ⟨z, rfl⟩
    change op (R_46.mk 0 0 (R_46residue (half' z.val.unop.fst.2))) ∈ N
    exact mem_N_iff.mpr ⟨_, rfl⟩
  have hne : LinearMap.range fR ≠ ⊥ := by
    intro h
    have : fR ⟨op (R_46.mk 0 (2 * 1) 0), mk_mem_T' 0 0 1⟩ ∈ LinearMap.range fR := ⟨_, rfl⟩
    rw [h, Submodule.mem_bot, fR_apply, map_one] at this
    have := R_46_mk_ne_zero (a := 0) (b := 0) (n := 1) (by simp)
    exact this (op_injective ‹_›)
  exact (isAtom_N.le_iff.mp hle).resolve_left hne

end R_46.Op

/-- `RING_000046` lacks (right) simple-injectivity (`PROP_000107`): on the right ideal
`T = {[[a, n], [0, 2b]]}`, `f([[a, n], [0, 2b]]) = b̄ e₁₂` is right linear with simple image
`F₂ e₁₂`, but an extension would be left multiplication by some `c`, and `c · 2e₂₂` has zero
`(1,2)`-entry while `f(2e₂₂) = e₁₂`. -/
@[dart_ring_property]
theorem not_P_107_right_R_46 : ¬ P_107.right R_46 := by
  intro h
  have hsimple : IsSimpleModule R_46ᵐᵒᵖ (LinearMap.range R_46.Op.fR) := by
    rw [R_46.Op.range_fR, isSimpleModule_iff_isAtom]
    exact R_46.Op.isAtom_N
  obtain ⟨g, hg⟩ := h _ R_46.Op.fR hsimple
  have h1 := hg (MulOpposite.op (R_46.mk 0 (2 * 1) 0)) (R_46.Op.mk_mem_T' 0 0 1)
  rw [R_46.Op.fR_apply] at h1
  have h2 : g (MulOpposite.op (R_46.mk 0 (2 * 1) 0)) =
      MulOpposite.op (R_46.mk 0 (2 * 1) 0) * g 1 := by
    conv_lhs => rw [← mul_one (MulOpposite.op (R_46.mk 0 (2 * 1) 0))]
    rw [← smul_eq_mul, map_smul, smul_eq_mul]
  rw [h2] at h1
  obtain ⟨α, β, ν, hc⟩ := R_46_exists_mk (g 1).unop
  have h3 : (g 1) = MulOpposite.op (R_46.mk α β ν) := by rw [← hc]; rfl
  rw [h3, ← MulOpposite.op_mul, R_46.mk_mul_mk] at h1
  have h4 := (R_46.mk_eq_mk_iff.mp (MulOpposite.op_injective h1)).2.2
  have h2r : R_46residue 2 = 0 := by rw [map_ofNat]; decide
  simp [h2r] at h4

end DartLean
