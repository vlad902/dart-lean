module

public import DartLean.Slop.Rings.R_195.P_156

@[expose] public section

namespace DartLean

namespace R_195

open IdealHomExtension

/-- The generator `2·E₁₁` (1-indexed) of the left ideal used to refute left simple-injectivity. -/
def g2 : ↥S_195 := e195 2 0 0 0 0 0 0 0

/-- The left ideal `R · 2E₁₁`. -/
def T107 : Ideal ↥S_195 := Ideal.span {g2}

theorem mem_T107 (x : ↥S_195) : x ∈ T107 ↔ ∃ k : ℤ, x = e195 (2 * k) 0 0 0 0 0 0 0 := by
  rw [T107, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective r
    refine ⟨a, ?_⟩
    rw [g2, e195_mul, R_195.e195_inj_iff_basics]
    simp [mul_comm]
  · rintro ⟨k, rfl⟩
    refine ⟨e195 k 0 0 0 0 0 0 0, ?_⟩
    rw [g2, e195_mul, R_195.e195_inj_iff_basics]
    simp [mul_comm]

/-- The left-linear map `2a·E₁₁ ↦ (a mod 2)·E₁₂` on `T107`. -/
def f107 : T107 →ₗ[↥S_195] ↥S_195 where
  toFun x := e195 0 (((πa x.val) / 2 : ℤ) : ZMod 2) 0 0 0 0 0 0
  map_add' x y := by
    obtain ⟨k, hk⟩ := (mem_T107 _).mp x.property
    obtain ⟨l, hl⟩ := (mem_T107 _).mp y.property
    have h : πa (x.val + y.val) / 2 = πa x.val / 2 + πa y.val / 2 := by
      rw [map_add, hk, hl, πa_e195, πa_e195]; omega
    rw [Submodule.coe_add, h, e195_add]
    simp
  map_smul' m x := by
    obtain ⟨k, hk⟩ := (mem_T107 _).mp x.property
    obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective m
    have h : πa (e195 a b c d u v w z * x.val) / 2 = a * (πa x.val / 2) := by
      rw [map_mul, hk, πa_e195, πa_e195]
      rw [show 2 * k / 2 = k by omega, show a * (2 * k) = 2 * (a * k) by ring]; omega
    rw [RingHom.id_apply, smul_eq_mul]
    change e195 0 (((πa (e195 a b c d u v w z * x.val)) / 2 : ℤ) : ZMod 2) 0 0 0 0 0 0 =
      e195 a b c d u v w z * e195 0 (((πa x.val) / 2 : ℤ) : ZMod 2) 0 0 0 0 0 0
    rw [h, e195_mul]
    simp

theorem range_f107 (y : ↥S_195) :
    y ∈ LinearMap.range f107 ↔ ∃ β : ZMod 2, y = e195 0 β 0 0 0 0 0 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨β, rfl⟩
    refine ⟨⟨e195 (2 * (β.val : ℤ)) 0 0 0 0 0 0 0, (mem_T107 _).mpr ⟨_, rfl⟩⟩, ?_⟩
    change e195 0 (((πa (e195 (2 * (β.val : ℤ)) 0 0 0 0 0 0 0)) / 2 : ℤ) : ZMod 2) 0 0 0 0 0 0 = _
    rw [πa_e195]
    simp

theorem isSimple_range_f107 : IsSimpleModule ↥S_195 (LinearMap.range f107) := by
  rw [isSimpleModule_iff_isAtom]
  refine ⟨?_, fun N hN => ?_⟩
  · intro h
    have : e195 0 1 0 0 0 0 0 0 ∈ LinearMap.range f107 := (range_f107 _).mpr ⟨1, rfl⟩
    rw [h] at this
    have := (R_195.e195_inj_iff_basics.mp ((Submodule.mem_bot ↥S_195).mp this |>.trans e195_zero)).2.1
    exact absurd this (by decide)
  · by_contra hne
    obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨β, rfl⟩ := (range_f107 x).mp (hN.le hxN)
    have hβ : β = 1 := by
      rcases DartLean.SemiArtinianCompletion.zmod2_cases β with h | h
      · exfalso; apply hx0; rw [h]; exact (e195_zero).symm
      · exact h
    subst hβ
    have : (LinearMap.range f107) ≤ N := by
      intro y hy
      obtain ⟨γ, rfl⟩ := (range_f107 y).mp hy
      rcases DartLean.SemiArtinianCompletion.zmod2_cases γ with h | h
      · rw [h]; rw [← e195_zero]; exact N.zero_mem
      · rw [h]; exact hxN
    exact absurd hN.not_ge (not_not.mpr this)

end R_195

/-- `RING_000195` is **not** left simple-injective (`PROP_000107`): `f(2a·E₁₁) = (a mod 2)·E₁₂` on
`R·2E₁₁` is left linear with simple image `𝔽₂E₁₂`, but `2E₁₁ · y` always has `(1,2)` entry
`2 y₁₂ = 0`, so `f` is not right multiplication by `f(2E₁₁)`. -/
@[dart_ring_property]
theorem not_P_107_left_R_195 : ¬ P_107.left R_195 := by
  intro h
  have hext : IdealHomExtension.Extends R_195.f107 := h R_195.T107 R_195.f107 R_195.isSimple_range_f107
  obtain ⟨G, hG⟩ := hext
  have h1 := hG R_195.g2 (Ideal.mem_span_singleton_self _)
  have h2 : G R_195.g2 = R_195.g2 * G 1 := by
    have : R_195.g2 = R_195.g2 • (1 : ↥S_195) := by rw [smul_eq_mul, mul_one]
    conv_lhs => rw [this, map_smul, smul_eq_mul]
  have h3 : R_195.f107 ⟨R_195.g2, Ideal.mem_span_singleton_self _⟩ = e195 0 1 0 0 0 0 0 0 := by
    change e195 0 (((πa R_195.g2) / 2 : ℤ) : ZMod 2) 0 0 0 0 0 0 = _
    rw [R_195.g2, πa_e195]; simp
  rw [h3, h2] at h1
  obtain ⟨a, b, c, d, u, v, w, z, hy⟩ := e195_surjective (G 1)
  rw [hy, R_195.g2, e195_mul, R_195.e195_inj_iff_basics] at h1
  have := h1.2.1
  have h22 : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [h22] at this
  simp at this

namespace R_195

open MulOpposite

/-- The right ideal `E₁₄ R` of `R_195`, as a left ideal of the opposite ring. -/
def T107r : Ideal (↥S_195)ᵐᵒᵖ := Ideal.span {op DartLean.R_195.u4R}

theorem E14r_mul (a : ℤ) (b : ZMod 2) (c : ℤ) (d u v : ZMod 2) (w : ℤ) (z : ZMod 2) :
    DartLean.R_195.u4R * e195 a b c d u v w z = e195 0 0 0 z 0 0 0 0 := by
  rw [DartLean.R_195.u4R, e195_mul, R_195.e195_inj_iff_basics]
  simp

theorem mem_T107r (x : (↥S_195)ᵐᵒᵖ) : x ∈ T107r ↔ ∃ δ : ZMod 2, x = op (e195 0 0 0 δ 0 0 0 0) := by
  rw [T107r, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨a, b, c, d, u, v, w, z, hr⟩ := e195_surjective r.unop
    refine ⟨z, ?_⟩
    rw [← op_unop r, hr, ← op_mul, E14r_mul]
  · rintro ⟨δ, rfl⟩
    refine ⟨op (e195 0 0 0 0 0 0 0 δ), ?_⟩
    rw [← op_mul, E14r_mul]

/-- The right-linear map `δ·E₁₄ ↦ δ·E₄₄`, as a left-linear map on `E₁₄ R` in `R_195ᵐᵒᵖ`. -/
def f107r : T107r →ₗ[(↥S_195)ᵐᵒᵖ] (↥S_195)ᵐᵒᵖ where
  toFun x := op (e195 0 0 0 0 0 0 0 (sd x.val.unop))
  map_add' x y := by
    obtain ⟨dx, hx⟩ := (mem_T107r _).mp x.property
    obtain ⟨dy, hy⟩ := (mem_T107r _).mp y.property
    rw [Submodule.coe_add, hx, hy, ← op_add, ← op_add, unop_op, unop_op, unop_op, e195_add,
      e195_add]
    simp
  map_smul' m x := by
    obtain ⟨dx, hx⟩ := (mem_T107r _).mp x.property
    obtain ⟨s, rfl⟩ := op_surjective m
    obtain ⟨a, b, c, d, u, v, w, z, hs⟩ := e195_surjective s
    rw [RingHom.id_apply, smul_eq_mul, Submodule.coe_smul, smul_eq_mul, hx, ← op_mul, ← op_mul,
      unop_op, unop_op, hs, e195_mul, e195_mul]
    simp

theorem range_f107r (y : (↥S_195)ᵐᵒᵖ) :
    y ∈ LinearMap.range f107r ↔ ∃ δ : ZMod 2, y = op (e195 0 0 0 0 0 0 0 δ) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨δ, rfl⟩
    refine ⟨⟨op (e195 0 0 0 δ 0 0 0 0), (mem_T107r _).mpr ⟨_, rfl⟩⟩, ?_⟩
    change op (e195 0 0 0 0 0 0 0 (sd (e195 0 0 0 δ 0 0 0 0))) = _
    rw [sd_e195]

theorem isSimple_range_f107r : IsSimpleModule (↥S_195)ᵐᵒᵖ (LinearMap.range f107r) := by
  rw [isSimpleModule_iff_isAtom]
  refine ⟨?_, fun N hN => ?_⟩
  · intro h
    have : op (e195 0 0 0 0 0 0 0 1) ∈ LinearMap.range f107r := (range_f107r _).mpr ⟨1, rfl⟩
    rw [h] at this
    have h0 : e195 0 0 0 0 0 0 0 1 = 0 := by
      have := congrArg MulOpposite.unop ((Submodule.mem_bot _).mp this)
      simpa using this
    have := (R_195.e195_inj_iff_basics.mp (h0.trans e195_zero)).2.2.2.2.2.2.2
    exact absurd this (by decide)
  · by_contra hne
    obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨δ, rfl⟩ := (range_f107r x).mp (hN.le hxN)
    have hδ : δ = 1 := by
      rcases DartLean.SemiArtinianCompletion.zmod2_cases δ with h | h
      · exfalso; apply hx0; rw [h, ← e195_zero, MulOpposite.op_zero]
      · exact h
    subst hδ
    have : (LinearMap.range f107r) ≤ N := by
      intro y hy
      obtain ⟨γ, rfl⟩ := (range_f107r y).mp hy
      rcases DartLean.SemiArtinianCompletion.zmod2_cases γ with h | h
      · rw [h, ← e195_zero, MulOpposite.op_zero]; exact N.zero_mem
      · rw [h]; exact hxN
    exact absurd hN.not_ge (not_not.mpr this)

end R_195

/-- `RING_000195` is **not** right simple-injective (`PROP_000107`): `f : E₁₄R → R`, `E₁₄ ↦ E₄₄`
is right linear (both sides act through the `(4,4)` entry) with simple image `𝔽₂E₄₄`, but
`y · E₁₄ = (y₁₁ mod 2) E₁₄` is never `E₄₄`. -/
@[dart_ring_property]
theorem not_P_107_right_R_195 : ¬ P_107.right R_195 := by
  intro h
  have hext : IdealHomExtension.Extends R_195.f107r :=
    h R_195.T107r R_195.f107r R_195.isSimple_range_f107r
  obtain ⟨G, hG⟩ := hext
  have hmem : MulOpposite.op DartLean.R_195.u4R ∈ R_195.T107r := Ideal.mem_span_singleton_self _
  have h1 := hG _ hmem
  have h2 : G (MulOpposite.op DartLean.R_195.u4R) = MulOpposite.op DartLean.R_195.u4R * G 1 := by
    have : MulOpposite.op DartLean.R_195.u4R = MulOpposite.op DartLean.R_195.u4R • (1 : (↥S_195)ᵐᵒᵖ) := by
      rw [smul_eq_mul, mul_one]
    conv_lhs => rw [this, map_smul, smul_eq_mul]
  have h3 : R_195.f107r ⟨MulOpposite.op DartLean.R_195.u4R, hmem⟩ =
      MulOpposite.op (e195 0 0 0 0 0 0 0 1) := by
    change MulOpposite.op (e195 0 0 0 0 0 0 0 (R_195.sd DartLean.R_195.u4R)) = _
    rw [DartLean.R_195.u4R, R_195.sd_e195]
  rw [h3, h2] at h1
  obtain ⟨a, b, c, d, u, v, w, z, hy⟩ := e195_surjective (G 1).unop
  rw [← MulOpposite.op_unop (G 1), hy, ← MulOpposite.op_mul, DartLean.R_195.u4R, e195_mul] at h1
  have h4 := MulOpposite.op_injective h1
  have := (R_195.e195_inj_iff_basics.mp h4).2.2.2.2.2.2.2
  simp at this

end DartLean
