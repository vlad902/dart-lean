module

public import DartLean.Slop.Rings.R_195.Properties
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Rings.R_195.TriangularForm
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_195.Uniform
public import Mathlib.RingTheory.KrullDimension.PID

@[expose] public section

namespace DartLean

/-- **`#R_195 = ℵ₀`** (DART `DIM_000003`): countable, and infinite since it surjects onto `ℤ`. -/
@[dart_ring_fact]
theorem R_195_card_eq : Cardinal.mk R_195 = Cardinal.aleph0 := by
  have : Countable R_195 := P_149_R_195
  have : Infinite R_195 := Infinite.of_surjective πa πa_surjective
  exact Cardinal.mk_eq_aleph0 R_195

/-- **DART's `DIM_000001` for `RING_000195`: `1`.**  The diagonal map
`R_195 ↠ ℤ × ℤ/2 × ℤ × ℤ/2` has as kernel the strictly upper triangular part, whose cube is `0`,
so the classical Krull dimension is that of the commutative ring `ℤ × ℤ/2 × ℤ × ℤ/2`, namely
`max 1 0 1 0 = 1`. -/
@[dart_ring_fact]
theorem R_195_krullDim_eq : ringClassicalKrullDim R_195 = 1 := by
  let f : R_195 →+* ℤ × (ZMod 2 × (ℤ × ZMod 2)) := πa.prod (πu.prod (πw.prod πz))
  have h1 : ∀ a b c d u v w t, f (e195 a b c d u v w t) = (a, u, w, t) := fun a b c d u v w t =>
    Prod.ext (πa_e195 ..) (Prod.ext (πu_e195 ..) (Prod.ext (πw_e195 ..) (πz_e195 ..)))
  have hf : Function.Surjective f := by
    rintro ⟨a, u, w, z⟩
    exact ⟨e195 a 0 0 0 u 0 w z, h1 ..⟩
  have hker : ∀ x y z : R_195, f x = 0 → f y = 0 → f z = 0 → x * y * z = 0 := by
    intro x y z hx hy hz
    obtain ⟨a, b, c, d, u, v, w, t, rfl⟩ := e195_surjective x
    obtain ⟨a', b', c', d', u', v', w', t', rfl⟩ := e195_surjective y
    obtain ⟨a'', b'', c'', d'', u'', v'', w'', t'', rfl⟩ := e195_surjective z
    rw [h1] at hx hy hz
    simp only [Prod.mk_eq_zero] at hx hy hz
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hy
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hz
    rw [e195_mul, e195_mul, e195_zero]
    simp
  rw [ringClassicalKrullDim_eq_of_surjective_of_ker_mul_mul f hf hker,
    ringClassicalKrullDim_eq_ringKrullDim, ringKrullDim_prod, ringKrullDim_prod, ringKrullDim_prod,
    IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField, ringKrullDim_eq_zero_of_field (ZMod 2)]
  simp

/-! ## `DIM_000004` / `DIM_000005` of `RING_000195`: `2`, `2`, `2`

`≤ 2` on the left: `R_195` is the iterated triangular ring `R_195.R'`
(`R_195.globalDimension_R'_le`).  `≥ 2`: the left ideal `R β₀`, `β₀ = E₀₁`, is `ℤ/2` with `R`
acting through `a`; it is not projective, since a splitting `s` of `r ↦ r β₀` would give
`y = s(β₀)` with `2 y = 0` (so `a(y) = 0`) and `y β₀ = β₀` (so `a(y) ≡ 1 mod 2`).  `R_195` is left
and right Noetherian, so the right and weak global dimensions agree with the left one
(Auslander). -/

namespace R_195

open R_195

/-- `R β₀`, `β₀ = E₀₁`, is not projective. -/
theorem not_projective_span : ¬ Module.Projective R_195
    (Ideal.span {e195 0 1 0 0 0 0 0 0} : Ideal R_195) := by
  intro hP
  set β₀ : R_195 := e195 0 1 0 0 0 0 0 0
  set I : Ideal R_195 := Ideal.span {β₀}
  have hβ : β₀ ∈ I := Ideal.subset_span rfl
  let f : R_195 →ₗ[R_195] I := LinearMap.toSpanSingleton R_195 I ⟨β₀, hβ⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨r, rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  have h1 : s ⟨β₀, hβ⟩ * β₀ = β₀ := congrArg Subtype.val (LinearMap.congr_fun hs ⟨β₀, hβ⟩)
  have h2 : β₀ + β₀ = 0 := by
    change e195 0 1 0 0 0 0 0 0 + e195 0 1 0 0 0 0 0 0 = 0
    rw [e195_add, e195_zero]
    congr 1
  have h3 : s ⟨β₀, hβ⟩ + s ⟨β₀, hβ⟩ = 0 := by
    rw [← map_add]
    have : (⟨β₀, hβ⟩ + ⟨β₀, hβ⟩ : I) = 0 := Subtype.ext h2
    rw [this, map_zero]
  obtain ⟨a, b, c, d, u, v, w, z, hy⟩ := e195_surjective (s ⟨β₀, hβ⟩)
  rw [hy] at h1 h3
  have ha : a = 0 := by
    have := congrArg πa h3
    rw [e195_add, πa_e195, map_zero] at this
    omega
  subst ha
  have := congrArg sb h1
  rw [e195_mul, sb_e195, sb_e195] at this
  simp at this

end R_195

/-- **DART's `DIM_000004` for `RING_000195`, left: `2`.** -/
@[dart_ring_fact]
theorem R_195_globalDimension_eq : globalDimension.{0} R_195 = 2 := by
  refine le_antisymm ?_ (two_le_globalDimension_of_not_projective_ideal _
    R_195.not_projective_span)
  rw [globalDimension_eq_of_ringEquiv R_195.equiv]
  exact R_195.globalDimension_R'_le

/-- **DART's `DIM_000004` for `RING_000195`, right: `2`** (two-sided Noetherian, Auslander). -/
@[dart_ring_fact]
theorem R_195_globalDimension_op_eq : globalDimension.{0} R_195ᵐᵒᵖ = 2 := by
  have : IsNoetherianRing R_195 := P_64_left_R_195
  have : IsNoetherianRing R_195ᵐᵒᵖ := P_64_right_R_195
  rw [← globalDimension_eq_globalDimension_op, R_195_globalDimension_eq]

/-- **DART's `DIM_000005` for `RING_000195`: `2`** (left Noetherian). -/
@[dart_ring_fact]
theorem R_195_weakGlobalDim_eq : weakGlobalDim R_195 = 2 := by
  have : IsNoetherianRing R_195 := P_64_left_R_195
  rw [← globalDimension_eq_weakGlobalDim, R_195_globalDimension_eq]

section
open R_195 in
/-- **DART's `DIM_000006` for `RING_000195`**, left: uniform dimension `4`. -/
@[dart_ring_fact]
theorem R_195_udim_eq : udim R_195 R_195 = 4 := by
  have h23 : Disjoint C2 C3 := by
    rw [Submodule.disjoint_def]
    rintro x ⟨ha, hb, hd, hu, hv, hz⟩ ⟨-, -, hc, -, hw⟩
    exact eq_zero_of_coords ha hb hc hd hu hv hw hz
  have h1 : Disjoint C1 (C2 ⊔ C3) := by
    have hle : C2 ⊔ C3 ≤ K1 := sup_le (fun x hx => ⟨hx.2.1, hx.2.2.2.1⟩)
      (fun x hx => ⟨hx.2.1, hx.2.2.2.1⟩)
    rw [Submodule.disjoint_def]
    rintro x ⟨ha, hc, hd, hv, hw, hz⟩ hx
    obtain ⟨hb, hu⟩ := hle hx
    exact eq_zero_of_coords ha hb hc hd hu hv hw hz
  have h0 : Disjoint C0 (C1 ⊔ (C2 ⊔ C3)) := by
    have hle : C1 ⊔ (C2 ⊔ C3) ≤ K0 :=
      sup_le (fun x hx => hx.1) (sup_le (fun x hx => hx.1) (fun x hx => hx.1))
    rw [Submodule.disjoint_def]
    rintro x ⟨hb, hc, hd, hu, hv, hw, hz⟩ hx
    exact eq_zero_of_coords (hle hx) hb hc hd hu hv hw hz
  refine udim_eq_of_isUniformSum ?_ isEssential_top
  rw [top_eq]
  exact ⟨_, _, isUniform_C0, UDC.isUniformSum_three isUniform_C1 isUniform_C2 isUniform_C3 h23 h1,
    h0, rfl⟩
end

section
open R_195 R_195 MulOpposite in
/-- **DART's `DIM_000006` for `RING_000195`**, right: uniform dimension `5`. -/
@[dart_ring_fact]
theorem R_195_udim_op_eq : udim R_195ᵐᵒᵖ R_195ᵐᵒᵖ = 5 := by
  have h23 : Disjoint R2 R3 := by
    rw [Submodule.disjoint_def]
    rintro x ⟨ha, hb, hc, hd, hu, hv, hz⟩ ⟨-, -, -, -, -, -, hw⟩
    exact unop_eq_zero (eq_zero_of_coords ha hb hc hd hu hv hw hz)
  have h1 : Disjoint R1 (R2 ⊔ R3) := by
    have hle : R2 ⊔ R3 ≤ K1' := sup_le (fun x hx => ⟨hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩)
      (fun x hx => ⟨hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩)
    rw [Submodule.disjoint_def]
    rintro x ⟨ha, hb, hc, hd, hw, hz⟩ hx
    obtain ⟨hu, hv⟩ := hle hx
    exact unop_eq_zero (eq_zero_of_coords ha hb hc hd hu hv hw hz)
  have hS : Disjoint RS (R1 ⊔ (R2 ⊔ R3)) := by
    have hle : R1 ⊔ (R2 ⊔ R3) ≤ KS :=
      sup_le (fun x hx => ⟨hx.1, hx.2.1, hx.2.2.2.1⟩) (sup_le
        (fun x hx => ⟨hx.1, hx.2.1, hx.2.2.2.1⟩) (fun x hx => ⟨hx.1, hx.2.1, hx.2.2.2.1⟩))
    rw [Submodule.disjoint_def]
    rintro x ⟨-, -, hc, hu, hv, hw, hz⟩ hx
    obtain ⟨ha, hb, hd⟩ := hle hx
    exact unop_eq_zero (eq_zero_of_coords ha hb hc hd hu hv hw hz)
  have hT : Disjoint RT (RS ⊔ (R1 ⊔ (R2 ⊔ R3))) := by
    have hle : RS ⊔ (R1 ⊔ (R2 ⊔ R3)) ≤ KT :=
      sup_le (fun x hx => ⟨hx.1, hx.2.2.1⟩) (sup_le (fun x hx => ⟨hx.1, hx.2.2.1⟩) (sup_le
        (fun x hx => ⟨hx.1, hx.2.2.1⟩) (fun x hx => ⟨hx.1, hx.2.2.1⟩)))
    rw [Submodule.disjoint_def]
    rintro x ⟨-, hb, hd, hu, hv, hw, hz⟩ hx
    obtain ⟨ha, hc⟩ := hle hx
    exact unop_eq_zero (eq_zero_of_coords ha hb hc hd hu hv hw hz)
  have hsum : IsUniformSum 5 (RT ⊔ (RS ⊔ (R1 ⊔ (R2 ⊔ R3)))) :=
    ⟨_, _, isUniform_RT, ⟨_, _, isUniform_RS,
      UDC.isUniformSum_three isUniform_R1 isUniform_R2 isUniform_R3 h23 h1, hS, rfl⟩, hT, rfl⟩
  refine udim_eq_of_isUniformSum hsum (DartLean.isEssential_of_forall_exists_smul fun w hw0 => ?_)
  set x := w.unop with hxdef
  by_cases ha : πa x = 0
  · by_cases hb : sb x = 0
    · refine ⟨1, by rwa [one_smul], ?_⟩
      rw [one_smul]
      have hdec : w = op (e195 0 0 (sc x) 0 0 0 0 0 : R_195) +
          (op (e195 0 0 0 (sd x) 0 0 0 0 : R_195) +
          (op (e195 0 0 0 0 (πu x) (sv x) 0 0 : R_195) + (op (e195 0 0 0 0 0 0 (πw x) 0 : R_195) +
            op (e195 0 0 0 0 0 0 0 (πz x) : R_195)))) := by
        apply unop_injective
        simp only [unop_add, unop_op]
        refine ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [← hxdef, ha, hb]
      rw [hdec]
      exact Submodule.add_mem_sup (by simp [RT, rowIdeal]) (Submodule.add_mem_sup
        (by simp [RS, rowIdeal]) (Submodule.add_mem_sup (by simp [R1, rowIdeal])
          (Submodule.add_mem_sup (by simp [R2, rowIdeal]) (by simp [R3, rowIdeal]))))
    · refine ⟨op (e195 0 0 0 0 0 1 0 0), ?_, ?_⟩
      · intro h; have := congrArg (fun w => sd w.unop) h
        exact hb (by simpa [smul_eq_mul, ← hxdef, ha] using this)
      · have hdec : (op (e195 0 0 0 0 0 1 0 0 : R_195) : R_195ᵐᵒᵖ) • w =
            op (e195 0 0 0 (sb x) 0 0 0 0 : R_195) + op (e195 0 0 0 0 0 (πu x) 0 0 : R_195) := by
          apply unop_injective
          simp only [unop_add, unop_op]
          refine ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [smul_eq_mul, ← hxdef, ha]
        rw [hdec]
        exact Submodule.mem_sup_right (Submodule.add_mem_sup (by simp [RS, rowIdeal])
          (Submodule.mem_sup_left (by simp [R1, rowIdeal])))
  · refine ⟨op (e195 0 0 1 0 0 0 0 0), ?_, Submodule.mem_sup_left ?_⟩
    · intro h; have := congrArg (fun w => sc w.unop) h
      exact ha (by simpa [smul_eq_mul, ← hxdef] using this)
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [smul_eq_mul, ← hxdef]
end

end DartLean
