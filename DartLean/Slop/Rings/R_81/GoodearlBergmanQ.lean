module

public import DartLean.Slop.Socle.GoodearlBergmanSocle
public import DartLean.Slop.Rings.R_81.GoodearlBergmanStar
public import DartLean.Slop.Matrix.Compressible
public import DartLean.Slop.RingProperties.P_45.Def
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section

namespace DartLean

universe u

/-! # Goodearl–Bergman's `Q = R + J` (DaRT's `RING_000081`): socle, primeness, involution,
compressibility, and a non-strongly-π-regular element

`Q` contains **every** rank-one map `w ⊗ φ : y ↦ φ(y) w` whose functional `φ` kills some `tⁿT`
(`IsRk1`; these lie in Goodearl's `J`).  Coefficient functionals separate `K = F((t))`, so:

* a nonzero such map generates a minimal left and a minimal right ideal of `Q`
  (`IsRk1.isAtom_left`, `IsRk1.isAtom_right`), and every element of `J` is a finite sum of them
  (`rk1_induction`), so `J = ker ψ` lies in both socles (`Q.mem_soc_of_psi_eq_zero`);
* `Q` is prime (`Q.prime`): for `a, b ≠ 0`, `a (u ⊗ χ) b ≠ 0` for suitable `u`, `χ`;
* `Q` is compressible (`Q.p144`, by the rank-one argument);
* the residue-pairing adjoint maps `J` into `J` (`adj_isJ`: its kernel contains the annihilator of
  the finite-dimensional range), hence `Q` into `Q` (`starRingQsub`);
* the shift `s = shiftUp` (multiplication by `t` on `T`) has `sⁿ(1) = tⁿ ∉ s^{n+1}(K)`, so `Q` is
  not strongly π-regular (`Q.not_p45`). -/

namespace GoodearlBergman

variable {F : Type u} [Field F]

/-- The `k`-th coefficient functional. -/
noncomputable def cf (k : ℤ) : Module.Dual F (K F) :=
  HahnSeries.coeff.linearMap (R := F) (V := F) (Γ := ℤ) k

theorem cf_apply (k : ℤ) (x : K F) : cf k x = x.coeff k := rfl

theorem cf_kill (k : ℤ) : ∀ y ∈ Tge F (k + 1), cf k y = 0 := fun y hy => hy k (by omega)

theorem exists_coeff_ne {w : K F} (hw : w ≠ 0) : ∃ k, w.coeff k ≠ 0 := by
  by_contra h
  push Not at h
  exact hw (HahnSeries.coeff_inj.mp (funext fun k => by rw [h k, HahnSeries.coeff_zero]))

/-- A rescaled coefficient functional sending a given nonzero `w` to `1`. -/
theorem exists_cf_eq_one {w : K F} (hw : w ≠ 0) :
    ∃ (χ : Module.Dual F (K F)) (n : ℤ), χ w = 1 ∧ ∀ y ∈ Tge F n, χ y = 0 := by
  obtain ⟨k, hk⟩ := exists_coeff_ne hw
  refine ⟨(w.coeff k)⁻¹ • cf k, k + 1, ?_, fun y hy => ?_⟩
  · rw [LinearMap.smul_apply, cf_apply, smul_eq_mul, inv_mul_cancel₀ hk]
  · rw [LinearMap.smul_apply, cf_kill k y hy, smul_zero]

/-- A rank-one map `w ⊗ φ` with `φ` killing some `tⁿT`. -/
def IsRk1 (r : E F) : Prop :=
  ∃ (w : K F) (φ : Module.Dual F (K F)) (n : ℤ),
    r = LinearMap.smulRight φ w ∧ ∀ y ∈ Tge F n, φ y = 0

theorem IsRk1.isJ {r : E F} (h : IsRk1 r) : IsJ r := by
  obtain ⟨w, φ, n, rfl, hφ⟩ := h
  refine ⟨?_, max n 1, by omega, fun y hy => ?_⟩
  · have hle : LinearMap.range (LinearMap.smulRight φ w) ≤ Submodule.span F {w} := by
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.smulRight_apply]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
    exact Submodule.finiteDimensional_of_le hle
  · rw [LinearMap.smulRight_apply, hφ y (Tge_antitone (le_max_left _ _) hy), zero_smul]

theorem IsRk1.mem_Qsub {r : E F} (h : IsRk1 r) : r ∈ Qsub F := mem_Qsub_of_isJ h.isJ

theorem isRk1_singleCoeff (c d : ℤ) : IsRk1 (singleCoeff F c d) :=
  ⟨HahnSeries.single c 1, cf d, d + 1, LinearMap.ext fun x => by
    rw [singleCoeff_apply, LinearMap.smulRight_apply, cf_apply, single_eq_coeff_smul_single_one],
    cf_kill d⟩

theorem singleCoeff_mem_Qsub (c d : ℤ) : singleCoeff F c d ∈ Qsub F :=
  (isRk1_singleCoeff c d).mem_Qsub

/-- **A nonzero rank-one map of `J` generates a minimal left ideal of `Q`.** -/
theorem IsRk1.isAtom_left {r : E F} (h : IsRk1 r) (h0 : r ≠ 0) :
    IsAtom (Ideal.span ({⟨r, h.mem_Qsub⟩} : Set (Qsub F))) := by
  refine isAtom_span_singleton (fun hc => h0 (congrArg Subtype.val hc)) fun y hy hy0 => ?_
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  obtain ⟨w, φ, n, hr, hφ⟩ := h
  have haw : (a : E F) w ≠ 0 := by
    intro hc
    refine hy0 (Subtype.ext (LinearMap.ext fun z => ?_))
    change (a : E F) (r z) = 0
    rw [hr, LinearMap.smulRight_apply, map_smul, hc, smul_zero]
  obtain ⟨χ, m, hχ, hχm⟩ := exists_cf_eq_one haw
  have hb : IsRk1 (LinearMap.smulRight χ w) := ⟨w, χ, m, rfl, hχm⟩
  rw [Ideal.mem_span_singleton']
  refine ⟨⟨_, hb.mem_Qsub⟩, Subtype.ext (LinearMap.ext fun z => ?_)⟩
  change LinearMap.smulRight χ w ((a : E F) (r z)) = r z
  rw [hr, LinearMap.smulRight_apply, LinearMap.smulRight_apply,
    map_smul, map_smul, hχ, smul_eq_mul, mul_one]

/-- **A nonzero rank-one map of `J` generates a minimal right ideal of `Q`.** -/
theorem IsRk1.isAtom_right {r : E F} (h : IsRk1 r) (h0 : r ≠ 0) :
    IsAtom (Ideal.span ({MulOpposite.op ⟨r, h.mem_Qsub⟩} : Set (Qsub F)ᵐᵒᵖ)) := by
  refine isAtom_span_singleton (fun hc => h0 (congrArg Subtype.val
    (MulOpposite.op_injective hc))) fun y hy hy0 => ?_
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  set a : Qsub F := c.unop
  obtain ⟨w, φ, n, hr, hφ⟩ := h
  obtain ⟨z, hz⟩ : ∃ z, φ ((a : E F) z) ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hy0 (MulOpposite.unop_injective (Subtype.ext (LinearMap.ext fun z => ?_)))
    change r ((a : E F) z) = 0
    rw [hr, LinearMap.smulRight_apply, hc z, zero_smul]
  set u : K F := (φ ((a : E F) z))⁻¹ • z
  have hu1 : φ ((a : E F) u) = 1 := by
    rw [map_smul, map_smul, smul_eq_mul, inv_mul_cancel₀ hz]
  have hb : IsRk1 (LinearMap.smulRight φ u) := ⟨u, φ, n, rfl, hφ⟩
  rw [Ideal.mem_span_singleton']
  refine ⟨MulOpposite.op ⟨_, hb.mem_Qsub⟩, MulOpposite.unop_injective
    (Subtype.ext (LinearMap.ext fun z' => ?_))⟩
  change r ((a : E F) (LinearMap.smulRight φ u z')) = r z'
  rw [hr, LinearMap.smulRight_apply, LinearMap.smulRight_apply, map_smul, map_smul, hu1,
    smul_eq_mul, mul_one]
  rfl

/-- **Every element of `J` (in `Q`) is a finite sum of rank-one maps of `J`.** -/
theorem rk1_induction (P : Qsub F → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hrk : ∀ (r : E F) (h : IsRk1 r), P ⟨r, h.mem_Qsub⟩) {x : E F} (hx : x ∈ Qsub F)
    (hJ : IsJ x) : P ⟨x, hx⟩ := by
  suffices key : ∀ d : ℕ, ∀ x : E F, ∀ hx : x ∈ Qsub F, IsJ x →
      Module.finrank F (LinearMap.range x) = d → P ⟨x, hx⟩ from key _ x hx hJ rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro x hx hJ hd
  by_cases hx0 : x = 0
  · subst hx0; exact h0
  obtain ⟨y₀, hy₀⟩ : ∃ y, x y ≠ 0 := by
    by_contra h; push Not at h; exact hx0 (LinearMap.ext h)
  obtain ⟨χ, m, hχ, hχm⟩ := exists_cf_eq_one hy₀
  set π := LinearMap.smulRight χ (x y₀) with hπ
  have hπQ : π ∈ Qsub F := (show IsRk1 π from ⟨_, χ, m, rfl, hχm⟩).mem_Qsub
  obtain ⟨n, -, hn⟩ := hJ.2
  have hπx : IsRk1 (π * x) := ⟨x y₀, χ ∘ₗ x, n, LinearMap.ext fun _ => rfl,
    fun y hy => by rw [LinearMap.comp_apply, hn y hy, map_zero]⟩
  have h1π : (1 - π) ∈ Qsub F := (Qsub F).sub_mem (Qsub F).one_mem hπQ
  have hx'Q : (1 - π) * x ∈ Qsub F := (Qsub F).mul_mem h1π hx
  have hx'J : IsJ ((1 - π) * x) := hJ.mul_left (Qsub_le_R2 h1π)
  have hdecomp : (⟨x, hx⟩ : Qsub F) = ⟨π * x, hπx.mem_Qsub⟩ + ⟨(1 - π) * x, hx'Q⟩ :=
    Subtype.ext (by simp [sub_mul])
  rw [hdecomp]
  refine hadd _ _ (hrk _ hπx) (ih _ ?_ _ hx'Q hx'J rfl)
  have : FiniteDimensional F (LinearMap.range x) := hJ.1
  rw [← hd, Module.End.mul_eq_comp, LinearMap.range_comp]
  refine finrank_map_lt (LinearMap.mem_range_self x y₀) hy₀ ?_
  change x y₀ - χ (x y₀) • x y₀ = 0
  rw [hχ, one_smul, sub_self]

namespace Q

/-- **`ker ψ` lies in the left socle of `Q`.** -/
theorem mem_soc_of_psi_eq_zero {x : Qsub F} (h : psi (x : E F) = 0) :
    x ∈ SocleDiv.soc (Qsub F) := by
  have := rk1_induction (F := F) (· ∈ SocleDiv.soc (Qsub F)) (Submodule.zero_mem _)
    (fun _ _ => Submodule.add_mem _) (fun r hr => by
      by_cases h0 : r = 0
      · subst h0; exact Submodule.zero_mem _
      · exact SocleDiv.le_soc (hr.isAtom_left h0) (Ideal.mem_span_singleton_self _))
    x.property (isJ_of_mem_Qsub_of_psi_eq_zero x.property h)
  exact this

/-- **`ker ψ` lies in the right socle of `Q`.** -/
theorem op_mem_soc_of_psi_eq_zero {x : Qsub F} (h : psi (x : E F) = 0) :
    MulOpposite.op x ∈ SocleDiv.soc (Qsub F)ᵐᵒᵖ := by
  have := rk1_induction (F := F) (fun y => MulOpposite.op y ∈ SocleDiv.soc (Qsub F)ᵐᵒᵖ)
    (by rw [MulOpposite.op_zero]; exact Submodule.zero_mem _)
    (fun _ _ ha hb => by rw [MulOpposite.op_add]; exact Submodule.add_mem _ ha hb)
    (fun r hr => by
      by_cases h0 : r = 0
      · subst h0; exact Submodule.zero_mem _
      · exact SocleDiv.le_soc (hr.isAtom_right h0) (Ideal.mem_span_singleton_self _))
    x.property (isJ_of_mem_Qsub_of_psi_eq_zero x.property h)
  exact this

/-- Elements outside `ker ψ` are invertible modulo `ker ψ`, on either side. -/
theorem exists_mul_psi_eq_one {x : Qsub F} (h : psi (x : E F) ≠ 0) :
    ∃ y : Qsub F, psi ((y * x : Qsub F) : E F) = 1 ∧ psi ((x * y : Qsub F) : E F) = 1 := by
  refine ⟨⟨mulSplit F (psi (x : E F))⁻¹, Rsub_le_Qsub (mulSplit_mem_Rsub _)⟩, ?_, ?_⟩
  · rw [← psiQ_apply, map_mul, psiQ_apply, psiQ_apply, psi_mulSplit, inv_mul_cancel₀ h]
  · rw [← psiQ_apply, map_mul, psiQ_apply, psiQ_apply, psi_mulSplit, mul_inv_cancel₀ h]

theorem psi_sub_one {x y : Qsub F} (h : psi ((x * y : Qsub F) : E F) = 1) :
    psi ((x * y - 1 : Qsub F) : E F) = 0 := by
  rw [← psiQ_apply, map_sub, map_one, psiQ_apply, h, sub_self]

theorem hinv (x : Qsub F) (hx : ¬ psi (x : E F) = 0) :
    ∃ y : Qsub F, psi ((y * x - 1 : Qsub F) : E F) = 0 := by
  obtain ⟨y, hy, -⟩ := exists_mul_psi_eq_one hx
  exact ⟨y, psi_sub_one hy⟩

theorem hinvR (x : Qsub F) (hx : ¬ psi (x : E F) = 0) :
    ∃ y : Qsub F, psi ((x * y - 1 : Qsub F) : E F) = 0 := by
  obtain ⟨y, -, hy⟩ := exists_mul_psi_eq_one hx
  exact ⟨y, psi_sub_one hy⟩

theorem hinv_op (x : (Qsub F)ᵐᵒᵖ) (hx : ¬ psi (x.unop : E F) = 0) :
    ∃ y : (Qsub F)ᵐᵒᵖ, psi (((y * x - 1).unop : Qsub F) : E F) = 0 := by
  obtain ⟨y, -, hy⟩ := exists_mul_psi_eq_one hx
  exact ⟨MulOpposite.op y, psi_sub_one hy⟩

theorem hmulL (a x : Qsub F) (hx : psi (x : E F) = 0) : psi ((a * x : Qsub F) : E F) = 0 := by
  rw [← psiQ_apply, map_mul, psiQ_apply x, hx, mul_zero]

theorem hmulR (x a : Qsub F) (hx : psi (x : E F) = 0) : psi ((x * a : Qsub F) : E F) = 0 := by
  rw [← psiQ_apply, map_mul, psiQ_apply x, hx, zero_mul]

theorem hadd (x y : Qsub F) (hx : psi (x : E F) = 0) (hy : psi (y : E F) = 0) :
    psi ((x + y : Qsub F) : E F) = 0 := by
  rw [← psiQ_apply, map_add, psiQ_apply, psiQ_apply, hx, hy, add_zero]

theorem psi_one_ne : ¬ psi ((1 : Qsub F) : E F) = 0 := by
  rw [← psiQ_apply, map_one]; exact one_ne_zero

theorem hsoc_op (x : (Qsub F)ᵐᵒᵖ) (hx : psi (x.unop : E F) = 0) :
    x ∈ SocleDiv.soc (Qsub F)ᵐᵒᵖ :=
  op_mem_soc_of_psi_eq_zero hx

theorem hmulL_op (a x : (Qsub F)ᵐᵒᵖ) (hx : psi (x.unop : E F) = 0) :
    psi (((a * x).unop : Qsub F) : E F) = 0 :=
  hmulR x.unop a.unop hx

theorem hmulR_op (x a : (Qsub F)ᵐᵒᵖ) (hx : psi (x.unop : E F) = 0) :
    psi (((x * a).unop : Qsub F) : E F) = 0 :=
  hmulL a.unop x.unop hx

/-- **`Q` is a prime ring.** -/
theorem prime (a b : Qsub F) (h : ∀ r : Qsub F, a * r * b = 0) : a = 0 ∨ b = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨ha, hb⟩ := hc
  obtain ⟨u, hu⟩ : ∃ u, (a : E F) u ≠ 0 := by
    by_contra h'; push Not at h'; exact ha (Subtype.ext (LinearMap.ext h'))
  obtain ⟨f, hf⟩ : ∃ f, (b : E F) f ≠ 0 := by
    by_contra h'; push Not at h'; exact hb (Subtype.ext (LinearMap.ext h'))
  obtain ⟨χ, m, hχ, hχm⟩ := exists_cf_eq_one hf
  have hr : IsRk1 (LinearMap.smulRight χ u) := ⟨u, χ, m, rfl, hχm⟩
  have := congrArg (fun z : Qsub F => (z : E F) f) (h ⟨_, hr.mem_Qsub⟩)
  change (a : E F) (LinearMap.smulRight χ u ((b : E F) f)) = 0 at this
  rw [LinearMap.smulRight_apply, hχ, one_smul] at this
  exact hu this

/-! ### Compressibility (RO) -/

theorem smul_one_mem (c : F) : c • (1 : E F) ∈ Qsub F := by
  have hc : ∀ y : K F, (c • (1 : E F)) y = c • y := fun _ => rfl
  refine Rsub_le_Qsub ⟨⟨fun y hy => ?_, fun y hy => ?_⟩, HahnSeries.single 0 c, 1,
    ⟨one_pos, fun y _ => ?_, fun y => ?_⟩⟩
  · rw [hc]; exact Submodule.smul_mem _ c hy
  · rw [hc]; exact Submodule.smul_mem _ c hy
  · rw [hc, HahnSeries.single_zero_mul_eq_smul]
  · rw [hc, HahnSeries.single_zero_mul_eq_smul, sub_self]; exact Submodule.zero_mem _

/-- **RO**: `Q` is compressible. -/
theorem p144 : P_144 (Qsub F) := by
  intro e he
  refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter he)
  rintro _ ⟨⟨r, rfl⟩, hc⟩
  set E' : E F := (e : E F) with hE'
  set C : E F := ((e * r * e : Qsub F) : E F) with hC
  have hEE : ∀ v, E' (E' v) = E' v := fun v =>
    congrArg (fun z : Qsub F => (z : E F) v) he.eq
  have hCE : ∀ v, C (E' v) = C v := fun v =>
    congrArg (fun z : Qsub F => (z : E F) v) (show e * r * e * e = e * r * e by
      rw [mul_assoc, he.eq])
  have hEC : ∀ v, E' (C v) = C v := fun v =>
    congrArg (fun z : Qsub F => (z : E F) v) (show e * (e * r * e) = e * r * e by
      rw [← mul_assoc, ← mul_assoc, he.eq])
  have key : ∀ x₀ x : K F, E' x₀ = x₀ → E' x = x → ∀ k,
      x.coeff k • C x₀ = (C x).coeff k • x₀ := by
    intro x₀ x hx₀ hx k
    have ha : IsRk1 (LinearMap.smulRight (cf k) x₀) := ⟨x₀, cf k, k + 1, rfl, cf_kill k⟩
    have h1 := congrArg (fun z : Qsub F => (z : E F) x)
      (hc _ ⟨(⟨_, ha.mem_Qsub⟩ : Qsub F), rfl⟩)
    change C (E' (LinearMap.smulRight (cf k) x₀ (E' x))) =
      E' (LinearMap.smulRight (cf k) x₀ (E' (C x))) at h1
    simpa only [hx, hEC, LinearMap.smulRight_apply, map_smul, hx₀, cf_apply] using h1
  by_cases hE0 : E' = 0
  · have he0 : e = 0 := Subtype.ext hE0
    refine ⟨0, Set.zero_mem_center, ?_⟩
    simp [he0]
  obtain ⟨v, hv⟩ : ∃ v, E' v ≠ 0 := by
    by_contra h
    push Not at h
    exact hE0 (LinearMap.ext h)
  set x₀ := E' v
  have hx₀ : E' x₀ = x₀ := hEE v
  obtain ⟨k₀, hk₀⟩ := exists_coeff_ne hv
  set c : F := (x₀.coeff k₀)⁻¹ * (C x₀).coeff k₀ with hcdef
  have hCx₀ : C x₀ = c • x₀ := by
    have := key x₀ x₀ hx₀ hx₀ k₀
    rw [hcdef, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hk₀, one_smul]
  have hCx : ∀ x, E' x = x → C x = c • x := by
    intro x hx
    refine HahnSeries.coeff_inj.mp (funext fun k => ?_)
    have h1 := key x₀ x hx₀ hx k
    rw [hCx₀, smul_smul] at h1
    have h2 : (x.coeff k * c - (C x).coeff k) • x₀ = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · rw [HahnSeries.coeff_smul, smul_eq_mul]
      linear_combination -h3
    · exact absurd h3 hv
  have hcen : (⟨c • 1, smul_one_mem c⟩ : Qsub F) ∈ Set.center (Qsub F) := by
    rw [Semigroup.mem_center_iff]
    intro g
    refine Subtype.ext (LinearMap.ext fun y => ?_)
    change (g : E F) (c • y) = c • (g : E F) y
    rw [map_smul]
  refine ⟨_, hcen, Subtype.ext (LinearMap.ext fun w => ?_)⟩
  change E' (c • E' w) = C w
  rw [map_smul, hEE, ← hCx _ (hEE w), hCE]

/-! ### Not strongly π-regular -/

theorem coeff_shiftUp_pow (k : ℕ) (x : K F) (i : ℤ) (hi0 : 0 ≤ i) (hik : i < k) :
    (((shiftUp F) ^ k) x).coeff i = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    by_cases h : i = 0
    · subst h; exact coeff_shiftUp_zero _
    · rw [coeff_shiftUp_of_ne _ h]; exact ih (i - 1) (by omega) (by omega)

theorem shiftUp_pow_one (k : ℕ) :
    ((shiftUp F) ^ k) 1 = HahnSeries.single (k : ℤ) (1 : F) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih,
      shiftUp_apply_of_mem_T (Tge_antitone (by omega) (single_mem_Tge (k : ℤ))), t,
      HahnSeries.single_mul_single, one_mul]
    push_cast
    rw [add_comm]

/-- **`Q` is not strongly π-regular**: `s = shiftUp` has `sⁿ ∉ s^{n+1} Q`. -/
theorem not_p45 : ¬ P_45 (Qsub F) := by
  intro h
  obtain ⟨n, y, -, hy⟩ := h ⟨shiftUp F, shiftUp_mem_Qsub⟩
  have h1 := congrArg (fun z : Qsub F => ((z : E F) 1).coeff (n : ℤ)) hy
  simp only [Subring.coe_mul, SubmonoidClass.coe_pow, mul_apply_eq_comp] at h1
  rw [shiftUp_pow_one, HahnSeries.coeff_single_same,
    coeff_shiftUp_pow (n + 1) _ _ (by omega) (by omega)] at h1
  exact one_ne_zero h1

end Q

/-! ### The residue-adjoint involution on `Q` -/

/-- `g ↦ ⟨·, g⟩` restricted to a subspace `U`. -/
noncomputable def pairDual (U : Submodule F (K F)) : K F →ₗ[F] Module.Dual F U where
  toFun g :=
    { toFun := fun u => pair (u : K F) g
      map_add' := fun _ _ => pair_add_left _ _ _
      map_smul' := fun c _ => pair_smul_left c _ _ }
  map_add' _ _ := LinearMap.ext fun _ => pair_add_right _ _ _
  map_smul' c _ := LinearMap.ext fun _ => pair_smul_right c _ _

/-- **The adjoint of an element of `J` lies in `J`.** -/
theorem adj_isJ {x : E F} (hJ : IsJ x) : IsJ (adj x hJ.isR2) := by
  rw [isJ_iff]
  refine ⟨adj_isR2 _, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hJ.isR2At
    exact psi_eq (adj_isR2At hJ.isR2 hN)
  · have : FiniteDimensional F (LinearMap.range x) := hJ.1
    set P := pairDual (LinearMap.range x)
    have hle : LinearMap.ker P ≤ LinearMap.ker (adj x hJ.isR2) := by
      intro g hg
      rw [LinearMap.mem_ker] at hg ⊢
      refine HahnSeries.coeff_inj.mp (funext fun k => ?_)
      rw [adj_coeff, HahnSeries.coeff_zero]
      exact LinearMap.congr_fun hg ⟨_, LinearMap.mem_range_self x _⟩
    have : FiniteDimensional F (K F ⧸ LinearMap.ker P) :=
      Module.Finite.equiv (LinearMap.quotKerEquivRange P).symm
    rw [← Submodule.range_liftQ (LinearMap.ker P) (adj x hJ.isR2) hle]
    infer_instance

theorem adj_mem_Qsub {x : E F} (hx : x ∈ Qsub F) : adj x (Qsub_le_R2 hx) ∈ Qsub F := by
  obtain ⟨r, hr, j, hj, hxe⟩ := hx
  have key : adj x (Qsub_le_R2 ⟨r, hr, j, hj, hxe⟩) = adj r hr.2 + adj j hj.isR2 := by
    subst hxe; exact adj_add hr.2 hj.isR2 _
  rw [key]
  exact (Qsub F).add_mem (Rsub_le_Qsub ⟨adj_mem_R1 hr.1 hr.2, adj_isR2 hr.2⟩)
    (mem_Qsub_of_isJ (adj_isJ hj))

/-- **The residue-adjoint involution on `Q = R + J`.** -/
@[instance_reducible]
noncomputable def starRingQsub : StarRing (Qsub F) where
  star x := ⟨adj x.val (Qsub_le_R2 x.property), adj_mem_Qsub x.property⟩
  star_involutive x := Subtype.ext (adj_adj (Qsub_le_R2 x.property))
  star_mul x y := Subtype.ext (adj_mul (Qsub_le_R2 x.property) (Qsub_le_R2 y.property) (Qsub_le_R2 (x * y).property))
  star_add x y := Subtype.ext (adj_add (Qsub_le_R2 x.property) (Qsub_le_R2 y.property) (Qsub_le_R2 (x + y).property))

end GoodearlBergman

end DartLean
