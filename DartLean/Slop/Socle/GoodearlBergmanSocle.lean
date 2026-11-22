module

public import DartLean.Slop.Regular.GoodearlBergmanRegular
public import DartLean.Slop.Socle.SocleDivisionQuotient
public import DartLean.Slop.Triangular.TriangularSocle
public import DartLean.Slop.Socle.SemiArtinianStep
public import DartLean.Slop.RingProperties.P_177.Def
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace DartLean

universe u

/-! # The socle of Goodearl–Bergman's `R = R₁ ∩ R₂` (DaRT's `RING_000082`)

`ker ψ` (the finite-rank elements of `R`) lies in the left and in the right socle of `R`, and
`R / ker ψ = F((t))` is a field.  This gives (via `SocleDiv`) left max ring, left hereditary, and
(via `p177_left_of_soc`) semi-Artinian on both sides.

* A **good** rank-one map is `w ⊗ φ : y ↦ φ(y) w` with either `w ∈ V` and `φ(T) = 0`, or `w ∈ T`,
  `φ(V) = 0` and `φ(tⁿT) = 0` for some `n`.  Good maps lie in `R` (`Good.mem_Rsub`).
* A nonzero good map generates a minimal left ideal (`Good.isAtom_left`: for `a (w ⊗ φ) ≠ 0`,
  `a w ≠ 0` lies in `V` resp. `T`, and `b = w ⊗ χ` with `χ` a rescaled coefficient functional
  brings `a w` back to `w`) and a minimal right ideal (`Good.isAtom_right`: for `(w ⊗ φ) a ≠ 0`,
  pick `u ∈ V` resp. `T` with `φ(a u) = 1` and `b = u ⊗ φ`).
* Every finite-rank element of `R` is a finite sum of good maps (`good_induction`): split off
  `π x` with `π = w ⊗ χ` a good idempotent fixing a nonzero `w ∈ x(K) ∩ (V ∪ T)`, which lowers the
  rank. -/

namespace GoodearlBergman

variable {F : Type u} [Field F]

/-- `φ` kills `T`. -/
def IsVfun (φ : Module.Dual F (K F)) : Prop := ∀ y ∈ Tge F 0, φ y = 0

/-- `φ` kills `V` and some `tⁿT`. -/
def IsTfun (φ : Module.Dual F (K F)) : Prop :=
  (∀ y ∈ V F, φ y = 0) ∧ ∃ n : ℤ, ∀ y ∈ Tge F n, φ y = 0

/-- A good rank-one map `w ⊗ φ`. -/
def Good (r : E F) : Prop :=
  ∃ (w : K F) (φ : Module.Dual F (K F)), r = LinearMap.smulRight φ w ∧
    ((w ∈ V F ∧ IsVfun φ) ∨ (w ∈ Tge F 0 ∧ IsTfun φ))

theorem Good.mem_Rsub {r : E F} (h : Good r) : r ∈ Rsub F := by
  obtain ⟨w, φ, rfl, hw⟩ := h
  obtain ⟨d, hd⟩ := exists_mem_Tge w
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℤ, ∀ y ∈ Tge F n₀, φ y = 0 := by
    rcases hw with ⟨-, hφ⟩ | ⟨-, -, hφ⟩
    · exact ⟨0, hφ⟩
    · exact hφ
  refine ⟨⟨fun y hy => ?_, fun y hy => ?_⟩, 0, max 1 (max n₀ (-d)), by omega, fun y hy => ?_,
    fun y => ?_⟩
  · rw [LinearMap.smulRight_apply]
    rcases hw with ⟨hwV, -⟩ | ⟨-, hφV, -⟩
    · exact Submodule.smul_mem _ _ hwV
    · rw [hφV y hy, zero_smul]; exact Submodule.zero_mem _
  · rw [LinearMap.smulRight_apply]
    rcases hw with ⟨-, hφT⟩ | ⟨hwT, -⟩
    · rw [hφT y hy, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ hwT
  · rw [LinearMap.smulRight_apply, hn₀ y (Tge_antitone (by omega) hy), zero_smul, zero_mul]
  · rw [LinearMap.smulRight_apply, zero_mul, sub_zero]
    exact Submodule.smul_mem _ _ (Tge_antitone (by omega) hd)

theorem isVfun_coeff {k : ℤ} (hk : k < 0) (c : F) :
    IsVfun (c • HahnSeries.coeff.linearMap (R := F) (V := F) (Γ := ℤ) k) := by
  intro y hy
  simp [hy k hk]

theorem isTfun_coeff {k : ℤ} (hk : 0 ≤ k) (c : F) :
    IsTfun (c • HahnSeries.coeff.linearMap (R := F) (V := F) (Γ := ℤ) k) :=
  ⟨fun y hy => by simp [(mem_V_iff.mp hy) k hk], k + 1, fun y hy => by simp [hy k (by omega)]⟩

theorem exists_coeff_ne_V {w : K F} (hw : w ∈ V F) (h0 : w ≠ 0) : ∃ k < 0, w.coeff k ≠ 0 := by
  by_contra h
  push Not at h
  refine h0 (HahnSeries.coeff_inj.mp (funext fun k => ?_))
  by_cases hk : k < 0
  · exact h k hk
  · exact (mem_V_iff.mp hw) k (by omega)

theorem exists_coeff_ne_T {w : K F} (hw : w ∈ Tge F 0) (h0 : w ≠ 0) :
    ∃ k, 0 ≤ k ∧ w.coeff k ≠ 0 := by
  by_contra h
  push Not at h
  refine h0 (HahnSeries.coeff_inj.mp (funext fun k => ?_))
  by_cases hk : 0 ≤ k
  · exact h k hk
  · exact hw k (by omega)

/-- For `0 ≠ v ∈ V` (resp. `T`), a good map `w ⊗ χ` (same type as `w`) with `χ v = 1`. -/
theorem exists_good_send {v w : K F} (hv0 : v ≠ 0)
    (h : (v ∈ V F ∧ w ∈ V F) ∨ (v ∈ Tge F 0 ∧ w ∈ Tge F 0)) :
    ∃ χ : Module.Dual F (K F), χ v = 1 ∧ Good (LinearMap.smulRight χ w) ∧
      ((IsVfun χ ∧ w ∈ V F) ∨ (IsTfun χ ∧ w ∈ Tge F 0)) := by
  rcases h with ⟨hv, hw⟩ | ⟨hv, hw⟩
  · obtain ⟨k, hk, hvk⟩ := exists_coeff_ne_V hv hv0
    refine ⟨(v.coeff k)⁻¹ • HahnSeries.coeff.linearMap k, ?_, ⟨w, _, rfl, Or.inl ⟨hw,
      isVfun_coeff hk _⟩⟩, Or.inl ⟨isVfun_coeff hk _, hw⟩⟩
    simp [hvk]
  · obtain ⟨k, hk, hvk⟩ := exists_coeff_ne_T hv hv0
    refine ⟨(v.coeff k)⁻¹ • HahnSeries.coeff.linearMap k, ?_, ⟨w, _, rfl, Or.inr ⟨hw,
      isTfun_coeff hk _⟩⟩, Or.inr ⟨isTfun_coeff hk _, hw⟩⟩
    simp [hvk]

/-- **A nonzero good map generates a minimal left ideal of `R`.** -/
theorem Good.isAtom_left {r : E F} (h : Good r) (h0 : r ≠ 0) :
    IsAtom (Ideal.span ({⟨r, h.mem_Rsub⟩} : Set (Rsub F))) := by
  refine isAtom_span_singleton (fun hc => h0 (congrArg Subtype.val hc)) fun y hy hy0 => ?_
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  obtain ⟨w, φ, hr, hw⟩ := h
  have haw : (a : E F) w ≠ 0 := by
    intro hc
    refine hy0 (Subtype.ext (LinearMap.ext fun z => ?_))
    change (a : E F) (r z) = 0
    rw [hr, LinearMap.smulRight_apply, map_smul, hc, smul_zero]
  have hcase : ((a : E F) w ∈ V F ∧ w ∈ V F) ∨ ((a : E F) w ∈ Tge F 0 ∧ w ∈ Tge F 0) := by
    rcases hw with ⟨hwV, -⟩ | ⟨hwT, -⟩
    · exact Or.inl ⟨a.property.1.1 _ hwV, hwV⟩
    · exact Or.inr ⟨a.property.1.2 _ hwT, hwT⟩
  obtain ⟨χ, hχ, hgood, -⟩ := exists_good_send haw hcase
  rw [Ideal.mem_span_singleton']
  refine ⟨⟨_, hgood.mem_Rsub⟩, Subtype.ext (LinearMap.ext fun z => ?_)⟩
  change LinearMap.smulRight χ w ((a : E F) (r z)) = r z
  rw [hr, LinearMap.smulRight_apply, LinearMap.smulRight_apply,
    map_smul, map_smul, hχ, smul_eq_mul, mul_one]

/-- **A nonzero good map generates a minimal right ideal of `R`.** -/
theorem Good.isAtom_right {r : E F} (h : Good r) (h0 : r ≠ 0) :
    IsAtom (Ideal.span ({MulOpposite.op ⟨r, h.mem_Rsub⟩} : Set (Rsub F)ᵐᵒᵖ)) := by
  refine isAtom_span_singleton (fun hc => h0 (congrArg Subtype.val
    (MulOpposite.op_injective hc))) fun y hy hy0 => ?_
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  set a : Rsub F := c.unop
  obtain ⟨w, φ, hr, hw⟩ := h
  -- some `z` with `φ (a z) ≠ 0`
  obtain ⟨z, hz⟩ : ∃ z, φ ((a : E F) z) ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hy0 (MulOpposite.unop_injective (Subtype.ext (LinearMap.ext fun z => ?_)))
    change r ((a : E F) z) = 0
    rw [hr, LinearMap.smulRight_apply, hc z, zero_smul]
  -- `u` with `φ (a u) = 1`, of the type of `φ`
  obtain ⟨u, hu1, hgood⟩ : ∃ u : K F, φ ((a : E F) u) = 1 ∧ Good (LinearMap.smulRight φ u) := by
    rcases hw with ⟨-, hφ⟩ | ⟨-, hφV, hφn⟩
    · refine ⟨(φ ((a : E F) z))⁻¹ • projV F z, ?_, ⟨_, φ, rfl, Or.inl
        ⟨Submodule.smul_mem _ _ (projV_mem_V z), hφ⟩⟩⟩
      have h1 : φ ((a : E F) (z - projV F z)) = 0 := hφ _ (a.property.1.2 _ (sub_projV_mem_T z))
      rw [map_sub, map_sub, sub_eq_zero] at h1
      rw [map_smul, map_smul, ← h1, smul_eq_mul, inv_mul_cancel₀ hz]
    · refine ⟨(φ ((a : E F) z))⁻¹ • (z - projV F z), ?_, ⟨_, φ, rfl, Or.inr
        ⟨Submodule.smul_mem _ _ (sub_projV_mem_T z), hφV, hφn⟩⟩⟩
      have h1 : φ ((a : E F) (projV F z)) = 0 := hφV _ (a.property.1.1 _ (projV_mem_V z))
      rw [map_smul, map_smul, map_sub, map_sub, h1, sub_zero, smul_eq_mul, inv_mul_cancel₀ hz]
  rw [Ideal.mem_span_singleton']
  refine ⟨MulOpposite.op ⟨_, hgood.mem_Rsub⟩, MulOpposite.unop_injective
    (Subtype.ext (LinearMap.ext fun z' => ?_))⟩
  change r ((a : E F) (LinearMap.smulRight φ u z')) = r z'
  rw [hr, LinearMap.smulRight_apply, LinearMap.smulRight_apply, map_smul, map_smul, hu1,
    smul_eq_mul, mul_one]
  rfl

/-- Composing on the right keeps the functional good (for `x ∈ R` killing some `tⁿT`). -/
theorem good_comp {w : K F} {χ : Module.Dual F (K F)} {x : E F} (hx : x ∈ R1 F)
    (hxn : ∃ n : ℤ, ∀ y ∈ Tge F n, x y = 0)
    (h : (IsVfun χ ∧ w ∈ V F) ∨ (IsTfun χ ∧ w ∈ Tge F 0)) :
    Good (LinearMap.smulRight (χ ∘ₗ x) w) := by
  refine ⟨w, χ ∘ₗ x, rfl, ?_⟩
  rcases h with ⟨hχ, hw⟩ | ⟨⟨hχV, -⟩, hw⟩
  · exact Or.inl ⟨hw, fun y hy => hχ _ (hx.2 _ hy)⟩
  · obtain ⟨n, hn⟩ := hxn
    refine Or.inr ⟨hw, fun y hy => hχV _ (hx.1 _ hy), n, fun y hy => ?_⟩
    rw [LinearMap.comp_apply, hn y hy, map_zero]

theorem finrank_map_lt {f : E F} {U : Submodule F (K F)} [FiniteDimensional F U] {w : K F}
    (hwU : w ∈ U) (hw0 : w ≠ 0) (hfw : f w = 0) :
    Module.finrank F (U.map f) < Module.finrank F U := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict U)
  rw [LinearMap.range_domRestrict] at h
  have hker : LinearMap.ker (f.domRestrict U) ≠ ⊥ := by
    intro hc
    have : (⟨w, hwU⟩ : U) ∈ LinearMap.ker (f.domRestrict U) := by
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]; exact hfw
    rw [hc, Submodule.mem_bot] at this
    exact hw0 (congrArg Subtype.val this)
  have : 0 < Module.finrank F (LinearMap.ker (f.domRestrict U)) := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    exact hker
  omega

/-- **Every finite-rank element of `R` is a finite sum of good maps.** -/
theorem good_induction (Q : Rsub F → Prop) (h0 : Q 0) (hadd : ∀ a b, Q a → Q b → Q (a + b))
    (hgood : ∀ (r : E F) (h : Good r), Q ⟨r, h.mem_Rsub⟩) {x : E F} (hx : x ∈ Rsub F)
    (hJ : IsJ x) : Q ⟨x, hx⟩ := by
  suffices key : ∀ d : ℕ, ∀ x : E F, ∀ hx : x ∈ Rsub F, IsJ x →
      Module.finrank F (LinearMap.range x) = d → Q ⟨x, hx⟩ from key _ x hx hJ rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro x hx hJ hd
  by_cases hx0 : x = 0
  · subst hx0; exact h0
  obtain ⟨y₀, hy₀⟩ : ∃ y, x y ≠ 0 := by
    by_contra h; push Not at h; exact hx0 (LinearMap.ext h)
  -- a nonzero `w ∈ x(K)` lying in `V` or in `T`
  obtain ⟨w, hwr, hw0, hwVT⟩ : ∃ w ∈ LinearMap.range x, w ≠ 0 ∧ (w ∈ V F ∨ w ∈ Tge F 0) := by
    have hsplit : x y₀ = x (projV F y₀) + x (y₀ - projV F y₀) := by
      rw [← map_add, add_sub_cancel]
    by_cases h1 : x (projV F y₀) = 0
    · refine ⟨x (y₀ - projV F y₀), ⟨_, rfl⟩, ?_, Or.inr (hx.1.2 _ (sub_projV_mem_T y₀))⟩
      rwa [hsplit, h1, zero_add] at hy₀
    · exact ⟨_, ⟨_, rfl⟩, h1, Or.inl (hx.1.1 _ (projV_mem_V y₀))⟩
  obtain ⟨χ, hχ, hπgood, hχtype⟩ := exists_good_send hw0
    (hwVT.elim (fun h => Or.inl ⟨h, h⟩) fun h => Or.inr ⟨h, h⟩)
  set π := LinearMap.smulRight χ w with hπ
  have hπR : π ∈ Rsub F := hπgood.mem_Rsub
  have hπx : Good (π * x) := by
    have := good_comp hx.1 (hJ.2.elim fun n hn => ⟨n, hn.2⟩) hχtype
    have heq : π * x = LinearMap.smulRight (χ ∘ₗ x) w := LinearMap.ext fun _ => rfl
    rwa [heq]
  have hx'R : (1 - π) * x ∈ Rsub F := (Rsub F).mul_mem ((Rsub F).sub_mem (Rsub F).one_mem hπR) hx
  have hx'J : IsJ ((1 - π) * x) := hJ.mul_left ((Rsub F).sub_mem (Rsub F).one_mem hπR).2
  have hdecomp : (⟨x, hx⟩ : Rsub F) = ⟨π * x, hπx.mem_Rsub⟩ + ⟨(1 - π) * x, hx'R⟩ :=
    Subtype.ext (by simp [sub_mul])
  rw [hdecomp]
  refine hadd _ _ (hgood _ hπx) (ih _ ?_ _ hx'R hx'J rfl)
  have : FiniteDimensional F (LinearMap.range x) := hJ.1
  rw [← hd, Module.End.mul_eq_comp, LinearMap.range_comp]
  refine finrank_map_lt hwr hw0 ?_
  change w - χ w • w = 0
  rw [hχ, one_smul, sub_self]

/-- **`ker ψ` lies in the left socle of `R`.** -/
theorem mem_soc_of_psi_eq_zero {x : Rsub F} (h : psi (x : E F) = 0) :
    x ∈ SocleDiv.soc (Rsub F) := by
  have := good_induction (F := F) (· ∈ SocleDiv.soc (Rsub F)) (Submodule.zero_mem _)
    (fun _ _ => Submodule.add_mem _) (fun r hr => by
      by_cases h0 : r = 0
      · subst h0; exact Submodule.zero_mem _
      · exact SocleDiv.le_soc (hr.isAtom_left h0) (Ideal.mem_span_singleton_self _))
    x.property (isJ_of_mem_Rsub_of_psi_eq_zero x.property h)
  exact this

/-- **`ker ψ` lies in the right socle of `R`.** -/
theorem op_mem_soc_of_psi_eq_zero {x : Rsub F} (h : psi (x : E F) = 0) :
    MulOpposite.op x ∈ SocleDiv.soc (Rsub F)ᵐᵒᵖ := by
  have := good_induction (F := F) (fun y => MulOpposite.op y ∈ SocleDiv.soc (Rsub F)ᵐᵒᵖ)
    (by rw [MulOpposite.op_zero]; exact Submodule.zero_mem _)
    (fun _ _ ha hb => by rw [MulOpposite.op_add]; exact Submodule.add_mem _ ha hb)
    (fun r hr => by
      by_cases h0 : r = 0
      · subst h0; exact Submodule.zero_mem _
      · exact SocleDiv.le_soc (hr.isAtom_right h0) (Ideal.mem_span_singleton_self _))
    x.property (isJ_of_mem_Rsub_of_psi_eq_zero x.property h)
  exact this

/-- Elements outside `ker ψ` are invertible modulo `ker ψ`, on either side. -/
theorem exists_mul_psi_eq_one {x : Rsub F} (h : psi (x : E F) ≠ 0) :
    ∃ y : Rsub F, psi ((y * x : Rsub F) : E F) = 1 ∧ psi ((x * y : Rsub F) : E F) = 1 := by
  refine ⟨⟨mulSplit F (psi (x : E F))⁻¹, mulSplit_mem_Rsub _⟩, ?_, ?_⟩
  · rw [← psiR_apply, map_mul, psiR_apply, psiR_apply, psi_mulSplit, inv_mul_cancel₀ h]
  · rw [← psiR_apply, map_mul, psiR_apply, psiR_apply, psi_mulSplit, mul_inv_cancel₀ h]

end GoodearlBergman

/-- **Semi-Artinian from a socle with a division cofactor.**  If every `P`-element lies in the
left socle and every other element is left invertible modulo `P`, every proper left ideal `N` is
covered: by `N ⊔ A` for a minimal left ideal `A ⊄ N`, or else `N ⊇ soc` and `⊤` covers `N`. -/
theorem SocleDiv.p177_left {A : Type u} [Ring A] {P : A → Prop}
    (hsoc : ∀ x, P x → x ∈ SocleDiv.soc A) (hinv : ∀ x, ¬ P x → ∃ y, P (y * x - 1)) :
    P_177.left A := by
  intro N hN
  by_cases hcase : ∃ J : Ideal A, IsAtom J ∧ ¬ J ≤ N
  · obtain ⟨J, hJ, hJN⟩ := hcase
    exact exists_covBy_of_isAtom N hJ hJN
  push Not at hcase
  have hsocN : SocleDiv.soc A ≤ N := sSup_le fun J hJ => hcase J hJ
  refine exists_covBy_of_isMaximal N hN fun x hxN => ?_
  have hPx : ¬ P x := fun h => hxN (hsocN (hsoc x h))
  obtain ⟨y, hy⟩ := hinv x hPx
  have h1 : y * x - 1 ∈ N := hsocN (hsoc _ hy)
  have h2 : y * x ∈ Ideal.span ({x} : Set A) :=
    Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x)
  rw [show (1 : A) = y * x - (y * x - 1) from (sub_sub_cancel _ _).symm]
  exact sub_mem (Ideal.mem_sup_right h2) (Ideal.mem_sup_left h1)

end DartLean
