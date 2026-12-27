module

public import DartLean.Slop.Rings.R_70.Socle
public import DartLean.Slop.Rings.R_93.Properties
public import DartLean.Slop.RingProperties.P_108.Def
public import DartLean.Slop.Rings.R_70.Properties

@[expose] public section

namespace DartLean

/-! # `RING_000070` is right FI-injective (`PROP_000108`)

The argument of `P_108_right_R_93` (`Rings/R_93/Properties.lean`) transfers verbatim, with the scalar
part `R_93 ↠ ℚ` replaced by "invertible modulo the finite-rank ideal `I`".  Let `T` be a right
ideal and `f : T → R_70` right linear with finitely generated image.

* As for `R_93`, there is a linear `c : V → V` with `c ∘ t = f(t)` for every `t ∈ T`, whose range
  lies in the span of the ranges of the `f(t)` (`R_93.exists_comp_eq`; the kernel condition uses
  only the rank-one elements of `R_70`).
* `c ∈ R_70`.  If every `f(t)` has finite rank, so does `c`, and a finite-rank matrix is trivially
  eventually Toeplitz.  Otherwise some `f(t₀) ∉ I`, so `t₀ ∉ I`; with `t₀ = t₀ y t₀` and
  `t₀ z ≡ 1 (mod I)`, `g = t₀ y ∈ T` satisfies `1 - g = (1 - g)(1 - t₀ z) ∈ I`, and
  `c = f(g) + c (1 - g)` is eventually Toeplitz plus finite rank.

So `f` is left multiplication by `c`. -/

namespace R70

open Finsupp

/-- A rank-one element `φ ⊗ w` of `R_70`. -/
noncomputable def rk1 (φ : Module.Dual ℚ (V_70 ℚ)) (w : V_70 ℚ) : R_70 :=
  ⟨φ.smulRight w, toeplitz_70_smulRight φ w⟩

@[simp] theorem val70_rk1 (φ : Module.Dual ℚ (V_70 ℚ)) (w : V_70 ℚ) :
    val70 (rk1 φ w) = φ.smulRight w := rfl

/-- Finitely generated range forces finitely many nonzero rows. -/
theorem exists_rowsVanish_of_fg {h : E_70 ℚ} (hfg : (LinearMap.range h).FG) :
    ∃ n, RowsVanish n h := by
  classical
  obtain ⟨s, hs⟩ := hfg
  set S : Finset ℕ := s.biUnion fun g => g.support
  refine ⟨S.sup id + 1, fun v i hi => ?_⟩
  have hmem : h v ∈ Finsupp.supported ℚ ℚ (↑S : Set ℕ) := by
    have : h v ∈ Submodule.span ℚ (s : Set (V_70 ℚ)) := by rw [hs]; exact ⟨v, rfl⟩
    refine (Submodule.span_le.mpr ?_) this
    intro g hg
    rw [SetLike.mem_coe, Finsupp.mem_supported]
    intro j hj
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨g, hg, hj⟩)
  rw [Finsupp.mem_supported] at hmem
  by_contra hne
  have := hmem (Finsupp.mem_support_iff.mpr hne)
  have hle := Finset.le_sup (f := id) (Finset.mem_coe.mp this)
  simp only [id] at hle
  omega

/-- Finitely many nonzero rows force finitely generated range. -/
theorem fg_of_rowsVanish {h : E_70 ℚ} {n : ℕ} (hn : RowsVanish n h) :
    (LinearMap.range h).FG := by
  classical
  refine Submodule.FG.of_le (Submodule.fg_span (Set.toFinite
    ((Finset.range n).image fun i => (Finsupp.single i (1 : ℚ) : V_70 ℚ) : Set (V_70 ℚ)))) ?_
  rintro _ ⟨v, rfl⟩
  rw [← Finsupp.sum_single (h v)]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hin : i < n := by
    by_contra hc
    exact (Finsupp.mem_support_iff.mp hi) (hn v i (by omega))
  rw [show Finsupp.single i (h v i) = h v i • Finsupp.single i (1 : ℚ) by simp]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]; exact ⟨i, hin, rfl⟩))

theorem finRk_iff_fg {x : R_70} : FinRk x ↔ (LinearMap.range (val70 x)).FG :=
  ⟨fun ⟨_, hn⟩ => fg_of_rowsVanish hn, exists_rowsVanish_of_fg⟩

end R70

open R70 in
/-- **`RING_000070` is right FI-injective** (`PROP_000108`). -/
@[dart_ring_property]
theorem P_108_right_R_70 : P_108.right R_70 := by
  classical
  intro T f hfg
  set e₀ : V_70 ℚ := Finsupp.single 0 1
  set φ₀ : Module.Dual ℚ (V_70 ℚ) := FunLike.evalLinearMap ℚ (V_70 ℚ) 0
  set Φ := Finsupp.linearCombination ℚ
    (fun p : T × V_70 ℚ => val70 (p.1 : R_70ᵐᵒᵖ).unop p.2)
  set Ψ := Finsupp.linearCombination ℚ
    (fun p : T × V_70 ℚ => val70 (f p.1).unop p.2)
  have hker : LinearMap.ker Φ ≤ LinearMap.ker Ψ := by
    intro x hx
    rw [LinearMap.mem_ker, Finsupp.linearCombination_apply, Finsupp.sum] at hx ⊢
    set r : T × V_70 ℚ → R_70 := fun p => rk1 φ₀ (x p • p.2)
    set t' : T := ∑ p ∈ x.support, MulOpposite.op (r p) • p.1
    have hr : ∀ p, val70 (r p) e₀ = x p • p.2 := fun p => by
      simp [r, φ₀, e₀, FunLike.evalLinearMap_apply]
    have hval_mul : ∀ a b : R_70, val70 (a * b) = val70 a * val70 b := fun _ _ => rfl
    have hval_sum : ∀ (s : Finset (T × V_70 ℚ)) (g : T × V_70 ℚ → R_70),
        val70 (∑ p ∈ s, g p) = ∑ p ∈ s, val70 (g p) := fun s g =>
      map_sum (R_70sub ℚ).subtype g s
    have ht'e : val70 (t' : R_70ᵐᵒᵖ).unop e₀ = 0 := by
      rw [← hx]
      simp only [t', Submodule.coe_sum, Submodule.coe_smul, Finset.unop_sum, smul_eq_mul,
        MulOpposite.unop_mul, MulOpposite.unop_op, hval_sum, hval_mul, LinearMap.sum_apply,
        mul_apply_eq_comp, hr, map_smul]
    have hft' : val70 (f t').unop e₀ = ∑ p ∈ x.support, x p • val70 (f p.1).unop p.2 := by
      simp only [t', map_sum, map_smul, smul_eq_mul, Finset.unop_sum, MulOpposite.unop_mul,
        MulOpposite.unop_op, hval_sum, hval_mul, LinearMap.sum_apply, mul_apply_eq_comp, hr]
    set P : R_70 := rk1 φ₀ e₀
    have hP0 : MulOpposite.op P • t' = 0 := by
      refine Subtype.ext (MulOpposite.unop_injective (val70_injective ?_))
      refine LinearMap.ext fun v => ?_
      simp only [Submodule.coe_smul, smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op,
        hval_mul, mul_apply_eq_comp, Submodule.coe_zero, MulOpposite.unop_zero]
      rw [show val70 P v = v 0 • e₀ from rfl, map_smul, ht'e, smul_zero]
      rfl
    have h1 := congrArg (fun z : R_70ᵐᵒᵖ => val70 z.unop e₀) (map_smul f (MulOpposite.op P) t')
    simp only [hP0, map_zero, MulOpposite.unop_zero, smul_eq_mul,
      MulOpposite.unop_mul, MulOpposite.unop_op] at h1
    rw [hval_mul, mul_apply_eq_comp, show val70 P e₀ = e₀ by simp [P, φ₀, e₀, FunLike.evalLinearMap_apply]] at h1
    rw [← hft']
    exact h1.symm
  obtain ⟨c, hc, hcrange⟩ := R_93.exists_comp_eq Φ Ψ hker
  have hct : ∀ t : T, c * val70 (t : R_70ᵐᵒᵖ).unop = val70 (f t).unop := by
    intro t
    refine LinearMap.ext fun v => ?_
    have := congrArg (fun F => F (Finsupp.single (t, v) 1)) hc
    simpa [Φ, Ψ] using this
  -- `c ∈ R_70`
  have hcmem : Toeplitz_70 c := by
    by_cases hA : ∀ t : T, FinRk (f t).unop
    · refine toeplitz_70_of_rowsVanish (exists_rowsVanish_of_fg ?_).choose_spec
      obtain ⟨s, hs⟩ := hfg
      set U : Submodule ℚ (V_70 ℚ) := s.sup fun a => LinearMap.range (val70 a.unop)
      have hsS : ∀ a ∈ s, FinRk a.unop := by
        intro a ha
        have : a ∈ LinearMap.range f := hs ▸ Submodule.subset_span ha
        obtain ⟨t, rfl⟩ := this
        exact hA t
      have hUfg : U.FG := Submodule.fg_finset_sup s _ fun a ha => finRk_iff_fg.mp (hsS a ha)
      have hspan : ∀ z ∈ Submodule.span R_70ᵐᵒᵖ (s : Set R_70ᵐᵒᵖ),
          LinearMap.range (val70 z.unop) ≤ U := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem a ha => exact Finset.le_sup (f := fun a => LinearMap.range (val70 a.unop)) ha
        | zero =>
          rintro _ ⟨v, rfl⟩
          exact U.zero_mem
        | add x y _ _ hx hy =>
          rintro _ ⟨v, rfl⟩
          exact U.add_mem (hx ⟨v, rfl⟩) (hy ⟨v, rfl⟩)
        | smul a x _ hx =>
          rintro _ ⟨v, rfl⟩
          exact hx ⟨val70 a.unop v, rfl⟩
      refine hUfg.of_le (hcrange.trans ?_)
      rw [Finsupp.range_linearCombination, Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact hspan _ (hs ▸ ⟨p.1, rfl⟩) ⟨p.2, rfl⟩
    · push Not at hA
      obtain ⟨t₀, ht₀⟩ := hA
      have ht₀S : ¬ FinRk (t₀ : R_70ᵐᵒᵖ).unop := by
        intro hS
        obtain ⟨p, hpS, hp⟩ := R_93.exists_comp_eq_self_of_fg (finRk_iff_fg.mp hS)
        obtain ⟨n, hn⟩ := exists_rowsVanish_of_fg hpS
        set pp : R_70 := ⟨p, toeplitz_70_of_rowsVanish hn⟩
        have h1 : MulOpposite.op pp • t₀ = t₀ :=
          Subtype.ext (MulOpposite.unop_injective (val70_injective hp))
        refine ht₀ ?_
        rw [← h1, map_smul, smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op]
        exact finRk_mul_left _ ⟨n, hn⟩
      obtain ⟨y, hy⟩ := P_14_R_70 (t₀ : R_70ᵐᵒᵖ).unop
      obtain ⟨z, hz⟩ := exists_right_inv ht₀S
      set gT : T := MulOpposite.op y • t₀
      have hgT : (gT : R_70ᵐᵒᵖ).unop = (t₀ : R_70ᵐᵒᵖ).unop * y := by simp [gT]
      set a := (t₀ : R_70ᵐᵒᵖ).unop with ha
      have h1g : FinRk (1 - a * y) := by
        have h0 : (1 - a * y) * (a * z) = 0 := by
          rw [sub_mul, one_mul, show a * y * (a * z) = a * y * a * z by noncomm_ring, ← hy,
            sub_self]
        have e : 1 - a * y = (1 - a * y) * (a * z - 1) * (-1) := by
          rw [mul_neg_one, mul_sub, mul_one, h0, zero_sub, neg_neg]
        rw [e]
        exact finRk_mul_right _ (finRk_mul_left _ hz)
      obtain ⟨n, hn⟩ := h1g
      obtain ⟨m, hm⟩ := exists_rowsVanish_mul c hn
      have hsplit : c = val70 (f gT).unop + c * val70 (1 - a * y) := by
        rw [← hct gT, hgT]
        change c = c * val70 (a * y) + c * (1 - val70 (a * y))
        rw [mul_sub, mul_one]
        abel
      rw [hsplit]
      exact Toeplitz_70.add (f gT).unop.property (toeplitz_70_of_rowsVanish hm)
  refine ⟨LinearMap.toSpanSingleton R_70ᵐᵒᵖ R_70ᵐᵒᵖ (MulOpposite.op ⟨c, hcmem⟩), fun x hx => ?_⟩
  refine MulOpposite.unop_injective (val70_injective ?_)
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op]
  change c * val70 (MulOpposite.unop x) = _
  exact hct ⟨x, hx⟩

end DartLean
