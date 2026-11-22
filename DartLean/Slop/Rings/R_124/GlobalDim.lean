module

public import DartLean.Slop.Rings.R_124.Properties
public import DartLean.Slop.Rings.R_124.Monomial
public import DartLean.Slop.Rings.R_124.P_123
public import DartLean.Slop.Rings.R_124.P_126
public import DartLean.Slop.Dimension.WeakGlobalDimDirectedUnion
public import DartLean.Slop.Modules.ProjectiveIdealRegular
public import DartLean.Slop.RingTheorems.T_100275
public import DartLean.Slop.RingTheorems.T_491
public import DartLean.Slop.RingTheorems.T_294
public import MathlibPRs.PR29703.RingTheory.RegularLocalRing.Syzygy

@[expose] public section

/-!
# `RING_000124` (Cohn's `F₂[Γ]`): weak global dimension `2`, global dimension `3`

* **`w.gl.dim ≤ 2`.**  Every finite subset of `R_124` lies in a copy `φ(F₂[X, Y])` of the
  polynomial ring (`R_124.Core.exists_emb`, `R_124.Core.phi`), which has global dimension `2` (Hilbert's syzygy
  theorem); a directed union of such subrings has `w.gl.dim ≤ 2`
  (`DirectedUnionWGD.weakGlobalDim_le_two_of_cover`, Berstein's direct-limit bound at `n = 2`).
* **`w.gl.dim ≥ 2`.**  `w.gl.dim ≤ 1` would make the commutative ring arithmetical (`T_100275`),
  hence a Prüfer domain (`T_491`), hence (being Schreier, `P_126_R_124`) Bezout (`T_294`) and GCD
  (`T_295`), contradicting `not_P_123_R_124`.
* **`gl.dim ≤ 3`**: `R_124` is countable (`P_149_R_124`), so Jensen's bound
  `gl.dim ≤ w.gl.dim + 1` applies (`CountableWeakGlobalDimTwo`).
* **`gl.dim ≥ 3`.**  For `J = (X^{(1,2)}, X^{(2,1)})` the syzygy module of `(X^{(1,2)}, X^{(2,1)})`
  is isomorphic to `X^{(1,2)}R ∩ X^{(2,1)}R` (`(r, s) ↦ r X^{(1,2)}`), which is not finitely
  generated (`R_124.Core.not_fg_inf`) and contains the regular element `X^{(3,3)}`, so it is not
  projective (`fg_of_projective_of_regular_mem`).  Hence `pd J ≥ 2` and `pd (R/J) ≥ 3`.
-/

universe u

open CategoryTheory

namespace DartLean

section

open AddMonoidAlgebra

namespace R_124.Core

/-- `a = (1,2)`. -/
def a12 : CohnMonoid := pt 1 2 one_pos two_pos

/-- `b = (2,1)`. -/
def b21 : CohnMonoid := pt 2 1 two_pos one_pos

/-- Exponents of elements of `(X^{(1,2)}) ⊓ (X^{(2,1)})` have first coordinate `> 2`. -/
theorem two_lt_of_mem_inf {f : R_124}
    (hf : f ∈ Ideal.span {mono a12} ⊓ Ideal.span {mono b21}) :
    ∀ s ∈ (f : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff.support, 2 < (s : ℚ × ℚ).1 := by
  classical
  obtain ⟨⟨g, rfl⟩, hb⟩ := And.intro (Ideal.mem_span_singleton'.mp hf.1) hf.2
  obtain ⟨g', hg'⟩ := Ideal.mem_span_singleton'.mp hb
  intro s hs
  have hs1 := AddMonoidAlgebra.support_coeff_mul_single_subset (k := ZMod 2) g 1 a12 hs
  have hs2 := AddMonoidAlgebra.support_coeff_mul_single_subset (k := ZMod 2) g' 1 b21
    (hg' ▸ hs)
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hs1
  obtain ⟨t', -, ht'⟩ := Finset.mem_image.mp hs2
  have e1 := congrArg (fun x : CohnMonoid => (x : ℚ × ℚ).1) ht'
  have e2 := congrArg (fun x : CohnMonoid => (x : ℚ × ℚ).2) ht'
  simp only [AddSubmonoid.coe_add, Prod.fst_add, Prod.snd_add, a12, b21, coe_pt] at e1 e2 ⊢
  have ht2 := snd_nonneg t
  by_cases ht0 : t' = 0
  · subst ht0
    simp only [ZeroMemClass.coe_zero, Prod.snd_zero] at e2
    linarith
  · have := (pos_of_ne_zero ht0).1
    linarith

theorem not_fg_inf : ¬ (Ideal.span {mono a12} ⊓ Ideal.span {mono b21}).FG := by
  classical
  rintro ⟨S, hS⟩
  set D : Finset ℚ := insert 3 (S.biUnion fun h =>
    (h : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff.support.image fun s : CohnMonoid => (s : ℚ × ℚ).1)
  set c := D.min' (Finset.insert_nonempty _ _)
  have hmemJ : ∀ h ∈ S, h ∈ Ideal.span {mono a12} ⊓ Ideal.span {mono b21} := fun h hh =>
    hS ▸ Submodule.subset_span hh
  have hc2 : 2 < c := by
    obtain ⟨x, hxD, hx⟩ : ∃ x ∈ D, x = c := ⟨c, D.min'_mem _, rfl⟩
    rw [← hx]
    rcases Finset.mem_insert.mp hxD with rfl | hx'
    · norm_num
    · obtain ⟨h, hh, hx''⟩ := Finset.mem_biUnion.mp hx'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx''
      exact two_lt_of_mem_inf (hmemJ h hh) s hs
  have hle : Ideal.span {mono a12} ⊓ Ideal.span {mono b21} ≤ fstGe c := by
    rw [← hS]
    refine Submodule.span_le.mpr fun h hh => ?_
    intro s hs
    exact D.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨h, hh, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩))
  set e := (2 + c) / 2
  have he2 : 2 < e := by simp only [e]; linarith
  have hmem : mono (pt e 3 (by linarith) (by norm_num)) ∈
      Ideal.span {mono a12} ⊓ Ideal.span {mono b21} := by
    refine ⟨Ideal.mem_span_singleton'.mpr ⟨mono (pt (e - 1) 1 (by linarith) one_pos), ?_⟩,
      Ideal.mem_span_singleton'.mpr ⟨mono (pt (e - 2) 2 (by linarith) two_pos), ?_⟩⟩
    · rw [← mono_add]; congr 1; apply Subtype.ext; simp [a12]; norm_num
    · rw [← mono_add]; congr 1; apply Subtype.ext; simp [b21]; norm_num
  have := hle hmem (pt e 3 (by linarith) (by norm_num)) (by rw [support_mono]; simp)
  simp only [coe_pt] at this
  simp only [e] at this
  linarith

end R_124.Core

end

namespace R124GlDim

open R_124.Core DirectedUnionWGD

/-- `F₂[X, Y]` has weak global dimension `≤ 2`. -/
theorem weakGlobalDim_mvPolynomial_le_two :
    weakGlobalDim (MvPolynomial (Fin 2) (ZMod 2)) ≤ 2 := by
  refine (weakGlobalDim_le_globalDimension _).trans ?_
  rw [Hilberts_Syzygy.{0, 0} (ZMod 2)]
  simp

/-- **`w.gl.dim R_124 ≤ 2`**: `R_124` is a directed union of polynomial rings `F₂[X, Y]`. -/
theorem weakGlobalDim_le_two : weakGlobalDim R_124 ≤ 2 := by
  classical
  refine weakGlobalDim_le_two_of_cover fun s ↦ ?_
  obtain ⟨g₁, g₂, he, hF⟩ := exists_emb (s.biUnion fun y ↦ y.coeff.support)
  refine ⟨MvPolynomial (Fin 2) (ZMod 2), inferInstance, phi g₁ g₂, phi_injective he,
    fun y hy ↦ ?_, weakGlobalDim_mvPolynomial_le_two⟩
  exact mem_range_phi he y fun m hm ↦ hF m (Finset.mem_biUnion.mpr ⟨y, hy, hm⟩)

/-- **`w.gl.dim R_124 > 1`**: otherwise `R_124` would be a GCD domain. -/
theorem not_weakGlobalDim_le_one : ¬ weakGlobalDim R_124 ≤ 1 := fun h ↦ by
  have h159 := (T_100275_le ⟨P_1_R_124, h⟩).1
  have h8 : P_8 R_124 := (inferInstance : IsDomain R_124)
  have h112 := T_491 ⟨h8, h159⟩
  have h68 := T_294.mpr ⟨h112, P_126_R_124, P_1_R_124⟩
  exact not_P_123_R_124 (T_295 h68)

theorem eq_two_of_le_of_not_le {w : WithBot ℕ∞} (h2 : w ≤ 2) (h1 : ¬ w ≤ 1) : w = 2 := by
  induction w using WithBot.recBotCoe with
  | bot => exact absurd bot_le h1
  | coe w =>
    induction w using ENat.recTopCoe with
    | top => exact absurd h2 (by decide)
    | coe n =>
      have h2c : ((n : ℕ) : WithBot ℕ∞) ≤ ((2 : ℕ) : WithBot ℕ∞) := h2
      have h2' : n ≤ 2 := by exact_mod_cast h2c
      have h1' : ¬ n ≤ 1 := fun h ↦ h1 (by
        have : ((n : ℕ) : WithBot ℕ∞) ≤ ((1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast h
        exact this)
      have : n = 2 := by omega
      subst this
      rfl

/-- `X^{(3,3)} ∈ X^{(1,2)}R ∩ X^{(2,1)}R`. -/
theorem mono33_mem_inf : mono (pt 3 3 (by norm_num) (by norm_num)) ∈
    Ideal.span {mono a12} ⊓ Ideal.span {mono b21} := by
  refine ⟨Ideal.mem_span_singleton'.mpr ⟨mono (pt 2 1 two_pos one_pos), ?_⟩,
    Ideal.mem_span_singleton'.mpr ⟨mono (pt 1 2 one_pos two_pos), ?_⟩⟩
  · rw [← mono_add]; congr 1; apply Subtype.ext; simp [a12]; norm_num
  · rw [← mono_add]; congr 1; apply Subtype.ext; simp [b21]; norm_num

/-- The syzygy module of `(X^{(1,2)}, X^{(2,1)})` is `X^{(1,2)}R ∩ X^{(2,1)}R`. -/
noncomputable def syzEquiv :
    LinearMap.ker (L ![mono a12, mono b21]) ≃ₗ[R_124]
      (Ideal.span {mono a12} ⊓ Ideal.span {mono b21} : Ideal R_124) := by
  let a := mono a12
  let b := mono b21
  have ha : a ≠ 0 := mono_ne_zero _
  have hb : b ≠ 0 := mono_ne_zero _
  have hker : ∀ v : Fin 2 → R_124, v ∈ LinearMap.ker (L ![a, b]) ↔ v 0 * a + v 1 * b = 0 := by
    intro v
    simp [L, Fintype.linearCombination_apply, Fin.sum_univ_two]
  let f : LinearMap.ker (L ![a, b]) →ₗ[R_124]
      (Ideal.span {a} ⊓ Ideal.span {b} : Ideal R_124) :=
    { toFun := fun v ↦ ⟨(v : Fin 2 → R_124) 0 * a, Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩,
        Ideal.mem_span_singleton'.mpr ⟨-(v : Fin 2 → R_124) 1, by
          have := (hker v).mp v.property
          linear_combination -this⟩⟩
      map_add' := fun v w ↦ Subtype.ext (by simp [add_mul])
      map_smul' := fun r v ↦ Subtype.ext (by
        change (r • (v : Fin 2 → R_124)) 0 * a = r * ((v : Fin 2 → R_124) 0 * a)
        simp [mul_assoc]) }
  refine LinearEquiv.ofBijective f ⟨fun v w h ↦ ?_, fun c ↦ ?_⟩
  · have h0 : (v : Fin 2 → R_124) 0 * a = (w : Fin 2 → R_124) 0 * a := congrArg Subtype.val h
    have e0 : (v : Fin 2 → R_124) 0 = (w : Fin 2 → R_124) 0 := mul_right_cancel₀ ha h0
    have hv := (hker v).mp v.property
    have hw := (hker w).mp w.property
    have e1 : (v : Fin 2 → R_124) 1 = (w : Fin 2 → R_124) 1 := by
      refine mul_right_cancel₀ hb ?_
      linear_combination hv - hw - a * e0
    refine Subtype.ext (funext fun i ↦ ?_)
    fin_cases i
    · exact e0
    · exact e1
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp c.property.1
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp c.property.2
    refine ⟨⟨![r, -s], (hker _).mpr ?_⟩, Subtype.ext ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hr, ← hs]
      ring
    · change r * a = c
      exact hr

/-- **`gl.dim R_124 > 2`**: `pd (R ⧸ (X^{(1,2)}, X^{(2,1)})) = 3`. -/
theorem not_globalDimension_le_two : ¬ globalDimension.{0} R_124 ≤ 2 := by
  intro h0
  have h := (globalDimension_le_iff R_124 2).mp (by exact_mod_cast h0)
  let p : (Fin 2 → R_124) →ₗ[R_124] R_124 := L ![mono a12, mono b21]
  let J := LinearMap.range p
  let S2 : ShortComplex (ModuleCat.{0} R_124) :=
    ShortComplex.mk (ModuleCat.ofHom J.subtype) (ModuleCat.ofHom J.mkQ)
      (by ext x; exact (Submodule.Quotient.mk_eq_zero _).mpr x.property)
  have hS2 : S2.ShortExact := ModuleCat.shortComplex_shortExact _
    (LinearMap.exact_subtype_mkQ J) (Submodule.injective_subtype _) (Submodule.mkQ_surjective _)
  have hP2 : Projective S2.X₂ :=
    (IsProjective.iff_projective R_124).mp inferInstance
  have h3 : HasProjectiveDimensionLT S2.X₃ (1 + 2) := h (ModuleCat.of R_124 (R_124 ⧸ J))
  have hJ : HasProjectiveDimensionLT S2.X₁ (1 + 1) := (hS2.hasProjectiveDimensionLT_X₃_iff 1 hP2).mp h3
  let S1 : ShortComplex (ModuleCat.{0} R_124) :=
    ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker p.rangeRestrict).subtype)
      (ModuleCat.ofHom p.rangeRestrict)
      (by ext x; exact congrArg Subtype.val (LinearMap.mem_ker.mp x.property))
  have hS1 : S1.ShortExact := ModuleCat.shortComplex_shortExact _
    (LinearMap.exact_subtype_ker_map _) (Submodule.injective_subtype _)
    (LinearMap.surjective_rangeRestrict _)
  have hP1 : Projective S1.X₂ :=
    (IsProjective.iff_projective (Fin 2 → R_124)).mp inferInstance
  have hK : HasProjectiveDimensionLT S1.X₁ (0 + 1) :=
    (hS1.hasProjectiveDimensionLT_X₃_iff 0 hP1).mp hJ
  have hKproj : Projective S1.X₁ := projective_iff_hasProjectiveDimensionLT_one.mpr hK
  have hKmod : Module.Projective R_124 (LinearMap.ker p.rangeRestrict) :=
    (IsProjective.iff_projective _).mpr hKproj
  rw [LinearMap.ker_rangeRestrict] at hKmod
  have hinf : Module.Projective R_124
      (Ideal.span {mono a12} ⊓ Ideal.span {mono b21} : Ideal R_124) :=
    Module.Projective.of_equiv syzEquiv
  refine not_fg_inf (fg_of_projective_of_regular_mem _ hinf mono33_mem_inf fun y hy ↦ ?_)
  exact (mul_eq_zero.mp hy).resolve_right (mono_ne_zero _)

end R124GlDim

end DartLean
