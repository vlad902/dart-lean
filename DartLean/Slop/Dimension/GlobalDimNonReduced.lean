module

public import DartLean.Slop.Idealization.SkewSquareZeroSocle
public import DartLean.Slop.Polynomial.MvPolynomialSpanX
public import DartLean.Slop.Dimension.GlobalDimIdealQuotient
public import DartLean.Slop.Dimension.AuslanderFiltration
public import DartLean.Slop.Dimension.OsofskyChainRingDimension
public import DartLean.Slop.Dimension.WeakGlobalDimLocalization
public import DartLean.Slop.RingProperties.P_167.Def
public import DartLean.RingProperties.P_71.Def
public import DartLean.Slop.RingTheorems.T_58
public import DartLean.Slop.RingTheorems.T_59
public import DartLean.RingProperties.P_70.Def

@[expose] public section

/-!
# Infinite weak global dimension from a "loop"

`globalDimension_eq_top_of_loop` (in `FiniteRingComputations.lean`) shows `gl.dim R = ∞` when
`R ⧸ I` is a retract of its syzygy `I` and is not projective.  Here is the **flat** version,
which needs no Noetherian hypothesis: under the same "loop" hypotheses (`v ∈ I`, `v ≠ 0`,
`I v = 0 = v I`, `φ : I → R ⧸ I` with `φ v = 1`) the weak global dimension is `∞`, hence so is the
global dimension.

The proof dualizes into right modules: the character module `(R ⧸ I)⁺` is a retract of `I⁺`, and
`0 → (R ⧸ I)⁺ → R⁺ → I⁺ → 0` with `R⁺` injective shifts injective dimension down, so finite flat
dimension of `R ⧸ I` would make `(R ⧸ I)⁺` injective.  It is not: a character `χ` with
`χ [1] ≠ 0` vanishing on the image of the right annihilator of `v` cannot be extended from the
right ideal `v R` (an extension `G` gives `χ = G(v) = G(1) v`, so `χ [1] = G(1)[v] = 0`).
-/

universe u v

open CategoryTheory

namespace DartLean

namespace GlobalDimNonReduced

variable {R : Type u} [Ring R]

/-- The character module of `R ⧸ I` is not injective when `I` contains a `v` with `v ∉ v I`
(i.e. `R ⧸ I` is not flat: flatness would give `v = v l` for some `l ∈ I`). -/
theorem not_injective_rightDual_quotient (I : Ideal R) {v : R} (hvI : v ∈ I)
    (hv : ∀ l ∈ I, v * l ≠ v) :
    ¬ Module.Injective Rᵐᵒᵖ (RightDual R (R ⧸ I)) := by
  intro hinj
  set N : AddSubgroup (R ⧸ I) :=
    (AddMonoidHom.mulLeft v).ker.map (Submodule.mkQ I).toAddMonoidHom with hN
  have h1 : (QuotientAddGroup.mk' N (Submodule.Quotient.mk 1 : R ⧸ I)) ≠ 0 := by
    rw [Ne, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    rintro ⟨r, hr, hr1⟩
    have hr1' : r - 1 ∈ I := by
      rw [← Submodule.Quotient.eq]; exact hr1
    have hvr : v * r = 0 := hr
    refine hv (1 - r) ?_ ?_
    · have := I.neg_mem hr1'
      rwa [neg_sub] at this
    · rw [mul_sub, hvr, mul_one, sub_zero]
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero h1
  let c' : ((R ⧸ I) ⧸ N) →+ AddCircle (1 : ℚ) := c
  let χ : RightDual R (R ⧸ I) := RightDual.ofHom (c'.comp (QuotientAddGroup.mk' N))
  have hχN : ∀ n ∈ N, χ n = 0 := fun n hn ↦ by
    change c' (QuotientAddGroup.mk' N n) = 0
    rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff n).mpr hn, map_zero]
  let ψ : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (MulOpposite.op v)
  let φ : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] RightDual R (R ⧸ I) := LinearMap.toSpanSingleton Rᵐᵒᵖ _ χ
  have hker : LinearMap.ker ψ ≤ LinearMap.ker φ := by
    intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    have hz' : v * z.unop = 0 := by
      have := congrArg MulOpposite.unop hz
      simpa [ψ] using this
    refine RightDual.ext fun m ↦ ?_
    change χ (z.unop • m) = 0
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective I m
    refine hχN _ ⟨z.unop * s, ?_, rfl⟩
    change v * (z.unop * s) = 0
    rw [← mul_assoc, hz', zero_mul]
  let f := (LinearMap.ker ψ).liftQ ψ le_rfl
  have hf : Function.Injective f :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  obtain ⟨G, hG⟩ := hinj.out f hf ((LinearMap.ker ψ).liftQ φ hker)
  have h1 : G (MulOpposite.op v) = χ := by
    have := hG (Submodule.Quotient.mk 1)
    simp only [f, Submodule.liftQ_apply] at this; simpa [ψ, φ] using this
  have h2 : χ (Submodule.Quotient.mk 1) = 0 := by
    rw [← h1]
    have : G (MulOpposite.op v) = MulOpposite.op v • G 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [this, RightDual.smul_apply, MulOpposite.unop_op, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, mul_one, (Submodule.Quotient.mk_eq_zero I).mpr hvI, map_zero]
  exact hc h2

/-- **Weak global dimension `∞` from a self-reproducing cyclic module** (flat analogue of
`globalDimension_eq_top_of_retract`).  `I` is a left ideal, `R ⧸ I` is a retract of `I`, and `R ⧸ I`
is not flat, witnessed by `v ∈ I` with `v ∉ v I`. -/
theorem weakGlobalDim_eq_top_of_retract (I : Ideal R) (ι : (R ⧸ I) →ₗ[R] I)
    (φ : I →ₗ[R] (R ⧸ I)) (hφι : ∀ x, φ (ι x) = x) {v : R} (hvI : v ∈ I)
    (hv : ∀ l ∈ I, v * l ≠ v) :
    weakGlobalDim R = ⊤ := by
  have key : ∀ n : ℕ, ¬ HasInjectiveDimensionLT
      (ModuleCat.of Rᵐᵒᵖ (RightDual R (R ⧸ I))) (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro h
      have : Injective (ModuleCat.of Rᵐᵒᵖ (RightDual R (R ⧸ I))) :=
        injective_iff_hasInjectiveDimensionLT_one.mpr h
      exact not_injective_rightDual_quotient I hvI hv
        (Module.injective_module_of_injective_object _ _)
    | succ n ih =>
      intro h
      have hex : Function.Exact I.subtype I.mkQ := by
        intro x
        simp
      have hS := dualShortComplex_shortExact I.subtype I.mkQ
        (fun k ↦ hex.apply_apply_eq_zero k) Subtype.val_injective hex I.mkQ_surjective
      have hRinj : HasInjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ (RightDual R R)) (n + 1) := by
        have : Module.Injective Rᵐᵒᵖ (RightDual R R) :=
          (baer_rightDual_of_isFlat (isFlat_of_projective R)).injective
        have := Module.injective_object_of_injective_module Rᵐᵒᵖ (RightDual R R)
        have := injective_iff_hasInjectiveDimensionLT_one.mp this
        exact hasInjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega)
      have hI : HasInjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ (RightDual R I)) (n + 1) :=
        hS.hasInjectiveDimensionLT_X₃ (n + 1) hRinj h
      let r : Retract (ModuleCat.of Rᵐᵒᵖ (RightDual R (R ⧸ I)))
          (ModuleCat.of Rᵐᵒᵖ (RightDual R I)) :=
        ⟨ModuleCat.ofHom (RightDual.dualMap φ), ModuleCat.ofHom (RightDual.dualMap ι),
          ModuleCat.hom_ext (LinearMap.ext fun χ ↦ RightDual.ext fun x ↦ by
            change χ (φ (ι x)) = χ x
            rw [hφι])⟩
      exact ih (@Retract.hasInjectiveDimensionLT _ _ _ _ _ r (n + 1) hI)
  by_contra hne
  obtain ⟨n, hn⟩ := exists_natCast_ge_of_ne_top hne
  have hfd := (weakGlobalDim_le_natCast_iff R n).mp hn (ModuleCat.of R (R ⧸ I))
  exact key n (hasInjectiveDimensionLT_rightDual_of_hasFlatDimensionLT (n + 1) _ hfd)

/-- **Weak global dimension `∞` from a "loop" element** (flat analogue of
`globalDimension_eq_top_of_loop`, with no Noetherian hypothesis). -/
theorem weakGlobalDim_eq_top_of_loop (I : Ideal R) {v : R} (hvI : v ∈ I)
    (hv0 : v ≠ 0) (hIv : ∀ a ∈ I, a * v = 0) (hvI' : ∀ a ∈ I, v * a = 0)
    (φ : I →ₗ[R] (R ⧸ I)) (hφ : φ ⟨v, hvI⟩ = Submodule.Quotient.mk 1) :
    weakGlobalDim R = ⊤ := by
  let g : R →ₗ[R] I := LinearMap.toSpanSingleton R I ⟨v, hvI⟩
  have hg : I ≤ LinearMap.ker g := fun a ha => by
    rw [LinearMap.mem_ker]
    exact Subtype.ext (by simpa [g] using hIv a ha)
  let ι : (R ⧸ I) →ₗ[R] I := I.liftQ g hg
  have hφι : ∀ x, φ (ι x) = x := by
    intro x
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I x
    have : ι (Submodule.Quotient.mk r) = r • (⟨v, hvI⟩ : I) := by
      rw [Submodule.liftQ_apply]; rfl
    rw [this, map_smul, hφ, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  refine weakGlobalDim_eq_top_of_retract I ι φ hφι hvI fun l hl h => hv0 ?_
  rw [← h, hvI' l hl]

/-- **Weak global dimension `∞` from a square-zero element with `ann_l a = R a`.**  Then
`R a ≅ R ⧸ R a` (`[r] ↦ r a`), and `R ⧸ R a` is not flat as long as `a ∉ a R a`. -/
theorem weakGlobalDim_eq_top_of_mul_self_eq_zero {a : R} (haa : a * a = 0)
    (hann : ∀ z : R, z * a = 0 → ∃ u, z = u * a) (hbase : ∀ u : R, a * (u * a) ≠ a) :
    weakGlobalDim R = ⊤ := by
  let I : Ideal R := Ideal.span {a}
  have hmemI : ∀ x, x ∈ I ↔ ∃ u, u * a = x := fun x => by
    simp [I, Ideal.mem_span_singleton']
  have haI : a ∈ I := Ideal.subset_span rfl
  let g : R →ₗ[R] I := LinearMap.toSpanSingleton R I ⟨a, haI⟩
  have hg : I ≤ LinearMap.ker g := fun x hx => by
    obtain ⟨u, rfl⟩ := (hmemI x).1 hx
    rw [LinearMap.mem_ker]
    exact Subtype.ext (by simp [g, mul_assoc, haa])
  let ι : (R ⧸ I) →ₗ[R] I := I.liftQ g hg
  have hιsurj : Function.Surjective ι := by
    rintro ⟨x, hx⟩
    obtain ⟨u, rfl⟩ := (hmemI x).1 hx
    exact ⟨Submodule.Quotient.mk u, Subtype.ext (by simp [ι, g])⟩
  have hιinj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I x
    rw [LinearMap.mem_ker] at hx
    have hra : r * a = 0 := by simpa [ι, g] using congrArg Subtype.val hx
    obtain ⟨u, rfl⟩ := hann r hra
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact (hmemI _).2 ⟨u, rfl⟩
  let e := LinearEquiv.ofBijective ι ⟨hιinj, hιsurj⟩
  refine weakGlobalDim_eq_top_of_retract I ι e.symm (fun x => e.symm_apply_apply x) haI ?_
  intro l hl h
  obtain ⟨u, rfl⟩ := (hmemI l).1 hl
  exact hbase u h

/-- **Global dimension `∞` from a loop** (via `weakGlobalDim ≤ globalDimension`). -/
theorem globalDimension_eq_top_of_weakGlobalDim_eq_top (h : weakGlobalDim R = ⊤) :
    globalDimension.{u} R = ⊤ :=
  top_le_iff.mp (h ▸ weakGlobalDim_le_globalDimension R)

/-- **Character version of `weakGlobalDim_eq_top_of_loop`** (same hypotheses as
`globalDimension_eq_top_of_loop_char`). -/
theorem weakGlobalDim_eq_top_of_loop_char {K : Type*} [Ring K] (χ : R →+* K)
    (hχ : Function.Surjective χ) {v : R} (hvχ : χ v = 0) (hv0 : v ≠ 0)
    (hIv : ∀ a, χ a = 0 → a * v = 0) (hvI : ∀ a, χ a = 0 → v * a = 0)
    (β : RingHom.ker χ →+ K) (hβ : ∀ (r : R) (x : RingHom.ker χ), β (r • x) = χ r * β x)
    (hβv : β ⟨v, hvχ⟩ = 1) :
    weakGlobalDim R = ⊤ := by
  classical
  let I : Ideal R := RingHom.ker χ
  let σ : K → R := fun k => (hχ k).choose
  have hσ : ∀ k, χ (σ k) = k := fun k => (hχ k).choose_spec
  have hmk : ∀ a b : R, χ a = χ b →
      (Submodule.Quotient.mk a : R ⧸ I) = Submodule.Quotient.mk b := by
    intro a b h
    rw [Submodule.Quotient.eq]
    change χ (a - b) = 0
    rw [map_sub, h, sub_self]
  let φ : I →ₗ[R] (R ⧸ I) :=
    { toFun := fun x => Submodule.Quotient.mk (σ (β x))
      map_add' := fun x y => by
        rw [← Submodule.Quotient.mk_add]
        apply hmk
        rw [map_add, hσ, map_add, hσ, hσ]
      map_smul' := fun r x => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul]
        apply hmk
        rw [hσ, map_mul, hσ]
        exact hβ r x }
  refine weakGlobalDim_eq_top_of_loop I (v := v) hvχ hv0 hIv hvI φ ?_
  apply hmk
  rw [hσ, map_one]
  exact hβv

section TSZE

variable {R : Type u} {M : Type v} [Ring R] [Nontrivial R] [AddCommGroup M] [Module R M]
  [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]

/-- The projection `R ⋉ M → R` as a ring homomorphism. -/
def tszeFst : TrivSqZeroExt R M →+* R where
  toFun := TrivSqZeroExt.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **Trivial extensions with `R` a left direct summand of `M` have weak global dimension `∞`.**
If `f : M → R` is left `R`-linear with `f m = 1`, the square-zero ideal `0 ⊕ M` and the element
`v = (0, m)` form a loop: `(0 ⊕ M) v = 0 = v (0 ⊕ M)`, and `(a, x) ↦ [f x]` splits
`T ⧸ (0 ⊕ M) ≅ R ↪ 0 ⊕ M`, `[r] ↦ r v`. -/
theorem weakGlobalDim_tsze_eq_top (f : M →ₗ[R] R) {m : M} (hm : f m = 1) :
    weakGlobalDim (TrivSqZeroExt R M) = ⊤ := by
  classical
  let F : TrivSqZeroExt R M →+* R := tszeFst
  let I : Ideal (TrivSqZeroExt R M) := RingHom.ker F
  have hmem : ∀ x, x ∈ I ↔ x.fst = 0 := fun x => RingHom.mem_ker
  have hvI : TrivSqZeroExt.inr m ∈ I := (hmem _).2 rfl
  have hmk : ∀ a b : TrivSqZeroExt R M, a.fst = b.fst →
      (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I b := by
    intro a b h
    rw [Ideal.Quotient.eq, hmem, TrivSqZeroExt.fst_sub, h, sub_self]
  let φ : I →ₗ[TrivSqZeroExt R M] (TrivSqZeroExt R M ⧸ I) :=
    { toFun := fun x => Ideal.Quotient.mk I (TrivSqZeroExt.inl (f x.val.snd))
      map_add' := fun x y => by
        rw [← map_add]; apply hmk; simp
      map_smul' := fun r x => by
        rw [RingHom.id_apply]
        refine (hmk _ (r * TrivSqZeroExt.inl (f x.val.snd)) ?_).trans
          (Submodule.Quotient.mk_smul I r _)
        have hx : x.val.fst = 0 := (hmem _).1 x.property
        change f ((r * x.val).snd) = r.fst * f x.val.snd
        simp [TrivSqZeroExt.snd_mul, hx] }
  refine weakGlobalDim_eq_top_of_loop I hvI ?_ ?_ ?_ φ ?_
  · intro h
    have := congrArg f (congrArg TrivSqZeroExt.snd h)
    simp [hm] at this
  · intro a ha
    have : a.fst = 0 := (hmem _).1 ha
    ext <;> simp [this]
  · intro a ha
    have : a.fst = 0 := (hmem _).1 ha
    ext <;> simp [this]
  · change Ideal.Quotient.mk I (TrivSqZeroExt.inl (f m)) = Ideal.Quotient.mk I 1
    rw [hm, TrivSqZeroExt.inl_one]

/-- The global dimension version of `weakGlobalDim_tsze_eq_top`. -/
theorem globalDimension_tsze_eq_top (f : M →ₗ[R] R) {m : M} (hm : f m = 1) :
    globalDimension.{max u v} (TrivSqZeroExt R M) = ⊤ :=
  globalDimension_eq_top_of_weakGlobalDim_eq_top (weakGlobalDim_tsze_eq_top f hm)

omit [Nontrivial R] in
/-- **Character version of `weakGlobalDim_tsze_eq_top`.**  `χ₀ : R ↠ K` onto a division ring,
`β₀ : M → K` additive with `β₀ (r • x) = χ₀ r * β₀ x`, killing `M <• ker χ₀`, and `m ∈ M` with
`β₀ m = 1` annihilated on both sides by `ker χ₀`.  Then `(0, m)` is a loop at the kernel of
`R ⋉ M ↠ K`. -/
theorem weakGlobalDim_tsze_eq_top_char {K : Type*} [DivisionRing K] (χ₀ : R →+* K)
    (hχ₀ : Function.Surjective χ₀) (β₀ : M →+ K)
    (hβ₀ : ∀ (r : R) (x : M), β₀ (r • x) = χ₀ r * β₀ x)
    (hβ₀' : ∀ (a : R) (x : M), χ₀ a = 0 → β₀ (MulOpposite.op a • x) = 0)
    {m : M} (hm : β₀ m = 1) (hml : ∀ a : R, χ₀ a = 0 → a • m = 0)
    (hmr : ∀ a : R, χ₀ a = 0 → MulOpposite.op a • m = 0) :
    weakGlobalDim (TrivSqZeroExt R M) = ⊤ := by
  let χ : TrivSqZeroExt R M →+* K := χ₀.comp tszeFst
  have hχ : ∀ x, χ x = χ₀ x.fst := fun _ => rfl
  refine weakGlobalDim_eq_top_of_loop_char χ (fun k => ?_) (v := TrivSqZeroExt.inr m) ?_ ?_
    ?_ ?_ ((β₀.comp (TrivSqZeroExt.sndHom R M).toAddMonoidHom).comp
      (RingHom.ker χ).subtype.toAddMonoidHom) ?_ ?_
  · obtain ⟨r, rfl⟩ := hχ₀ k
    exact ⟨TrivSqZeroExt.inl r, rfl⟩
  · rw [hχ]; simp
  · intro h
    have := congrArg (fun x => β₀ x.snd) h
    simp [hm] at this
  · intro a ha
    rw [hχ] at ha
    ext <;> simp [hml _ ha]
  · intro a ha
    rw [hχ] at ha
    ext <;> simp [hmr _ ha]
  · rintro r ⟨x, hx⟩
    have hx' : χ₀ x.fst = 0 := hx
    change β₀ ((r * x).snd) = χ₀ r.fst * β₀ x.snd
    rw [TrivSqZeroExt.snd_mul, map_add, hβ₀]
    erw [hβ₀' _ _ hx']
    rw [add_zero]
  · exact hm

omit [Nontrivial R] in
/-- The global dimension version of `weakGlobalDim_tsze_eq_top_char`. -/
theorem globalDimension_tsze_eq_top_char {K : Type*} [DivisionRing K] (χ₀ : R →+* K)
    (hχ₀ : Function.Surjective χ₀) (β₀ : M →+ K)
    (hβ₀ : ∀ (r : R) (x : M), β₀ (r • x) = χ₀ r * β₀ x)
    (hβ₀' : ∀ (a : R) (x : M), χ₀ a = 0 → β₀ (MulOpposite.op a • x) = 0)
    {m : M} (hm : β₀ m = 1) (hml : ∀ a : R, χ₀ a = 0 → a • m = 0)
    (hmr : ∀ a : R, χ₀ a = 0 → MulOpposite.op a • m = 0) :
    globalDimension.{max u v} (TrivSqZeroExt R M) = ⊤ :=
  globalDimension_eq_top_of_weakGlobalDim_eq_top
    (weakGlobalDim_tsze_eq_top_char χ₀ hχ₀ β₀ hβ₀ hβ₀' hm hml hmr)

end TSZE


/-- A nonzero module over a division ring has a functional taking the value `1`. -/
theorem exists_linearMap_eq_one (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [Nontrivial V] : ∃ (f : V →ₗ[K] K) (m : V), f m = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K hx
  exact ⟨f, (f x)⁻¹ • x, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hf]⟩


/-! ### The skew dual numbers `SkewSquareZero.Dual k` -/

open SkewSquareZero in
/-- **Weak global dimension of `Dual k` is `∞`** (the loop of
`SkewSquareZero.globalDimension_dual_eq_top`, fed to the flat version). -/
theorem weakGlobalDim_skewDual_eq_top {k : Type u} [Field k]
    [MulSemiringAction (Multiplicative ℕ) k] : weakGlobalDim (Dual k) = ⊤ := by
  obtain ⟨ψ, hψ, hψ1⟩ := exists_twisted_retraction k
  let χ : Dual k →+* k :=
    { toFun := TrivSqZeroExt.fst
      map_one' := rfl
      map_mul' := fun x y => TrivSqZeroExt.fst_mul x y
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let β : RingHom.ker χ →+ k :=
    { toFun := fun x => ψ (TrivSqZeroExt.snd x.val).val
      map_zero' := by simp only [ZeroMemClass.coe_zero, TrivSqZeroExt.snd_zero]; exact ψ.map_zero
      map_add' := fun x y => by
        simp only [Submodule.coe_add, TrivSqZeroExt.snd_add]
        exact ψ.map_add _ _ }
  refine weakGlobalDim_eq_top_of_loop_char χ (fun a => ⟨pair a 0, rfl⟩)
    (v := pair 0 1) rfl ?_ ?_ ?_ β ?_ ?_
  · rw [Ne, pair_eq_zero_iff]; exact fun h => one_ne_zero h.2
  · intro a ha; exact mul_eq_zero_of_fst ha rfl
  · intro a ha; exact mul_eq_zero_of_fst rfl ha
  · rintro r ⟨x, hx⟩
    have hx0 : TrivSqZeroExt.fst x = 0 := hx
    change ψ (TrivSqZeroExt.snd (r * x)).val = TrivSqZeroExt.fst r * ψ (TrivSqZeroExt.snd x).val
    rw [TrivSqZeroExt.snd_mul, hx0, MulOpposite.op_zero, zero_smul, add_zero]
    rw [Twist.smul_def, Twist.val_mk, hψ]
  · change ψ (TrivSqZeroExt.snd (pair (0 : k) 1)).val = 1
    rw [snd_val_pair, hψ1]


/-! ### Quotients of polynomial rings by ideals inside `𝔪²` -/

section MvPoly

open MvPolynomial

/-- The `X i`-coefficient of a product: only `1 · X i` and `X i · 1` contribute. -/
theorem coeff_single_one_mul {σ K : Type*} [CommRing K] (i : σ) (f g : MvPolynomial σ K) :
    (f * g).coeff (Finsupp.single i 1) =
      constantCoeff f * g.coeff (Finsupp.single i 1) +
        f.coeff (Finsupp.single i 1) * constantCoeff g := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  have : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  rw [this, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [constantCoeff_eq]

/-- **A loop in `K[X_σ] ⧸ I`.**  If every element of `I` has zero constant term and zero
`X i`-coefficient (e.g. `I` is generated by monomials of degree `≥ 2`), and `X i` kills every
variable modulo `I`, then `X i` is a loop at the augmentation ideal, so the weak global dimension
is `∞`. -/
theorem weakGlobalDim_mvPolynomial_quot_eq_top {σ K : Type u} [Field K]
    (I : Ideal (MvPolynomial σ K)) (i : σ)
    (hI0 : ∀ f ∈ I, constantCoeff f = 0) (hI1 : ∀ f ∈ I, f.coeff (Finsupp.single i 1) = 0)
    (hXX : ∀ j, X i * X j ∈ I) :
    weakGlobalDim (MvPolynomial σ K ⧸ I) = ⊤ := by
  classical
  let A := MvPolynomial σ K
  let mk : A →+* A ⧸ I := Ideal.Quotient.mk I
  let χ : A ⧸ I →+* K := Ideal.Quotient.lift I constantCoeff hI0
  have hχ : ∀ f, χ (mk f) = constantCoeff f := fun _ => rfl
  let rep : A ⧸ I → A := fun x => (Ideal.Quotient.mk_surjective x).choose
  have hrep : ∀ x, mk (rep x) = x := fun x => (Ideal.Quotient.mk_surjective x).choose_spec
  have hcoeff : ∀ f g : A, mk f = mk g →
      f.coeff (Finsupp.single i 1) = g.coeff (Finsupp.single i 1) := by
    intro f g h
    have := hI1 _ (Ideal.Quotient.eq.mp h)
    rwa [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] at this
  let β₀ : A ⧸ I →+ K :=
    { toFun := fun x => (rep x).coeff (Finsupp.single i 1)
      map_zero' := by
        rw [hcoeff (rep 0) 0 (by rw [hrep, map_zero])]; simp
      map_add' := fun x y => by
        rw [hcoeff (rep (x + y)) (rep x + rep y) (by rw [hrep, map_add, hrep, hrep]),
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply] }
  have hβ₀ : ∀ f, β₀ (mk f) = f.coeff (Finsupp.single i 1) := fun f =>
    hcoeff _ _ (hrep _)
  have hspan : ∀ f : A, constantCoeff f = 0 → f * X i ∈ I := by
    intro f hf
    have hmem := sub_C_eval_zero_mem_span_X f
    have h0 : MvPolynomial.eval 0 f = 0 := by rw [MvPolynomial.eval_zero]; exact hf
    rw [h0, map_zero, sub_zero] at hmem
    clear hf h0
    induction hmem using Submodule.span_induction with
    | mem g hg =>
        obtain ⟨j, rfl⟩ := hg
        rw [mul_comm]; exact hXX j
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact I.add_mem ha hb
    | smul r a _ ha => rw [smul_eq_mul, mul_assoc]; exact I.mul_mem_left r ha
  have hIv : ∀ a : A ⧸ I, χ a = 0 → a * mk (X i) = 0 := by
    intro a ha
    rw [← hrep a, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hspan _ (by rwa [← hχ, hrep])
  refine weakGlobalDim_eq_top_of_loop_char χ (fun k => ⟨mk (C k), by simp [hχ]⟩)
    (v := mk (X i)) (by simp [hχ]) ?_ hIv (fun a ha => by rw [mul_comm]; exact hIv a ha)
    (β₀.comp (RingHom.ker χ).subtype.toAddMonoidHom) ?_ ?_
  · intro h
    have := congrArg β₀ h
    rw [hβ₀, map_zero, coeff_X_same] at this
    exact one_ne_zero this
  · rintro r ⟨x, hx⟩
    have hx' : constantCoeff (rep x) = 0 := by rw [← hχ, hrep]; exact hx
    change β₀ (r * x) = χ r * β₀ x
    rw [← hrep r, ← hrep x, ← map_mul, hβ₀, hβ₀, hχ, coeff_single_one_mul, hx', mul_zero,
      add_zero]
  · change β₀ (mk (X i)) = 1
    rw [hβ₀, coeff_X_same]

end MvPoly


/-- **Variant of `weakGlobalDim_eq_top_of_loop_char` without `v (ker χ) = 0`**: it suffices that
`v ∉ v (ker χ)` (this is what non-flatness of `R ⧸ ker χ` needs); `(ker χ) v = 0` still makes
`[r] ↦ r v` well defined. -/
theorem weakGlobalDim_eq_top_of_loop_char' {K : Type*} [Ring K] (χ : R →+* K)
    (hχ : Function.Surjective χ) {v : R} (hvχ : χ v = 0)
    (hIv : ∀ a, χ a = 0 → a * v = 0) (hbase : ∀ a, χ a = 0 → v * a ≠ v)
    (β : RingHom.ker χ →+ K) (hβ : ∀ (r : R) (x : RingHom.ker χ), β (r • x) = χ r * β x)
    (hβv : β ⟨v, hvχ⟩ = 1) :
    weakGlobalDim R = ⊤ := by
  classical
  let I : Ideal R := RingHom.ker χ
  let σ : K → R := fun k => (hχ k).choose
  have hσ : ∀ k, χ (σ k) = k := fun k => (hχ k).choose_spec
  have hmk : ∀ a b : R, χ a = χ b →
      (Submodule.Quotient.mk a : R ⧸ I) = Submodule.Quotient.mk b := by
    intro a b h
    rw [Submodule.Quotient.eq]
    change χ (a - b) = 0
    rw [map_sub, h, sub_self]
  let φ : I →ₗ[R] (R ⧸ I) :=
    { toFun := fun x => Submodule.Quotient.mk (σ (β x))
      map_add' := fun x y => by
        rw [← Submodule.Quotient.mk_add]
        apply hmk
        rw [map_add, hσ, map_add, hσ, hσ]
      map_smul' := fun r x => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul]
        apply hmk
        rw [hσ, map_mul, hσ]
        exact hβ r x }
  have hφ : φ ⟨v, hvχ⟩ = Submodule.Quotient.mk 1 := by
    apply hmk
    rw [hσ, map_one]
    exact hβv
  let g : R →ₗ[R] I := LinearMap.toSpanSingleton R I ⟨v, hvχ⟩
  have hg : I ≤ LinearMap.ker g := fun a ha => by
    rw [LinearMap.mem_ker]
    exact Subtype.ext (by simpa [g] using hIv a ha)
  let ι : (R ⧸ I) →ₗ[R] I := I.liftQ g hg
  have hφι : ∀ x, φ (ι x) = x := by
    intro x
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I x
    have : ι (Submodule.Quotient.mk r) = r • (⟨v, hvχ⟩ : I) := by
      rw [Submodule.liftQ_apply]; rfl
    rw [this, map_smul, hφ, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  exact weakGlobalDim_eq_top_of_retract I ι φ hφι hvχ fun l hl => hbase l hl


/-! ### `gl.dim ≤ 2` for trivial extensions whose bimodule sits in a corner -/

section CornerTSZE

variable {S : Type u} {M : Type u} [Ring S] [AddCommGroup M] [Module S M] [Module Sᵐᵒᵖ M]
  [SMulCommClass S Sᵐᵒᵖ M]

omit [SMulCommClass S Sᵐᵒᵖ M] in
/-- In `S ⋉ M`, a left ideal `L` inside `0 ⊕ M` is a projective module as soon as the
`S`-submodule `{m | (0, m) ∈ L}` is `S`-projective, provided the left `S`-action on `M` factors
through `S e` and `M (S e) = 0` (so `(s e, 0)` acts on `(0, m)` exactly as `s e` does on `m`). -/
theorem projective_ideal_tsze_of_le {e : S}
    (hl : ∀ (s : S) (m : M), s • m = (s * e) • m)
    (hr : ∀ (s : S) (m : M), MulOpposite.op (s * e) • m = 0)
    (hP : ∀ P : Submodule S M, Module.Projective S P) [SMulCommClass S Sᵐᵒᵖ M]
    (L : Ideal (TrivSqZeroExt S M)) (hL : ∀ x ∈ L, x.fst = 0) :
    Module.Projective (TrivSqZeroExt S M) L := by
  classical
  let T := TrivSqZeroExt S M
  let P : Submodule S M :=
    { carrier := {m | (TrivSqZeroExt.inr m : T) ∈ L}
      add_mem' := fun {a b} ha hb => by
        change TrivSqZeroExt.inr (a + b) ∈ L
        rw [TrivSqZeroExt.inr_add]; exact L.add_mem ha hb
      zero_mem' := by change TrivSqZeroExt.inr 0 ∈ L; rw [TrivSqZeroExt.inr_zero]; exact L.zero_mem
      smul_mem' := fun c m hm => by
        change TrivSqZeroExt.inr (c • m) ∈ L
        rw [← TrivSqZeroExt.inl_mul_inr]; exact L.mul_mem_left _ hm }
  have hxL : ∀ x : L, (TrivSqZeroExt.inr (x.val.snd) : T) = x.val := fun x =>
    TrivSqZeroExt.ext (by simp [hL x.val x.property]) (by simp)
  let pv : L → P := fun x => ⟨x.val.snd, by change TrivSqZeroExt.inr _ ∈ L; rw [hxL]; exact x.property⟩
  have hpv : ∀ (t : T) (x : L), ((pv (t • x) : P) : M) = t.fst • ((pv x : P) : M) := by
    intro t x
    change (t * x.val).snd = _
    rw [TrivSqZeroExt.snd_mul, hL x.val x.property, MulOpposite.op_zero, zero_smul, add_zero]
  obtain ⟨s₀, hs₀⟩ := Module.projective_def'.mp (hP P)
  have hs₀' : ∀ p : P, (s₀ p).sum (fun q c => c • (q : M)) = p := by
    intro p
    have := congrArg Subtype.val (LinearMap.congr_fun hs₀ p)
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] using this
  let ι : S → T := fun c => TrivSqZeroExt.inl (c * e)
  have hι0 : ι 0 = 0 := by simp [ι]
  have hιmul : ∀ (t : T) (c : S), t * ι c = ι (t.fst * c) := by
    intro t c
    refine TrivSqZeroExt.ext ?_ ?_
    · change TrivSqZeroExt.fst (t * TrivSqZeroExt.inl (c * e)) =
        TrivSqZeroExt.fst (TrivSqZeroExt.inl (t.fst * c * e) : T)
      rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inl, mul_assoc]
    · change TrivSqZeroExt.snd (t * TrivSqZeroExt.inl (c * e)) =
        TrivSqZeroExt.snd (TrivSqZeroExt.inl (t.fst * c * e) : T)
      rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, smul_zero,
        zero_add, TrivSqZeroExt.snd_inl]
      exact hr c t.snd
  let f : L →ₗ[T] (P →₀ T) :=
    { toFun := fun x => (s₀ (pv x)).mapRange ι hι0
      map_add' := fun x y => by
        have : pv (x + y) = pv x + pv y := Subtype.ext rfl
        rw [this, map_add, Finsupp.mapRange_add]
        intro a b; simp [ι, add_mul]
      map_smul' := fun t x => by
        have : pv (t • x) = t.fst • pv x := Subtype.ext (hpv t x)
        rw [this, map_smul]
        refine Finsupp.ext fun q => ?_
        rw [Finsupp.mapRange_apply, Finsupp.smul_apply, Finsupp.smul_apply,
          Finsupp.mapRange_apply, smul_eq_mul, RingHom.id_apply, smul_eq_mul, hιmul] }
  let g : (P →₀ T) →ₗ[T] L :=
    Finsupp.linearCombination T (fun q : P => (⟨TrivSqZeroExt.inr (q : M), q.property⟩ : L))
  refine Module.Projective.of_split f g (LinearMap.ext fun x => Subtype.ext ?_)
  change ((g ((s₀ (pv x)).mapRange ι hι0) : L) : T) = x.val
  rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
  rw [← hxL x, Finsupp.sum, Submodule.coe_sum]
  conv_rhs => rw [show x.val.snd = ((pv x : P) : M) from rfl, ← hs₀' (pv x), Finsupp.sum]
  rw [TrivSqZeroExt.inr_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  change ι _ * TrivSqZeroExt.inr (q : M) = TrivSqZeroExt.inr (_ • (q : M))
  rw [TrivSqZeroExt.inl_mul_inr, ← hl]

/-- **`l.gl.dim (S ⋉ M) ≤ 2`** when `S` is left hereditary, the left action on `M` factors
through `S e`, `M (S e) = 0`, and every `S`-submodule of `M` is projective
(`globalDimension_le_two_of_ideal_of_surjective` for `S ⋉ M ↠ S`).  This covers triangular rings
`[[A, N], [0, B]]` (`S = A × B`, `e = (1, 0)`) whose `A`-submodules of `N` are projective. -/
theorem globalDimension_tsze_le_two {e : S}
    (hl : ∀ (s : S) (m : M), s • m = (s * e) • m)
    (hr : ∀ (s : S) (m : M), MulOpposite.op (s * e) • m = 0)
    (hP : ∀ P : Submodule S M, Module.Projective S P)
    (hS : ∀ J : Ideal S, Module.Projective S J) :
    globalDimension.{u} (TrivSqZeroExt S M) ≤ 2 :=
  globalDimension_le_two_of_ideal_of_surjective (π := tszeFst)
    (fun s => ⟨TrivSqZeroExt.inl s, rfl⟩)
    (fun L hL => projective_ideal_tsze_of_le hl hr hP L fun _ hx => hL hx) hS

end CornerTSZE


/-! ### Supplying the hypotheses of `globalDimension_tsze_le_two` -/

/-- **A product of two left hereditary rings is left hereditary**: an ideal of `A × B` is
`I₁ × I₂` (`Ideal.ideal_prod_eq`), a retract of `(I₁ →₀ A × B) × (I₂ →₀ A × B)` built from the
dual bases of `I₁` and `I₂`. -/
theorem P_70_left_prod {A B : Type u} [Ring A] [Ring B] (hA : P_70.left A) (hB : P_70.left B) :
    P_70.left (A × B) := by
  classical
  intro J
  set I₁ := J.map (RingHom.fst A B)
  set I₂ := J.map (RingHom.snd A B)
  have hJ : ∀ x : A × B, x ∈ J ↔ x.1 ∈ I₁ ∧ x.2 ∈ I₂ := fun x => by
    rw [← Ideal.mem_prod, ← Ideal.ideal_prod_eq]
  obtain ⟨s₁, hs₁⟩ := Module.projective_def'.mp (hA I₁)
  obtain ⟨s₂, hs₂⟩ := Module.projective_def'.mp (hB I₂)
  have hs₁' : ∀ p : I₁, (s₁ p).sum (fun q c => c * (q : A)) = p := fun p => by
    have := congrArg Subtype.val (LinearMap.congr_fun hs₁ p)
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] using this
  have hs₂' : ∀ p : I₂, (s₂ p).sum (fun q c => c * (q : B)) = p := fun p => by
    have := congrArg Subtype.val (LinearMap.congr_fun hs₂ p)
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] using this
  let c₁ : J → I₁ := fun x => ⟨x.val.1, ((hJ _).1 x.property).1⟩
  let c₂ : J → I₂ := fun x => ⟨x.val.2, ((hJ _).1 x.property).2⟩
  have hF : Module.Projective (A × B) ((I₁ →₀ A × B) × (I₂ →₀ A × B)) := projective_prod
  let f : J →ₗ[A × B] ((I₁ →₀ A × B) × (I₂ →₀ A × B)) :=
    { toFun := fun x => ((s₁ (c₁ x)).mapRange (fun a => ((a, 0) : A × B)) rfl,
        (s₂ (c₂ x)).mapRange (fun b => ((0, b) : A × B)) rfl)
      map_add' := fun x y => by
        rw [show c₁ (x + y) = c₁ x + c₁ y from rfl, show c₂ (x + y) = c₂ x + c₂ y from rfl,
          map_add, map_add, Finsupp.mapRange_add (by intros; simp),
          Finsupp.mapRange_add (by intros; simp)]
        rfl
      map_smul' := fun r x => by
        rw [show c₁ (r • x) = r.1 • c₁ x from rfl, show c₂ (r • x) = r.2 • c₂ x from rfl,
          map_smul, map_smul]
        refine Prod.ext (Finsupp.ext fun i => ?_) (Finsupp.ext fun i => ?_) <;>
          simp [Prod.ext_iff] }
  let g : ((I₁ →₀ A × B) × (I₂ →₀ A × B)) →ₗ[A × B] J :=
    LinearMap.coprod
      (Finsupp.linearCombination (A × B)
        (fun i : I₁ => (⟨((i : A), 0), (hJ _).2 ⟨i.property, I₂.zero_mem⟩⟩ : J)))
      (Finsupp.linearCombination (A × B)
        (fun j : I₂ => (⟨(0, (j : B)), (hJ _).2 ⟨I₁.zero_mem, j.property⟩⟩ : J)))
  refine Module.Projective.of_split f g (LinearMap.ext fun x => Subtype.ext ?_)
  change ((g (f x) : J) : A × B) = x.val
  simp only [g, f, LinearMap.coprod_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Finsupp.linearCombination_apply, Submodule.coe_add]
  rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum_mapRange_index (by simp)]
  refine Prod.ext ?_ ?_
  · conv_rhs => rw [show x.val.1 = ((c₁ x : I₁) : A) from rfl, ← hs₁' (c₁ x)]
    simp [Finsupp.sum, Prod.fst_sum]
  · conv_rhs => rw [show x.val.2 = ((c₂ x : I₂) : B) from rfl, ← hs₂' (c₂ x)]
    simp [Finsupp.sum, Prod.snd_sum]

/-- Submodules of an `(A × B)`-module on which `A × B` acts through `A` are projective, as soon as
the `A`-submodules are free. -/
theorem projective_submodule_prod_of_free {A B M : Type u} [Ring A] [Ring B] [AddCommGroup M]
    [Module (A × B) M] [Module A M] (hcompat : ∀ (p : A × B) (m : M), p • m = p.1 • m)
    (hfree : ∀ P' : Submodule A M, Module.Free A P') (P : Submodule (A × B) M) :
    Module.Projective (A × B) P := by
  classical
  let P' : Submodule A M :=
    { carrier := P
      add_mem' := P.add_mem
      zero_mem' := P.zero_mem
      smul_mem' := fun a m hm => by
        have := P.smul_mem ((a, 0) : A × B) hm
        rwa [hcompat] at this }
  let b := Module.Free.chooseBasis A P'
  let toP' : P → P' := fun p => ⟨p.val, p.property⟩
  let s₁ : P →ₗ[A × B] (Module.Free.ChooseBasisIndex A P' →₀ A × B) :=
    { toFun := fun p => (b.repr (toP' p)).mapRange (fun a => ((a, 0) : A × B)) rfl
      map_add' := fun p q => by
        rw [show toP' (p + q) = toP' p + toP' q from rfl, map_add, Finsupp.mapRange_add]
        intro x y; simp
      map_smul' := fun r p => by
        have : toP' (r • p) = r.1 • toP' p := Subtype.ext (hcompat r p.val)
        rw [this, map_smul]
        refine Finsupp.ext fun i => ?_
        simp [Prod.ext_iff] }
  let lc : (Module.Free.ChooseBasisIndex A P' →₀ A × B) →ₗ[A × B] P :=
    Finsupp.linearCombination (A × B) (fun i => (⟨(b i : M), (b i).property⟩ : P))
  refine Module.Projective.of_split s₁ lc (LinearMap.ext fun p => Subtype.ext ?_)
  change ((lc ((b.repr (toP' p)).mapRange (fun a => ((a, 0) : A × B)) rfl) : P) : M) = p.val
  rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
  have hrepr := congrArg Subtype.val (b.linearCombination_repr (toP' p))
  rw [Finsupp.linearCombination_apply] at hrepr
  rw [Finsupp.sum, Submodule.coe_sum]
  conv_rhs => rw [show p.val = ((toP' p : P') : M) from rfl, ← hrepr, Finsupp.sum,
    Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_smul, hcompat]; rfl

/-- **`¬` left Rickart gives a non-projective left ideal**, hence `gl.dim ≥ 2`
(`T_59`, `T_58`). -/
theorem two_le_globalDimension_of_not_P_72_left {R : Type u} [Ring R] (h : ¬ P_72.left R) :
    (2 : WithBot ℕ∞) ≤ globalDimension.{u} R := by
  have h70 : ¬ P_70.left R := fun h70 => h (T_59 (T_58 h70))
  dsimp [P_70, RingProperty.left] at h70
  simp only [not_forall] at h70
  obtain ⟨I, hI⟩ := h70
  exact two_le_globalDimension_of_not_projective_ideal R hI


/-! ### Countable semihereditary rings have `gl.dim ≤ 2` -/

/-- **Over a countable left semihereditary ring every left ideal has `pd ≤ 1`**: it is the union
of the chain of its finitely generated (hence projective) subideals `⟨g₀, …, gₙ⟩`
(Auslander's filtration proposition, `hasProjectiveDimensionLT_two_of_wellOrderedFiltration_of_projective`). -/
theorem hasProjectiveDimensionLT_two_ideal_of_countable_of_P_71_left {R : Type} [Ring R]
    [Countable R] (h : P_71.left R) (I : Ideal R) :
    HasProjectiveDimensionLT (ModuleCat.of R I) 2 := by
  classical
  obtain ⟨gen, hgen⟩ := exists_surjective_nat (I : Type)
  have hfg : ∀ s : Set ℕ, s.Finite →
      Module.Projective R (Submodule.span R (gen '' s) : Submodule R I) := by
    intro s hs
    set N : Submodule R I := Submodule.span R (gen '' s)
    have hNfg : N.FG := ⟨(hs.image gen).toFinset, by simp [N]⟩
    have := h (N.map I.subtype) (hNfg.map _)
    exact projective_of_linearEquiv (R := R)
      (Submodule.equivMapOfInjective I.subtype I.injective_subtype N).symm
  refine hasProjectiveDimensionLT_two_of_wellOrderedFiltration_of_projective (M := I) ⊥ gen
    ?_ projective_bot (fun j => ?_) (fun j => ?_)
  · rw [bot_sup_eq, hgen.range_eq, Submodule.span_univ]
  · unfold filtrationLE; rw [bot_sup_eq]; exact hfg _ (Set.finite_Iic j)
  · unfold filtrationLT; rw [bot_sup_eq]; exact hfg _ (Set.finite_Iio j)


/-! ### Chain-ring localizations (Osofsky) -/

/-- **Weak global dimension `∞` is inherited from a localization** (`weakGlobalDim_localization_le`). -/
theorem weakGlobalDim_eq_top_of_localization {R : Type u} [CommRing R] (S : Submonoid R)
    (h : weakGlobalDim (Localization S) = ⊤) : weakGlobalDim R = ⊤ := by
  by_contra hne
  obtain ⟨n, hn⟩ := exists_natCast_ge_of_ne_top hne
  have := weakGlobalDim_localization_le S hn
  rw [h] at this
  exact absurd this (not_le.mpr (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top n)))

/-- **A ring isomorphic to a uniserial non-domain has weak global dimension `∞`** (Osofsky–Jensen,
`OsofskyChain.weakGlobalDim_eq_top`). -/
theorem weakGlobalDim_eq_top_of_ringEquiv_uniserial {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (huni : Torch.IsUniserial B) [Nontrivial B] (hB : ¬ IsDomain B) :
    weakGlobalDim A = ⊤ := by
  have hA : Torch.IsUniserial A := DartLean.Torch.IsUniserial.of_ringEquiv' e.symm huni
  have : PreValuationRing A := PreValuationRing.iff_ideal_total.mpr ⟨fun I J => hA I J⟩
  have : Nontrivial A := e.symm.injective.nontrivial
  exact OsofskyChain.weakGlobalDim_eq_top A fun h => hB (e.isDomain_iff.mp h)


/-- `weakGlobalDim_eq_top_of_ringEquiv_uniserial` for a ring `A` that is a localization of `R`:
then `weakGlobalDim R = ⊤`. -/
theorem weakGlobalDim_eq_top_of_isLocalization_uniserial {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (S : Submonoid R) [IsLocalization S A] (huni : Torch.IsUniserial A)
    [Nontrivial A] (hA : ¬ IsDomain A) : weakGlobalDim R = ⊤ :=
  weakGlobalDim_eq_top_of_localization S
    (weakGlobalDim_eq_top_of_ringEquiv_uniserial
      (IsLocalization.algEquiv S (Localization S) A).toRingEquiv huni hA)

/-- A localization `A` of `R₁` at `S` is also a localization of `R₁ × R₂` (through the first
projection) at `{(a, b) | a ∈ S}`. -/
theorem isLocalization_prod_fst {R₁ R₂ A : Type u} [CommRing R₁] [CommRing R₂] [CommRing A]
    [Algebra R₁ A] (S : Submonoid R₁) [IsLocalization S A] :
    letI : Algebra (R₁ × R₂) A := ((algebraMap R₁ A).comp (RingHom.fst R₁ R₂)).toAlgebra
    IsLocalization (S.comap (RingHom.fst R₁ R₂)) A := by
  let : Algebra (R₁ × R₂) A := ((algebraMap R₁ A).comp (RingHom.fst R₁ R₂)).toAlgebra
  have hmap : ∀ x : R₁ × R₂, algebraMap (R₁ × R₂) A x = algebraMap R₁ A x.1 := fun _ => rfl
  rw [isLocalization_iff]
  refine ⟨fun s => ?_, fun z => ?_, fun {x y} h => ?_⟩
  · rw [hmap]; exact IsLocalization.map_units A ⟨s.val.1, s.property⟩
  · obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj S z
    refine ⟨⟨(x, 0), ⟨(s.val, 1), s.property⟩⟩, ?_⟩
    rw [hmap, hmap]; exact hxs
  · rw [hmap, hmap] at h
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists S A).mp h
    refine ⟨⟨(c.val, 0), c.property⟩, Prod.ext ?_ ?_⟩
    · exact hc
    · simp


/-! ### Osofsky's "Case A" over an arbitrary commutative ring -/

section AnnPair

open BadRelation

variable {R : Type u} [CommRing R]

/-- In `R ⧸ J`, the submodule `I • ⊤` is the image of `I`. -/
theorem mem_smul_top_quotient {I J : Ideal R} {x : R ⧸ J} (hx : x ∈ I • (⊤ : Submodule R (R ⧸ J))) :
    ∃ i ∈ I, Submodule.Quotient.mk i = x := by
  refine Submodule.smul_induction_on (p := fun x => ∃ i ∈ I, Submodule.Quotient.mk i = x) hx
    (fun r hr y _ => ?_) (fun x y hx hy => ?_)
  · obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective J y
    exact ⟨r * y', I.mul_mem_right y' hr, by rw [← Submodule.Quotient.mk_smul, smul_eq_mul]⟩
  · obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := hy
    exact ⟨i + j, I.add_mem hi hj, by rw [Submodule.Quotient.mk_add]⟩

/-- The class of modules `R ⧸ a R` for an "annihilator pair" `ann a = b R`, `ann b = a R`,
`aR + bR ≠ R`. -/
def AnnPairClass (M : ModuleCat.{u} R) : Prop :=
  ∃ a b : R, ann a = Ideal.span {b} ∧ ann b = Ideal.span {a} ∧
    Ideal.span {a} ⊔ Ideal.span {b} ≠ ⊤ ∧ Nonempty (M ≃ₗ[R] R ⧸ Ideal.span {a})

theorem AnnPairClass.bad {M : ModuleCat.{u} R} (h : AnnPairClass M) : HasBadRelation R M := by
  obtain ⟨a, b, hab, -, hne, ⟨e⟩⟩ := h
  refine HasBadRelation.of_linearEquiv ?_ e.symm
  refine ⟨a, Submodule.Quotient.mk 1, ?_, fun hmem ↦ hne ?_⟩
  · rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton_self a)
  · obtain ⟨i, hi, hi1⟩ := mem_smul_top_quotient hmem
    rw [Submodule.Quotient.eq] at hi1
    rw [hab] at hi
    rw [Ideal.eq_top_iff_one]
    have : (1 : R) = (1 - i) + i := by ring
    rw [this]
    exact Submodule.add_mem_sup (by simpa [neg_sub] using (Ideal.span {a}).neg_mem hi1) hi

theorem AnnPairClass.step {M : ModuleCat.{u} R} (h : AnnPairClass M) :
    ∃ (K F : ModuleCat.{u} R) (_ : Module.Flat R F) (i : K →ₗ[R] F) (p : F →ₗ[R] M),
      Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p ∧ AnnPairClass K := by
  obtain ⟨a, b, hab, hba, hne, ⟨e⟩⟩ := h
  let f := LinearMap.toSpanSingleton R R a
  have hker : LinearMap.ker f = Ideal.span {b} := by
    ext r
    rw [LinearMap.mem_ker, ← hab, mem_ann]
    simp [f]
  let i := (Ideal.span {b}).liftQ f hker.ge
  refine ⟨ModuleCat.of R (R ⧸ Ideal.span {b}), ModuleCat.of R R,
    inferInstanceAs (Module.Flat R R), i, e.symm.toLinearMap ∘ₗ (Ideal.span {a}).mkQ, ?_, ?_, ?_,
    ⟨b, a, hba, hab, by rwa [sup_comm], ⟨LinearEquiv.refl _ _⟩⟩⟩
  · exact LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hker.le)
  · intro y
    change e.symm (Submodule.Quotient.mk y) = 0 ↔ y ∈ Set.range i
    rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨Submodule.Quotient.mk c, (Submodule.liftQ_apply _ _ _).trans (by simp [f])⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨c, ((Submodule.liftQ_apply _ _ _).trans (by simp [f])).symm⟩
  · exact e.symm.surjective.comp (Submodule.mkQ_surjective _)

/-- **Osofsky's Case A, for any commutative ring**: if `ann a = b R`, `ann b = a R` and
`aR + bR ≠ R`, then `R ⧸ aR` and `R ⧸ bR` are each other's syzygies and carry the bad relation
`a · 1 = 0`, so `weakGlobalDim R = ⊤` (`BadRelation.BadChain`). -/
theorem weakGlobalDim_eq_top_of_ann_pair {a b : R} (hab : ann a = Ideal.span {b})
    (hba : ann b = Ideal.span {a}) (hne : Ideal.span {a} ⊔ Ideal.span {b} ≠ ⊤) :
    weakGlobalDim R = ⊤ := by
  have hP : BadChain R R AnnPairClass :=
    ⟨fun x ↦ ⟨x, 1, by simp, by simp⟩, fun _ h ↦ h.bad, fun _ h ↦ h.step⟩
  exact hP.weakGlobalDim_eq_top (M := ModuleCat.of R (R ⧸ Ideal.span {a}))
    ⟨a, b, hab, hba, hne, ⟨LinearEquiv.refl _ _⟩⟩

end AnnPair

end GlobalDimNonReduced

end DartLean
