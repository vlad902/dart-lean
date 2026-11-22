module

public import DartLean.Slop.QuasiFrobenius.MininjectiveKaschSocle
public import DartLean.Slop.QuasiFrobenius.CogeneratorFiniteSimple
public import DartLean.Slop.Injectivity.FIInjective
public import DartLean.Slop.Socle.ModuleSocle
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_107.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100611` — left Kasch ∧ left simple-injective ∧ f.g. left socle ⟹ f.g. right socle

The conclusion `3:99` alone would be weaker; the semilocal conclusion is a strengthening (with it
the `3:99` half is already derivable by the base from `2:81 ∧ 2:107 ∧ 0:24`).

**Proof.**  Let `S = soc(_R R)`, a two-sided ideal, finitely generated and semisimple as a left
module, and let `E = End(_R S)`.

1. *Right multiplications fill `E`.*  Every left-linear `f : S → S` is `s ↦ s c`: decompose the
   image of `f` into simple pieces (induction over the Artinian lattice of submodules of `S`);
   each piece is a map with simple image, hence right multiplication by left simple-injectivity.
   So `ρ : R → Eᵐᵒᵖ`, `c ↦ (· c)`, is a surjective ring map with kernel `r(S)`, and
   `R ⧸ r(S) ≅ Eᵐᵒᵖ` is semisimple Artinian (Wedderburn–Artin).
2. *`r(S) ⊆ J`* — a pigeonhole on the (finitely many, `S` being f.g. and `R` left Kasch)
   isomorphism classes of simple left modules.  For a minimal left ideal `V` pick `c₀` with
   `0 ≠ S c₀ ⊆ V` (the projection of `S` onto `V`) and let
   `m_V = {a | S a c₀ = 0}` (the annihilator of `· c₀` in the simple left `R`-module
   `Hom(S, V)`, on which `c` acts by precomposition with `· c`).  Step 1 makes `m_V` a maximal left
   ideal, and `R ⧸ m_V ≅ R ⧸ m_{V'}` forces `V ≅ V'`.  So `[V] ↦ [R ⧸ m_V]` is an injective, hence
   bijective, self-map of the finite set of classes; every simple module is then some `R ⧸ m_V`,
   which `r(S)` annihilates.
3. Hence `R ⧸ J` is a quotient of `R ⧸ r(S)`: `R` is semilocal.  For a semilocal, left
   mininjective, left Kasch ring, `r(J)` lies in a finite sum of minimal right ideals (Nicholson–
   Yousif, *Quasi-Frobenius Rings*, Prop. 5.50, `MinInjKasch.exists_finset_rightAnn_jacobson`), and
   the right socle lies in `S ⊆ r(J)` (every minimal right ideal `xR` contains the Kasch element
   `k = xc` of a maximal left ideal over `l(x)`, so `x ∈ kR ⊆ S`).  So the right socle is that
   finite sum.

With semilocality in hand this is Nicholson–Yousif, Theorem 6.15(1), mirrored (`R` left
simple-injective and left Kasch: semilocal ⟺ right finite dimensional, and then `S_r = S_l` is f.g.
on both sides); the new step is that a finitely generated left socle already forces semilocality.
An argument through "`Rk ⊆ kR` for every minimal left ideal `Rk`" is wrong (`M₂(F)`,
`k = E₁₁`), so this proof does not use it.  No citation covers the whole rule.
-/

namespace KaschSISocle

open MulOpposite IdealHomExtension

variable {R : Type u} [Ring R]

/-! ### Right multiplication on the socle -/

/-- Right multiplication by `c`, as a left-linear endomorphism of the (two-sided) left socle. -/
def rmul (c : R) : Ring.socle R →ₗ[R] Ring.socle R where
  toFun s := ⟨(s : R) * c, Ideal.mul_mem_right c _ s.property⟩
  map_add' _ _ := Subtype.ext (add_mul _ _ _)
  map_smul' _ _ := Subtype.ext (mul_assoc _ _ _)

@[simp] theorem coe_rmul (c : R) (s : Ring.socle R) : (rmul c s : R) = (s : R) * c := rfl

theorem extends_add {T : Ideal R} {f g : T →ₗ[R] R} (hf : Extends f) (hg : Extends g) :
    Extends (f + g) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  exact ⟨F + G, fun x hx => by simp [hF x hx, hG x hx]⟩

theorem extends_zero {T : Ideal R} : Extends (0 : T →ₗ[R] R) := ⟨0, fun _ _ => rfl⟩

/-- **Maps into the socle extend.**  In a left simple-injective ring whose socle is Artinian, every
left-linear map from a left ideal into the socle is right multiplication: split its image off one
simple summand at a time. -/
theorem extends_of_range_le (h107 : P_107.left R) [IsArtinian R (Ring.socle R)]
    (N : Submodule R (Ring.socle R)) :
    ∀ {T : Ideal R} (g : T →ₗ[R] Ring.socle R), LinearMap.range g ≤ N →
      Extends ((Ring.socle R).subtype ∘ₗ g) := by
  induction N using WellFoundedLT.induction with
  | _ N ih => ?_
  intro T g hg
  rcases eq_bot_or_exists_atom_le N with hN | ⟨W, hW, hWN⟩
  · have hg0 : g = 0 := by
      ext x
      have := hg ⟨x, rfl⟩
      rw [hN, Submodule.mem_bot] at this
      simp [this]
    rw [hg0, LinearMap.comp_zero]
    exact extends_zero
  · obtain ⟨Wc, hWc⟩ := exists_isCompl W
    set p := W.projection Wc hWc with hp
    set g₁ : T →ₗ[R] Ring.socle R := p ∘ₗ g with hg₁
    have hsplit : (Ring.socle R).subtype ∘ₗ g =
        (Ring.socle R).subtype ∘ₗ g₁ + (Ring.socle R).subtype ∘ₗ (g - g₁) := by
      rw [← LinearMap.comp_add]; congr 1; abel
    rw [hsplit]
    refine extends_add ?_ ?_
    · -- the piece with image in the simple module `W`
      have hWs : IsSimpleModule R W := isSimpleModule_iff_isAtom.mpr hW
      set W' : Ideal R := W.map (Ring.socle R).subtype with hW'
      have hW's : IsSimpleModule R W' :=
        IsSimpleModule.congr
          (Submodule.equivMapOfInjective _ (Submodule.subtype_injective _) W).symm
      have hle : LinearMap.range ((Ring.socle R).subtype ∘ₗ g₁) ≤ W' := by
        rintro _ ⟨x, rfl⟩
        exact ⟨g₁ x, by simp [hg₁, hp], rfl⟩
      rcases (isSimpleModule_iff_isAtom.mp hW's).le_iff.mp hle with h0 | h1
      · rw [LinearMap.range_eq_bot.mp h0]
        exact extends_zero
      · exact h107 _ _ (by rw [h1]; exact hW's)
    · -- the rest has image in `N ⊓ Wc < N`
      have hlt : N ⊓ Wc < N := by
        refine lt_of_le_of_ne inf_le_left fun h => hW.1 ?_
        have : W ≤ Wc := hWN.trans (h ▸ inf_le_right)
        exact eq_bot_iff.mpr (hWc.inf_eq_bot ▸ le_inf le_rfl this)
      refine ih _ hlt (g - g₁) ?_
      rintro _ ⟨x, rfl⟩
      refine ⟨?_, ?_⟩
      · have h1 : g x ∈ N := hg ⟨x, rfl⟩
        have h2 : p (g x) ∈ N := hWN (by simp [hp])
        simpa [hg₁] using N.sub_mem h1 h2
      · simpa [hg₁, hp] using Submodule.sub_projection_mem hWc (g x)

theorem exists_eq_rmul (h107 : P_107.left R) [IsArtinian R (Ring.socle R)]
    (f : Ring.socle R →ₗ[R] Ring.socle R) : ∃ c : R, f = rmul c := by
  have h := extends_of_range_le h107 ⊤ (T := Ring.socle R) f le_top
  obtain ⟨c, hc⟩ := (FIInjective.extends_iff_exists_mul _).mp h
  exact ⟨c, LinearMap.ext fun s => Subtype.ext (hc s s.property)⟩

/-! ### Lifting through a surjection out of a semisimple module -/

theorem exists_lift {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [IsSemisimpleModule R M] (ψ φ : M →ₗ[R] N) (hψ : Function.Surjective ψ) :
    ∃ e : M →ₗ[R] M, (∀ x, ψ (e x) = φ x) ∧ ∀ x, φ x = 0 → e x = 0 := by
  obtain ⟨C, hC⟩ := exists_isCompl (LinearMap.ker ψ)
  have hbij : Function.Bijective (ψ ∘ₗ C.subtype) := by
    constructor
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      have hx' : (x : M) ∈ LinearMap.ker ψ ⊓ C := ⟨hx, x.property⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot] at hx'
      exact (Submodule.mem_bot R).mpr (Subtype.ext hx')
    · intro y
      obtain ⟨z, rfl⟩ := hψ y
      have hz : z ∈ LinearMap.ker ψ ⊔ C := by rw [hC.sup_eq_top]; trivial
      obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.mp hz
      exact ⟨⟨c, hc⟩, by simp [LinearMap.mem_ker.mp hk]⟩
  let g := LinearEquiv.ofBijective _ hbij
  refine ⟨C.subtype ∘ₗ g.symm.toLinearMap ∘ₗ φ, fun x => ?_, fun x hx => by simp [hx]⟩
  change (ψ ∘ₗ C.subtype) (g.symm (φ x)) = φ x
  exact g.apply_symm_apply (φ x)

/-! ### The maximal left ideals `m_V` -/

/-- `{a | S a c₀ = 0}` as a left ideal. -/
def annI (c₀ : R) : Ideal R where
  carrier := {a | ∀ s ∈ Ring.socle R, s * a * c₀ = 0}
  add_mem' {a b} ha hb s hs := by rw [mul_add, add_mul, ha s hs, hb s hs, add_zero]
  zero_mem' s _ := by simp
  smul_mem' r a ha s hs := by
    rw [smul_eq_mul, ← mul_assoc]
    exact ha _ (Ideal.mul_mem_right r _ hs)

theorem mem_annI {c₀ a : R} : a ∈ annI c₀ ↔ ∀ s ∈ Ring.socle R, s * a * c₀ = 0 := Iff.rfl

/-- The map `S → V`, `s ↦ s a c₀`. -/
def toV {V : Ideal R} {c₀ : R} (hV : ∀ s ∈ Ring.socle R, s * c₀ ∈ V) (a : R) :
    Ring.socle R →ₗ[R] V where
  toFun s := ⟨(s : R) * a * c₀, by
    rw [mul_assoc]
    have := hV _ (Ideal.mul_mem_right a _ s.property)
    rwa [mul_assoc] at this⟩
  map_add' s t := Subtype.ext (by simp [add_mul])
  map_smul' r s := Subtype.ext (by simp [mul_assoc])

@[simp] theorem coe_toV {V : Ideal R} {c₀ : R} (hV : ∀ s ∈ Ring.socle R, s * c₀ ∈ V) (a : R)
    (s : Ring.socle R) : (toV hV a s : R) = (s : R) * a * c₀ := rfl

theorem toV_surjective {V : Ideal R} (hVa : IsAtom V) {c₀ : R}
    (hV : ∀ s ∈ Ring.socle R, s * c₀ ∈ V) {a : R} (ha : a ∉ annI c₀) :
    Function.Surjective (toV hV a) := by
  have hVs : IsSimpleModule R V := isSimpleModule_iff_isAtom.mpr hVa
  rw [← LinearMap.range_eq_top]
  refine (eq_bot_or_eq_top (LinearMap.range (toV hV a))).resolve_left fun h => ha fun s hs => ?_
  have : toV hV a ⟨s, hs⟩ ∈ LinearMap.range (toV hV a) := ⟨_, rfl⟩
  rw [h, Submodule.mem_bot] at this
  simpa using congrArg Subtype.val this

theorem isMaximal_annI [IsArtinian R (Ring.socle R)] (h107 : P_107.left R) {V : Ideal R}
    (hVa : IsAtom V) {c₀ : R}
    (hV : ∀ s ∈ Ring.socle R, s * c₀ ∈ V) (hne : (1 : R) ∉ annI c₀) : (annI c₀).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨hne, fun I a hle ha haI => ?_⟩
  obtain ⟨e, he, -⟩ := exists_lift (toV hV a) (toV hV 1) (toV_surjective hVa hV ha)
  obtain ⟨b, rfl⟩ := exists_eq_rmul h107 e
  have hmem : 1 - b * a ∈ annI c₀ := fun s hs => by
    have := congrArg Subtype.val (he ⟨s, hs⟩)
    simp only [coe_toV, coe_rmul, mul_one] at this
    rw [mul_sub, sub_mul, mul_one, ← mul_assoc, this, sub_self]
  have := I.add_mem (hle hmem) (I.mul_mem_left b haI)
  simpa using this

/-- **`R ⧸ m_V ≅ R ⧸ m_{V'}` forces `V ≅ V'`.** -/
theorem nonempty_equiv_of_equiv [IsArtinian R (Ring.socle R)] (h107 : P_107.left R)
    {V V' : Ideal R} (hVa : IsAtom V)
    (hV'a : IsAtom V') {c₀ c₀' : R} (hV : ∀ s ∈ Ring.socle R, s * c₀ ∈ V)
    (hV' : ∀ s ∈ Ring.socle R, s * c₀' ∈ V') (hne : (1 : R) ∉ annI c₀)
    (e : (R ⧸ annI c₀) ≃ₗ[R] (R ⧸ annI c₀')) : Nonempty (V ≃ₗ[R] V') := by
  have hVs : IsSimpleModule R V := isSimpleModule_iff_isAtom.mpr hVa
  have hV's : IsSimpleModule R V' := isSimpleModule_iff_isAtom.mpr hV'a
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (e (Submodule.Quotient.mk 1))
  have hmy : ∀ a ∈ annI c₀, a * y ∈ annI c₀' := by
    intro a ha
    have h1 : e (Submodule.Quotient.mk a) = 0 := by
      rw [(Submodule.Quotient.mk_eq_zero _).mpr ha, map_zero]
    have h2 : (Submodule.Quotient.mk a : R ⧸ annI c₀) = a • Submodule.Quotient.mk 1 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [h2, map_smul, ← hy, ← Submodule.Quotient.mk_smul, smul_eq_mul] at h1
    exact (Submodule.Quotient.mk_eq_zero _).mp h1
  have hyn : y ∉ annI c₀' := by
    intro hyc
    apply hne
    have h1 : e (Submodule.Quotient.mk 1) = 0 := by
      rw [← hy]; exact (Submodule.Quotient.mk_eq_zero _).mpr hyc
    rw [LinearEquiv.map_eq_zero_iff] at h1
    exact (Submodule.Quotient.mk_eq_zero _).mp h1
  obtain ⟨e', he', he'0⟩ := exists_lift (toV hV 1) (toV hV 1) (toV_surjective hVa hV hne)
  obtain ⟨b, rfl⟩ := exists_eq_rmul h107 e'
  have h1b : 1 - b ∈ annI c₀ := fun s hs => by
    have := congrArg Subtype.val (he' ⟨s, hs⟩)
    simp only [coe_toV, coe_rmul, mul_one] at this
    rw [mul_sub, mul_one, sub_mul, this, sub_self]
  have hby : ∀ s ∈ Ring.socle R, s * y * c₀' = s * (b * y) * c₀' := by
    intro s hs
    have := hmy _ h1b s hs
    rw [sub_mul, one_mul, mul_sub, sub_mul, sub_eq_zero] at this
    exact this
  -- the map `S → V'`, `s ↦ s b y c₀'`, kills the kernel of `S → V`
  set φ := toV hV 1 with hφ
  set χ := toV hV' (b * y) with hχ
  have hker : LinearMap.ker φ ≤ LinearMap.ker χ := by
    intro s hs
    have h0 : rmul b s = 0 := he'0 s (LinearMap.mem_ker.mp hs)
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    have h0' := congrArg Subtype.val h0
    simp only [coe_rmul, ZeroMemClass.coe_zero] at h0'
    simp [hχ, ← mul_assoc, h0']
  let θ : V →ₗ[R] V' := (LinearMap.ker φ).liftQ χ hker ∘ₗ
    (φ.quotKerEquivOfSurjective (toV_surjective hVa hV hne)).symm.toLinearMap
  have hθ : θ ≠ 0 := by
    obtain ⟨s, hs, hsy⟩ : ∃ s ∈ Ring.socle R, s * y * c₀' ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hyn hcon
    intro h0
    have hval : θ (φ ⟨s, hs⟩) = χ ⟨s, hs⟩ := by
      simp [θ, LinearMap.quotKerEquivOfSurjective_symm_apply]
    rw [h0, LinearMap.zero_apply] at hval
    apply hsy
    rw [hby s hs]
    simpa [hχ] using congrArg Subtype.val hval.symm
  exact ⟨LinearEquiv.ofBijective θ (LinearMap.bijective_of_ne_zero hθ)⟩

/-- Every minimal left ideal `V` admits `c₀` with `0 ≠ S c₀ ⊆ V` (the projection onto `V`). -/
theorem exists_c₀ [IsArtinian R (Ring.socle R)] (h107 : P_107.left R) {V : Ideal R}
    (hVa : IsAtom V) :
    ∃ c₀ : R, (∀ s ∈ Ring.socle R, s * c₀ ∈ V) ∧ (1 : R) ∉ annI c₀ := by
  have hVS : V ≤ Ring.socle R := TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hVa)
  set V' : Submodule R (Ring.socle R) := Submodule.comap (Ring.socle R).subtype V
  obtain ⟨Wc, hWc⟩ := exists_isCompl V'
  obtain ⟨c₀, hc₀⟩ := exists_eq_rmul h107 (V'.projection Wc hWc)
  have happ : ∀ s : Ring.socle R, (s : R) * c₀ = (V'.projection Wc hWc s : R) := fun s => by
    rw [hc₀]; rfl
  refine ⟨c₀, fun s hs => ?_, fun h1 => ?_⟩
  · have := happ ⟨s, hs⟩
    rw [this]
    exact Submodule.projection_apply_mem hWc _
  · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff V).mp hVa.1
    have hvV' : (⟨v, hVS hv⟩ : Ring.socle R) ∈ V' := hv
    have h2 := happ ⟨v, hVS hv⟩
    rw [Submodule.projection_apply_of_mem_left hWc hvV'] at h2
    have h3 := h1 v (hVS hv)
    rw [mul_one, h2] at h3
    exact hv0 h3

/-! ### Finitely many simple classes -/

/-- **A left Kasch ring with finitely generated left socle has finitely many simple classes**
(each class is realized by a minimal left ideal; these are independent in the Noetherian
socle).  This is the proof of `CogenFinite.finite_simpleClass_of_p81_of_p103`, which only uses
the finite generation half of `P_103`. -/
theorem finite_simpleClass (hk : P_81.left R) (h99 : P_99.left R) :
    Finite (SimpleClass R) := by
  classical
  choose I hIs hIc using CSKasch.exists_ideal_of_class hk
  have : Module.Finite R (Ring.socle R) := Module.Finite.iff_fg.mpr h99
  have : IsNoetherian R (Ring.socle R) := inferInstance
  have hle : ∀ c, I c ≤ Ring.socle R := fun c => TauCeti.le_socle (hIs c)
  let J : SimpleClass R → Submodule R (Ring.socle R) := fun c =>
    Submodule.comap (Ring.socle R).subtype (I c)
  have hJe : ∀ c, Nonempty (J c ≃ₗ[R] I c) := fun c =>
    ⟨Submodule.comapSubtypeEquivOfLe (hle c)⟩
  have hJs : ∀ c, IsSimpleModule R (J c) := fun c =>
    have := hIs c
    IsSimpleModule.congr (hJe c).some
  have hJc : ∀ c, CSKasch.IsOfClass c (J c) := fun c => (hIc c).of_equiv (hJe c).some
  have hind : iSupIndep J := by
    intro c
    have hat := (isSimpleModule_iff_isAtom.mp (hJs c))
    rcases hat.le_iff.mp (inf_le_left : J c ⊓ ⨆ d, ⨆ (_ : d ≠ c), J d ≤ J c) with h | h
    · exact disjoint_iff.mpr h
    · exfalso
      have hsub : J c ≤ sSup {N | ∃ d, d ≠ c ∧ N = J d} := by
        rw [← h]
        refine inf_le_right.trans (iSup_le fun d => iSup_le fun hd => le_sSup ⟨d, hd, rfl⟩)
      have := hJs c
      have : ∀ N : {N | ∃ d, d ≠ c ∧ N = J d},
          IsSimpleModule R (N : Submodule R (Ring.socle R)) := by
        rintro ⟨N, d, -, rfl⟩
        exact hJs d
      obtain ⟨N, ⟨d, hd, rfl⟩, ⟨e⟩⟩ := Submodule.linearEquiv_of_le_sSup (J c) _ hsub
      exact hd ((hJc c).unique ((hJc d).of_equiv e)).symm
  have hfin := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  have huniv : {c | J c ≠ ⊥} = Set.univ :=
    Set.eq_univ_of_forall fun c => (isSimpleModule_iff_isAtom.mp (hJs c)).1
  rw [huniv] at hfin
  exact Set.finite_univ_iff.mp hfin

/-! ### `r(S) ⊆ J` -/

/-- **The pigeonhole**: in a left Kasch, left simple-injective ring with finitely generated left
socle `S`, every element `x` with `S x = 0` lies in the Jacobson radical. -/
theorem mem_jacobson_of_socle_mul_eq_zero (hk : P_81.left R) (h107 : P_107.left R)
    (h99 : P_99.left R) {x : R} (hx : ∀ s ∈ Ring.socle R, s * x = 0) :
    x ∈ Ring.jacobson R := by
  classical
  have hfin := finite_simpleClass hk h99
  have : Module.Finite R (Ring.socle R) := Module.Finite.iff_fg.mpr h99
  choose I hIs hIc using CSKasch.exists_ideal_of_class hk
  have hIa : ∀ c, IsAtom (I c) := fun c => isSimpleModule_iff_isAtom.mp (hIs c)
  choose c₀ hc₀V hc₀1 using fun c => exists_c₀ h107 (hIa c)
  have hmax : ∀ c, (annI (c₀ c)).IsMaximal := fun c =>
    isMaximal_annI h107 (hIa c) (hc₀V c) (hc₀1 c)
  let Φ : SimpleClass R → SimpleClass R := fun c => SimpleClass.mk (annI (c₀ c)) (hmax c)
  have hΦ : Function.Injective Φ := by
    intro c d hcd
    obtain ⟨e⟩ := SimpleClass.mk_eq_mk.mp hcd
    obtain ⟨f⟩ := nonempty_equiv_of_equiv h107 (hIa c) (hIa d) (hc₀V c) (hc₀V d) (hc₀1 c) e
    exact (hIc c).unique ((hIc d).of_equiv f)
  have hΦs : Function.Surjective Φ := Finite.injective_iff_surjective.mp hΦ
  rw [Ring.jacobson, Module.jacobson, Submodule.mem_sInf]
  intro m hm
  have hm' : Ideal.IsMaximal (m : Ideal R) := ⟨hm⟩
  obtain ⟨d, hd⟩ := hΦs (SimpleClass.mk m hm')
  obtain ⟨e⟩ := SimpleClass.mk_eq_mk.mp hd
  have hcore : ∀ r, x * r ∈ annI (c₀ d) := fun r s hs => by
    rw [← mul_assoc, hx s hs, zero_mul, zero_mul]
  have := (CogenFinite.forall_mul_mem_iff_of_equiv e x).mp hcore 1
  simpa using this

/-! ### Semilocality -/

/-- Right multiplication as a ring map `R → End(_R S)ᵐᵒᵖ`. -/
def ρ : R →+* (Module.End R (Ring.socle R))ᵐᵒᵖ where
  toFun c := op (rmul c)
  map_one' := by
    congr 1
    ext s
    simp
  map_mul' a b := by
    rw [← op_mul]
    congr 1
    ext s
    simp [mul_assoc]
  map_zero' := by
    congr 1
    ext s
    simp
  map_add' a b := by
    rw [← op_add]
    congr 1
    ext s
    simp [mul_add]

theorem P_24_of (hk : P_81.left R) (h107 : P_107.left R) (h99 : P_99.left R) :
    P_24 R := by
  have : Module.Finite R (Ring.socle R) := Module.Finite.iff_fg.mpr h99
  have hsurj : Function.Surjective (ρ (R := R)) := by
    intro f
    obtain ⟨c, hc⟩ := exists_eq_rmul h107 f.unop
    exact ⟨c, by rw [← op_unop f, hc]; rfl⟩
  have : IsSemisimpleRing (Module.End R (Ring.socle R)) := IsSemisimpleRing.moduleEnd R _
  have hart : IsArtinianRing (R ⧸ RingHom.ker (ρ (R := R))) :=
    (RingHom.quotientKerEquivOfSurjective hsurj).symm.isArtinianRing
  have hle : RingHom.ker (ρ (R := R)) ≤ Ring.jacobson R := by
    intro x hx
    refine mem_jacobson_of_socle_mul_eq_zero hk h107 h99 fun s hs => ?_
    have h0 : rmul x = 0 := op_injective (RingHom.mem_ker.mp hx)
    simpa using congrArg Subtype.val (LinearMap.congr_fun h0 ⟨s, hs⟩)
  exact (Ideal.Quotient.factor_surjective hle).isArtinianRing

/-! ### The right socle -/

/-- In a left Kasch, left simple-injective ring every element of a minimal right ideal lies in
the left socle: `xR` minimal contains the Kasch element `k = xc` of a maximal left ideal over
`l(x)`, so `xR = kR ⊆ S`. -/
theorem mem_socle_of_isAtom_op (hk : P_81.left R) (h107 : P_107.left R)
    {A : Ideal Rᵐᵒᵖ} (hA : IsAtom A) {y : Rᵐᵒᵖ} (hy : y ∈ A) : y.unop ∈ Ring.socle R := by
  by_cases hy0 : y = 0
  · simp [hy0]
  have hx0 : y.unop ≠ 0 := fun h => hy0 (by simpa using congrArg op h)
  have hAy : A = Ideal.span {y} :=
    ((hA.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr hy)).resolve_left
      (by simpa using hy0)).symm
  have hne : leftAnnihilator ({y.unop} : Set R) ≠ ⊤ := fun htop => by
    have : (1 : R) ∈ leftAnnihilator ({y.unop} : Set R) := htop ▸ trivial
    simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq, one_mul] at this
    exact hx0 this
  obtain ⟨m, hm, hlm⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨k, hka, hkm⟩ := MinInjKasch.exists_kasch_elem hk hm
  obtain ⟨c, hc⟩ := MinInjKasch.exists_eq_mul_of_P_107 h107 hka fun z hz =>
    (hkm z).2 (hlm (by simpa using hz))
  have hk0 : k ≠ 0 := fun h => hka.1 (by rw [h]; simp)
  have hkA : op k ∈ A := by
    rw [hc, op_mul]
    exact A.mul_mem_left _ (by simpa using hy)
  have hAk : A = Ideal.span {op k} :=
    ((hA.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr hkA)).resolve_left
      (by simpa using hk0)).symm
  have hyk : y ∈ Ideal.span {op k} := hAk ▸ hy
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hyk
  have hkS : k ∈ Ring.socle R :=
    TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hka) (Ideal.mem_span_singleton_self k)
  rw [← hr, unop_mul, unop_op]
  exact Ideal.mul_mem_right _ _ hkS

/-- **Left Kasch ∧ left simple-injective ∧ f.g. left socle ⟹ f.g. right socle.** -/
theorem P_99_right (hk : P_81.left R) (h107 : P_107.left R) (h99 : P_99.left R) :
    P_99.right R := by
  classical
  have h24 := P_24_of hk h107 h99
  obtain ⟨s, hs, hmem⟩ := MinInjKasch.exists_finset_rightAnn_jacobson
    (MinInjKasch.minInjective_of_P_107 h107) hk h24
  have heq : Ring.socle Rᵐᵒᵖ = ⨆ A ∈ s, A := by
    refine le_antisymm (TauCeti.socle_le fun A hA y hy => ?_) (iSup₂_le fun A hA => ?_)
    · have hyS := mem_socle_of_isAtom_op hk h107 (isSimpleModule_iff_isAtom.mp hA) hy
      simpa using hmem y.unop fun j hj => jacobson_mul_socle_eq_zero hj hyS
    · rcases hs A hA with h | h
      · exact TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr h)
      · rw [h]; exact bot_le
  change (Ring.socle Rᵐᵒᵖ).FG
  rw [heq]
  refine Submodule.fg_biSup s _ fun A hA => ?_
  rcases hs A hA with h | h
  · exact FIInjective.fg_of_isSimpleModule (isSimpleModule_iff_isAtom.mpr h)
  · rw [h]; exact Submodule.fg_bot

end KaschSISocle

variable {R : Type u} [Ring R]

/-- **T_100611** (matching `T_100611/LOG.yaml`, side codes `2 ∧ 2 ∧ 2 ⟹ 0 ∧ 3`): *left Kasch ∧ left
simple-injective ∧ finitely generated left socle ⟹ semilocal ∧ finitely generated right socle*. -/
@[dart_ring_theorem]
theorem T_100611 : P_81.left R ∧ P_107.left R ∧ P_99.left R → P_24 R ∧ P_99.right R :=
  fun ⟨hk, h107, h99⟩ => ⟨KaschSISocle.P_24_of hk h107 h99, KaschSISocle.P_99_right hk h107 h99⟩

/-- **T_100611, mirror** (side codes `3 ∧ 3 ∧ 3 ⟹ 2`). -/
theorem T_100611_mirror : P_81.right R ∧ P_107.right R ∧ P_99.right R → P_99.left R :=
  fun ⟨hk, h107, h99⟩ =>
    (RingProperty.left_iff_right_op (P := P_99) R).mpr
      (KaschSISocle.P_99_right (R := Rᵐᵒᵖ) hk h107 h99)

end DartLean
