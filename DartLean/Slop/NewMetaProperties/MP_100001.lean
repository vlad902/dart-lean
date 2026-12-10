module

public import DartLean.Slop.NewMetaProperties.Def
public import DartLean.Slop.NewMetaProperties.Special
public import DartLean.Slop.Rings.R_27.P_generated
public import DartLean.Slop.Rings.R_49.Properties
public import DartLean.Slop.RingProperties.P_18.Meta
public import DartLean.Slop.RingProperties.P_77.Meta
public import DartLean.Slop.RingProperties.P_104.Meta
public import DartLean.Slop.RingProperties.P_18.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.RingProperties.P_78.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_102.Def
public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_108.Def
public import DartLean.Slop.RingProperties.P_109.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.RingProperties.P_179.Def

@[expose] public section

universe u

namespace DartLean

/-! # `MP_100001`: properties that pass to direct factors

Most proofs here embed data over `A` into `A × B` as `(·, 0)` (or `(·, 1)` where a regular /
nonzero second coordinate is needed), apply the hypothesis on `A × B`, and project back with
`Prod.fst`. A property with `MP_7` (corners) has `MP_100001` (`MP_100001_of_MP_7`). The
right-handed forms follow from `MP_100001.right`.
-/

open ProdRing Polynomial

/-- A property inherited by corners passes to direct factors: `A` is the corner of `A × B` at
`(1, 0)`. -/
theorem MP_100001_of_MP_7 {P : RingProperty.{u}} (h : MP_7 P) : MP_100001 P := by
  intro A B _ _ hP
  have he : IsIdempotentElem ((1, 0) : A × B) := by
    simp [IsIdempotentElem]
  exact P.well_defined (ProdRing.cornerFstEquiv A B he) (h he hP)

/-- **`MP_100001 P_77`**, from `MP_7_P_77`. -/
theorem MP_100001_P_77 : MP_100001.{u} P_77 := MP_100001_of_MP_7 MP_7_P_77

/-- **`MP_100001 P_104`**, from `MP_7_P_104`. -/
theorem MP_100001_P_104 : MP_100001.{u} P_104 := MP_100001_of_MP_7 MP_7_P_104

/-- **`MP_100001 P_99`**: a finitely generated left socle passes to direct factors. -/
theorem MP_100001_P_99 : MP_100001.{u} P_99 := by
  intro A B _ _ h
  change (Ring.socle A).FG
  rw [← map_fst_socle (A := A) (B := B)]
  exact h.map (RingHom.fst A B)

/-- **`MP_100001 P_101`**: an essential left socle passes to direct factors. -/
theorem MP_100001_P_101 : MP_100001.{u} P_101 := by
  intro A B _ _ h K hK
  have hK' : Ideal.prod K (⊥ : Ideal B) ≠ ⊥ := by
    rw [Ne, Ideal.prod_eq_bot_iff]
    exact fun h => hK h.1
  have := h _ hK'
  rw [socle_prod] at this
  intro hc
  apply this
  ext ⟨x, y⟩
  simp only [Submodule.mem_inf, Ideal.mem_prod, Submodule.mem_bot, Prod.ext_iff, Prod.fst_zero,
    Prod.snd_zero]
  constructor
  · rintro ⟨⟨hx, -⟩, hxK, hy⟩
    refine ⟨?_, hy⟩
    have : x ∈ Ring.socle A ⊓ K := ⟨hx, hxK⟩
    rw [hc] at this
    exact this
  · rintro ⟨rfl, rfl⟩
    simp

/-- **`MP_100001 P_142` is false**: `R_49 × R_27` is J-0 (via the J-0 factor `R_27`), but
`R_49 = ℝ[x]/(x²)` is not. -/
theorem not_MP_100001_P_142 : ¬ MP_100001.{u} P_142 := by
  intro h
  have h27 : (P_142.{u} : RingProperty).left (ULift.{u} R_27) := P_142.ulift_iff.mpr P_142_R_27
  have hprod : (P_142.{u} : RingProperty).left (ULift.{u} R_27 × ULift.{u} R_49) :=
    P_142_prod_left h27 inferInstance
  have hswap := P_142.well_defined (RingEquiv.prodComm) hprod
  exact not_P_142_R_49 (P_142.ulift_iff.mp (h hswap))

/-- **`MP_100001 P_156`** (left McCoy passes to direct factors; Camillo–Nielsen, *McCoy rings and
zero-divisors*, J. Pure Appl. Algebra 212 (2008) 599–615).  Given `f g = 0` in `A[x]`, apply
McCoy in `A × B` to `F = (f, 0)` and `G = (g, 1)`: a nonzero `r = (r₁, r₂)` with `r G = 0` has
`r₂ = r₂ · 1 = 0`, so `r₁ ≠ 0` and `r₁ g = 0`. -/
theorem MP_100001_P_156 : MP_100001.{u} P_156 := by
  intro A B _ _ h f g hf hg hfg
  set F : (A × B)[X] := liftFst B f
  set G : (A × B)[X] := liftFst B g + C (0, 1)
  have hF : F ≠ 0 := fun hc => hf (by rw [← map_fst_liftFst (B := B) f]; simp [F] at hc; simp [hc])
  have hG1 : G.map (RingHom.fst A B) = g := by simp [G, map_fst_liftFst]
  have hG2 : G.map (RingHom.snd A B) = 1 := by simp [G, map_snd_liftFst]
  have hG : G ≠ 0 := fun hc => hg (by rw [← hG1, hc, Polynomial.map_zero])
  have hFG : F * G = 0 := polynomial_eq_zero_of_maps
    (by rw [Polynomial.map_mul, hG1, map_fst_liftFst, hfg])
    (by rw [Polynomial.map_mul, map_snd_liftFst, zero_mul])
  obtain ⟨r, hr, hrG⟩ := h F G hF hG hFG
  have h1 := congrArg (Polynomial.map (RingHom.fst A B)) hrG
  have h2 := congrArg (Polynomial.map (RingHom.snd A B)) hrG
  rw [Polynomial.map_mul, Polynomial.map_C, hG1, Polynomial.map_zero] at h1
  rw [Polynomial.map_mul, Polynomial.map_C, hG2, mul_one, Polynomial.map_zero, C_eq_zero] at h2
  refine ⟨r.1, fun h0 => hr (Prod.ext h0 h2), h1⟩

/-- **`MP_100001 P_103`** (left finitely cogenerated: a family of left ideals with zero intersection
has a finite subfamily with zero intersection).  Embed `N i` as `N i × 0`, plus one extra member
`A × 0` to kill the second coordinate when the family is empty. -/
theorem MP_100001_P_103 : MP_100001.{u} P_103 := by
  intro A B _ _ h ι N hN
  let N' : Option ι → Ideal (A × B) := fun o => o.elim (Ideal.prod ⊤ ⊥) (fun i => (N i).prod ⊥)
  have hN' : (⨅ o, N' o) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x, y⟩ hxy
    rw [Submodule.mem_iInf] at hxy
    have hy : y = 0 := by simpa [N'] using hxy none
    have hx : x ∈ (⨅ i, N i) := Submodule.mem_iInf _ |>.mpr fun i => by
      simpa [N'] using (hxy (some i)).1
    rw [hN] at hx
    simp [(Submodule.mem_bot _).mp hx, hy]
  obtain ⟨s, hs⟩ := h (Option ι) N' hN'
  refine ⟨s.eraseNone, eq_bot_iff.mpr fun x hx => ?_⟩
  have : ((x, 0) : A × B) ∈ ⨅ o ∈ s, N' o := by
    simp only [Submodule.mem_iInf] at hx ⊢
    rintro (_ | i) hi
    · simp [N']
    · simpa [N'] using hx i (Finset.mem_eraseNone.mpr hi)
  rw [hs] at this
  simpa using this

/-- **`MP_100001 P_94`** (left Ore, in Mathlib's `OreSet (nonZeroDivisors R)` convention).  Lift
`r ∈ A`, regular `s ∈ A` to `(r, 0)` and the regular `(s, 1)`; the Ore data in `A × B` projects
to Ore data in `A` (the first coordinate of a regular element of `A × B` is regular). -/
theorem MP_100001_P_94 : MP_100001.{u} P_94 := by
  intro A B _ _ ⟨h⟩
  have hfst : ∀ z ∈ nonZeroDivisors (A × B), z.1 ∈ nonZeroDivisors A := by
    intro z hz
    refine mem_nonZeroDivisors_iff.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have := (mem_nonZeroDivisors_iff.mp hz).1 (a, 0) (by simp [Prod.ext_iff, ha])
      exact congrArg Prod.fst this
    · have := (mem_nonZeroDivisors_iff.mp hz).2 (a, 0) (by simp [Prod.ext_iff, ha])
      exact congrArg Prod.fst this
  have hlift : ∀ s ∈ nonZeroDivisors A, ((s, 1) : A × B) ∈ nonZeroDivisors (A × B) := by
    intro s hs
    refine mem_nonZeroDivisors_iff.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have e1 := congrArg Prod.fst ha
      have e2 := congrArg Prod.snd ha
      simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_zero, Prod.snd_zero, one_mul] at e1 e2
      exact Prod.ext ((mem_nonZeroDivisors_iff.mp hs).1 _ e1) e2
    · have e1 := congrArg Prod.fst ha
      have e2 := congrArg Prod.snd ha
      simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_zero, Prod.snd_zero, mul_one] at e1 e2
      exact Prod.ext ((mem_nonZeroDivisors_iff.mp hs).2 _ e1) e2
  let S' : nonZeroDivisors A → nonZeroDivisors (A × B) := fun s => ⟨(s.val, 1), hlift s.val s.property⟩
  refine ⟨{
    ore_right_cancel := fun r₁ r₂ s hrs => ?_
    oreNum := fun r s => (h.oreNum ((r, 0) : A × B) (S' s)).1
    oreDenom := fun r s => ⟨(h.oreDenom ((r, 0) : A × B) (S' s)).val.1,
      hfst _ (h.oreDenom ((r, 0) : A × B) (S' s)).property⟩
    ore_eq := fun r s => ?_ }⟩
  · obtain ⟨u, hu⟩ := h.ore_right_cancel ((r₁, 0) : A × B) (r₂, 0) (S' s)
      (by simp [S', hrs])
    refine ⟨⟨u.val.1, hfst _ u.property⟩, ?_⟩
    have := congrArg Prod.fst hu
    simpa using this
  · have := congrArg Prod.fst (h.ore_eq ((r, 0) : A × B) (S' s))
    simpa [S'] using this

/-- **`MP_100001 P_73`** (left nonsingular): if `l(x)` is essential in `A` then `l((x, 0)) = l(x) ×
B` is essential in `A × B`, so `(x, 0) = 0`. -/
theorem MP_100001_P_73 : MP_100001.{u} P_73 := by
  intro A B _ _ h x hx
  have : ((x, 0) : A × B) = 0 := by
    apply h
    have := leftAnnihilator_prod_zero (B := B) {x}
    rw [Set.singleton_prod_singleton] at this
    rw [this]
    exact isEssential_prod_top hx
  exact congrArg Prod.fst this

/-- **`MP_100001 P_85`** (finite left uniform dimension): an infinite independent family of nonzero
left ideals `Iₙ` of `A` gives one, `Iₙ × 0`, of `A × B`. -/
theorem MP_100001_P_85 : MP_100001.{u} P_85 := by
  intro A B _ _ h ⟨f, hne, hind⟩
  refine h ⟨fun n => Ideal.prod (f n) (⊥ : Ideal B), fun n => prod_bot_ne_bot (hne n), ?_⟩
  have hind' : iSupIndep fun n => ((f n, ⊥) : Ideal A × Ideal B) := by
    rw [iSupIndep_def] at hind ⊢
    intro i
    rw [Prod.disjoint_iff]
    refine ⟨?_, disjoint_bot_left⟩
    simpa [Prod.fst_iSup] using hind i
  have := hind'.map_orderIso (Ideal.idealProdEquiv (R := A) (S := B)).symm
  simpa [Function.comp_def, Ideal.idealProdEquiv_symm_apply] using this

/-- **`MP_100001 P_86`** (left Goldie): finite uniform dimension passes by `MP_100001_P_85`, and
`l(X) ↦ l(X × {0}) = l(X) × B` strictly monotonically embeds the left annihilators of `A` into
those of `A × B`, so ACC on them passes too. -/
theorem MP_100001_P_86 : MP_100001.{u} P_86 := by
  intro A B _ _ ⟨h85, hacc⟩
  refine ⟨MP_100001_P_85 h85, ?_⟩
  let φ : {I : Ideal A // ∃ X : Set A, I = leftAnnihilator X} →
      {I : Ideal (A × B) // ∃ X : Set (A × B), I = leftAnnihilator X} :=
    fun I => ⟨Ideal.prod I.val (⊤ : Ideal B), ⟨I.property.choose ×ˢ {0}, by
      rw [leftAnnihilator_prod_zero, ← I.property.choose_spec]⟩⟩
  have hmono : StrictMono φ := by
    intro I J hIJ
    change Ideal.prod I.val (⊤ : Ideal B) < Ideal.prod J.val (⊤ : Ideal B)
    refine lt_of_le_of_ne (Ideal.prod_mono hIJ.le le_rfl) fun heq => hIJ.ne ?_
    exact Subtype.ext (Ideal.prod_inj.mp heq).1
  exact hmono.wellFoundedGT

/-- **`MP_100001 P_95`** (left principally injective): `f : Aa → A` lifts to
`(A × B)(a, 0) → A × B`, `x ↦ (f x.1, 0)`; restrict an extension back to `A × 0`. -/
theorem MP_100001_P_95 : MP_100001.{u} P_95 := by
  intro A B _ _ h a f
  have hT : ∀ x ∈ Ideal.span {((a, 0) : A × B)}, x.1 ∈ Ideal.span {a} := by
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact Ideal.mem_span_singleton'.mpr ⟨r.1, rfl⟩
  have hT' : ∀ x ∈ Ideal.span {a}, ((x, 0) : A × B) ∈ Ideal.span {((a, 0) : A × B)} := by
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact Ideal.mem_span_singleton'.mpr ⟨(r, 0), by simp⟩
  exact extends_of_liftHom f _ hT hT' (h (a, 0) (liftHom f _ hT))

/-- **`MP_100001 P_107`** (left simple-injective): lift `f : T → A` with simple image to
`T × 0 → A × B`, whose image `im f × 0` is again simple. -/
theorem MP_100001_P_107 : MP_100001.{u} P_107 := by
  intro A B _ _ h T f hs
  have hT : ∀ x ∈ Ideal.prod T (⊥ : Ideal B), x.1 ∈ T := fun x hx => ((Ideal.mem_prod _ _).mp hx).1
  have hT' : ∀ x ∈ T, ((x, 0) : A × B) ∈ Ideal.prod T (⊥ : Ideal B) := fun x hx =>
    (Ideal.mem_prod _ _).mpr ⟨hx, Submodule.zero_mem _⟩
  refine extends_of_liftHom f _ hT hT' (h _ (liftHom f _ hT) ?_)
  rw [isSimpleModule_iff_isAtom, range_liftHom f _ hT hT', ← Ideal.idealProdEquiv_symm_apply,
    OrderIso.isAtom_iff]
  exact isAtom_mk_bot (isSimpleModule_iff_isAtom.mp hs)

/-- **`MP_100001 P_108`** (left FI-injective): as `MP_100001_P_107`, with `im f × 0` finitely
generated. -/
theorem MP_100001_P_108 : MP_100001.{u} P_108 := by
  intro A B _ _ h T f hfg
  have hT : ∀ x ∈ Ideal.prod T (⊥ : Ideal B), x.1 ∈ T := fun x hx => ((Ideal.mem_prod _ _).mp hx).1
  have hT' : ∀ x ∈ T, ((x, 0) : A × B) ∈ Ideal.prod T (⊥ : Ideal B) := fun x hx =>
    (Ideal.mem_prod _ _).mpr ⟨hx, Submodule.zero_mem _⟩
  refine extends_of_liftHom f _ hT hT' (h _ (liftHom f _ hT) ?_)
  rw [range_liftHom f _ hT hT']
  exact fg_prod_bot hfg

/-- **`MP_100001 P_106`** (`r(B ∩ C) = r(B) + r(C)` for left ideals `B, C`): apply the condition in
`A × B'` to `B × B'`, `C × B'` and `(a, 0)`, and take first coordinates. -/
theorem MP_100001_P_106 : MP_100001.{u} P_106 := by
  intro A B _ _ h I J a
  refine ⟨fun ha => ?_, fun ⟨b, c, hb, hc, habc⟩ x hx => ?_⟩
  · have ha' : ∀ x ∈ Ideal.prod I (⊤ : Ideal B) ⊓ Ideal.prod J (⊤ : Ideal B),
        x * ((a, 0) : A × B) = 0 := by
      rintro ⟨x, y⟩ hx
      obtain ⟨hxI, hxJ⟩ := Submodule.mem_inf.mp hx
      have := ha x (Submodule.mem_inf.mpr ⟨((Ideal.mem_prod _ _).mp hxI).1,
        ((Ideal.mem_prod _ _).mp hxJ).1⟩)
      simp [this]
    obtain ⟨b, c, hb, hc, habc⟩ := (h _ _ _).mp ha'
    refine ⟨b.1, c.1, fun x hx => ?_, fun x hx => ?_, congrArg Prod.fst habc⟩
    · exact congrArg Prod.fst (hb (x, 0) ((Ideal.mem_prod _ _).mpr ⟨hx, Submodule.mem_top⟩))
    · exact congrArg Prod.fst (hc (x, 0) ((Ideal.mem_prod _ _).mpr ⟨hx, Submodule.mem_top⟩))
  · obtain ⟨hxI, hxJ⟩ := Submodule.mem_inf.mp hx
    rw [habc, mul_add, hb x hxI, hc x hxJ, add_zero]

/-- **`MP_100001 P_87`** (left coherent).  For `I = Σ A gᵢ` finitely generated, present `I × 0` over
`A × B` by `(A × B)ⁿ → I × 0`, `v ↦ Σ vᵢ (gᵢ, 0)`; its kernel is finitely generated by coherence
of `A × B`, and projecting it coordinatewise along `Prod.fst` gives exactly the kernel of
`Aⁿ → I`, `w ↦ Σ wᵢ gᵢ`, which is therefore finitely generated too. -/
theorem MP_100001_P_87 : MP_100001.{u} P_87 := by
  intro A B _ _ h I hI
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  have hgI : ∀ i, g i ∈ I := fun i => hg ▸ Submodule.subset_span ⟨i, rfl⟩
  have hmemA : ∀ w, Fintype.linearCombination A g w ∈ I := fun w => by
    rw [Fintype.linearCombination_apply]
    exact I.sum_mem fun i _ => I.smul_mem _ (hgI i)
  let G : Fin n → A × B := fun i => (g i, 0)
  have hLapply : ∀ v : Fin n → A × B, Fintype.linearCombination (A × B) G v =
      (Fintype.linearCombination A g (fun i => (v i).1), 0) := by
    intro v
    simp only [Fintype.linearCombination_apply, smul_eq_mul, G]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; simp
    · rw [Prod.snd_sum]; simp
  have hmemAB : ∀ v, Fintype.linearCombination (A × B) G v ∈ Ideal.prod I (⊥ : Ideal B) := by
    intro v
    rw [hLapply]
    exact (Ideal.mem_prod _ _).mpr ⟨hmemA _, Submodule.zero_mem _⟩
  let l := LinearMap.codRestrict I (Fintype.linearCombination A g) hmemA
  let L := LinearMap.codRestrict (Ideal.prod I (⊥ : Ideal B))
    (Fintype.linearCombination (A × B) G) hmemAB
  have hl : Function.Surjective l := by
    rintro ⟨x, hx⟩
    rw [← hg, ← Fintype.range_linearCombination] at hx
    obtain ⟨w, hw⟩ := hx
    exact ⟨w, Subtype.ext hw⟩
  have hL : Function.Surjective L := by
    rintro ⟨⟨x, y⟩, hxy⟩
    obtain ⟨hx, hy⟩ := (Ideal.mem_prod _ _).mp hxy
    obtain ⟨w, hw⟩ := hl ⟨x, hx⟩
    refine ⟨fun i => (w i, 0), Subtype.ext ?_⟩
    change Fintype.linearCombination (A × B) G _ = _
    rw [hLapply]
    exact Prod.ext (congrArg Subtype.val hw) ((Submodule.mem_bot _).mp hy).symm
  have : Module.FinitePresentation (A × B) (Ideal.prod I (⊥ : Ideal B)) :=
    h _ (fg_prod_bot hI)
  have hker := Module.FinitePresentation.fg_ker L hL
  have : RingHomSurjective (RingHom.fst A B) := ⟨Prod.fst_surjective⟩
  let P : (Fin n → A × B) →ₛₗ[RingHom.fst A B] (Fin n → A) :=
    { toFun := fun v i => (v i).1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hkerEq : LinearMap.ker l = (LinearMap.ker L).map P := by
    ext w
    simp only [LinearMap.mem_ker, Submodule.mem_map, l, L]
    constructor
    · intro hw
      refine ⟨fun i => (w i, 0), ?_, rfl⟩
      apply Subtype.ext
      change Fintype.linearCombination (A × B) G _ = 0
      rw [hLapply]
      exact Prod.ext (congrArg Subtype.val hw) rfl
    · rintro ⟨v, hv, rfl⟩
      apply Subtype.ext
      have := congrArg (fun z : Ideal.prod I (⊥ : Ideal B) => (z.val).1) hv
      simp only [LinearMap.codRestrict_apply, hLapply] at this
      exact this
  refine Module.finitePresentation_of_free_of_surjective l hl ?_
  rw [hkerEq]
  exact hker.map P

/-- **`MP_100001 P_109`** (left quasi-continuous = CS + `C3` for idempotent-generated summands).
CS: if `N × 0` is essential in a summand `D` of `A × B`, then `N` is essential in the summand
`π₁ D` of `A`.  `C3`: for idempotents `e, f` of `A`, apply the condition to `(e, 0), (f, 0)`;
`(Ae ⊕ Af) × 0` has a complement, whose first projection complements `Ae ⊕ Af`. -/
theorem MP_100001_P_109 : MP_100001.{u} P_109 := by
  intro A B _ _ ⟨hcs, hid⟩
  refine ⟨fun N => ?_, fun e f he hf hef => ?_⟩
  · obtain ⟨D, ⟨D', hc⟩, hle, hess⟩ := hcs (Ideal.prod N (⊥ : Ideal B))
    refine ⟨(Ideal.idealProdEquiv D).1, ⟨(Ideal.idealProdEquiv D').1, ?_⟩, ?_, ?_⟩
    · have := (Ideal.idealProdEquiv.isCompl_iff).mp hc
      exact (Prod.isCompl_iff.mp this).1
    · have := Ideal.idealProdEquiv.monotone hle
      rw [idealProdEquiv_prod] at this
      exact this.1
    · intro K hK hK0 hNK
      have hKD : Ideal.prod K (⊥ : Ideal B) ≤ D := by
        rintro ⟨x, y⟩ hxy
        obtain ⟨hx, hy⟩ := (Ideal.mem_prod _ _).mp hxy
        obtain ⟨d, hd, hdx⟩ := (Ideal.mem_map_iff_of_surjective _ Prod.fst_surjective).mp (hK hx)
        have hy0 : y = 0 := (Submodule.mem_bot _).mp hy
        simp only [RingHom.coe_fst] at hdx
        have : ((1, 0) : A × B) * d = (x, y) := by
          ext <;> simp [hdx, hy0]
        rw [← this]
        exact D.mul_mem_left _ hd
      apply hess _ hKD (prod_bot_ne_bot hK0)
      rw [prod_inf_prod, hNK, inf_bot_eq, Ideal.prod_bot_bot]
  · have he' : IsIdempotentElem ((e, 0) : A × B) := by
      simp [IsIdempotentElem, he.eq]
    have hf' : IsIdempotentElem ((f, 0) : A × B) := by
      simp [IsIdempotentElem, hf.eq]
    obtain ⟨p, hp⟩ := hid _ _ he' hf' (by
      rw [span_singleton_mk_zero, span_singleton_mk_zero, prod_inf_prod, hef, inf_bot_eq,
        Ideal.prod_bot_bot])
    rw [span_singleton_mk_zero, span_singleton_mk_zero, prod_sup_prod] at hp
    exact ⟨_, isCompl_fst hp⟩

/-- **`MP_100001 P_81`** (left Kasch: every simple left module embeds in `R` as a minimal left
ideal). A simple `A`-module `M` is a simple `A × B`-module via `Prod.fst`; if `M ≅ I` for a left
ideal `I` of `A × B`, then `(0, 1)` kills `I`, so `I = I' × 0` and `M ≅ I'` over `A`. -/
theorem MP_100001_P_81 : MP_100001.{u} P_81 := by
  intro A B _ _ h M _ _ hM
  let _ : Module (A × B) M := Module.compHom M (RingHom.fst A B)
  have : RingHomSurjective (RingHom.fst A B) := ⟨Prod.fst_surjective⟩
  let l : M →ₛₗ[RingHom.fst A B] M :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hM' : IsSimpleModule (A × B) M :=
    (LinearMap.isSimpleModule_iff_of_bijective l Function.bijective_id).mpr hM
  obtain ⟨I, -, ⟨e⟩⟩ := h M hM'
  have hsnd : ∀ m : M, ((e m : A × B)).2 = 0 := by
    intro m
    have h1 : ((0, 1) : A × B) • m = 0 := zero_smul A m
    have h2 := congrArg (fun z : I => ((z : A × B)).2) (e.map_smul ((0, 1) : A × B) m)
    simpa [h1] using h2.symm
  let I' : Ideal A := Ideal.map (RingHom.fst A B) I
  have hmem : ∀ m : M, ((e m : A × B)).1 ∈ I' := fun m =>
    Ideal.mem_map_of_mem _ (e m).property
  let g : M →ₗ[A] I' :=
    { toFun := fun m => ⟨(e m : A × B).1, hmem m⟩
      map_add' := fun m m' => by
        apply Subtype.ext
        simp
      map_smul' := fun a m => by
        apply Subtype.ext
        change ((e (((a, 0) : A × B) • m) : A × B)).1 = a * (e m : A × B).1
        rw [e.map_smul]
        rfl }
  have hg : Function.Bijective g := by
    refine ⟨fun m m' hmm => e.injective (Subtype.ext (Prod.ext ?_ ?_)), fun ⟨a, ha⟩ => ?_⟩
    · exact congrArg Subtype.val hmm
    · rw [hsnd, hsnd]
    · obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Prod.fst_surjective).mp ha
      refine ⟨e.symm ⟨x, hx⟩, Subtype.ext ?_⟩
      simp [g]
  let g' := LinearEquiv.ofBijective g hg
  exact ⟨I', g'.isSimpleModule_iff.mp hM, ⟨g'⟩⟩

/-- **`MP_100001 P_79`** (left finitely pseudo-Frobenius passes to direct factors).  For `M` a
finitely generated faithful left `A`-module, `M × B` (with `(a, b) • (m, b') = (a • m, b b')`) is a
finitely generated faithful left `A × B`-module, so some `f : (M × B)ⁿ → A × B` is onto; then
`v ↦ (f (v, 0)).1` is an `A`-linear surjection `Mⁿ → A`, since `(1, 0) • (m, b) = (m, 0)`. -/
theorem MP_100001_P_79 : MP_100001.{u} P_79 := by
  intro A B _ _ h M _ _ hfin hfaith
  let iM : Module (A × B) M := Module.compHom M (RingHom.fst A B)
  let iB : Module (A × B) B := Module.compHom B (RingHom.snd A B)
  have hsmulM : ∀ (x : A × B) (m : M), x • m = x.1 • m := fun _ _ => rfl
  have hsmulB : ∀ (x : A × B) (b : B), x • b = x.2 * b := fun _ _ => rfl
  have hfinM : Module.Finite (A × B) M := by
    obtain ⟨s, hs⟩ := hfin.fg_top
    exact ⟨⟨s, span_compHom_fst_eq_top (B := B) M hs⟩⟩
  have hfinB : Module.Finite (A × B) B := by
    refine ⟨⟨{1}, eq_top_iff.mpr fun b _ => ?_⟩⟩
    have : b = ((0, b) : A × B) • (1 : B) := by rw [hsmulB, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hfaith' : FaithfulSMul (A × B) (M × B) := by
    refine ⟨fun {x y} hxy => Prod.ext ?_ ?_⟩
    · refine FaithfulSMul.eq_of_smul_eq_smul (α := M) fun m => ?_
      have := congrArg Prod.fst (hxy (m, 0))
      simpa [Prod.smul_mk, hsmulM] using this
    · have := congrArg Prod.snd (hxy (0, 1))
      simpa [Prod.smul_mk, hsmulB] using this
  obtain ⟨n, f, hf⟩ := h (M × B) inferInstance hfaith'
  refine ⟨n, { toFun := fun v => (f fun i => (v i, 0)).1
               map_add' := fun v w => ?_
               map_smul' := fun a v => ?_ }, fun a => ?_⟩
  · rw [← Prod.fst_add, ← map_add]
    congr 2
    funext i
    simp
  · have : (fun i => ((a • v) i, (0 : B))) = ((a, (0 : B)) : A × B) • fun i => (v i, (0 : B)) := by
      funext i
      simp [Prod.smul_mk, hsmulM, hsmulB]
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [this, map_smul, smul_eq_mul, Prod.fst_mul]
  · obtain ⟨w, hw⟩ := hf (a, 0)
    refine ⟨fun i => (w i).1, ?_⟩
    have : (fun i => ((w i).1, (0 : B))) = ((1, (0 : B)) : A × B) • w := by
      funext i
      refine Prod.ext ?_ ?_
      · change _ = (1 : A) • (w i).1
        rw [one_smul]
      · change _ = (0 : B) * (w i).2
        rw [zero_mul]
    change (f fun i => ((w i).1, (0 : B))).1 = a
    rw [this, map_smul, hw, smul_eq_mul, Prod.fst_mul, one_mul]

/-- **`MP_100001 P_110`** (left CS passes to direct factors): for `I ≠ 0`, `I × 0 ≠ 0` is essential
in a summand `D` of `A × B`, and then `I` is essential in the summand `π₁ D` of `A`. -/
theorem MP_100001_P_110 : MP_100001.{u} P_110 := by
  intro A B _ _ hcs N hN
  obtain ⟨D, ⟨D', hc⟩, hle, hess⟩ := hcs (Ideal.prod N (⊥ : Ideal B)) (prod_bot_ne_bot hN)
  refine ⟨(Ideal.idealProdEquiv D).1, ⟨(Ideal.idealProdEquiv D').1, ?_⟩, ?_, ?_⟩
  · have := (Ideal.idealProdEquiv.isCompl_iff).mp hc
    exact (Prod.isCompl_iff.mp this).1
  · have := Ideal.idealProdEquiv.monotone hle
    rw [idealProdEquiv_prod] at this
    exact this.1
  · intro K hK hK0 hNK
    have hKD : Ideal.prod K (⊥ : Ideal B) ≤ D := by
      rintro ⟨x, y⟩ hxy
      obtain ⟨hx, hy⟩ := (Ideal.mem_prod _ _).mp hxy
      obtain ⟨d, hd, hdx⟩ := (Ideal.mem_map_iff_of_surjective _ Prod.fst_surjective).mp (hK hx)
      have hy0 : y = 0 := (Submodule.mem_bot _).mp hy
      simp only [RingHom.coe_fst] at hdx
      have : ((1, 0) : A × B) * d = (x, y) := by
        ext <;> simp [hdx, hy0]
      rw [← this]
      exact D.mul_mem_left _ hd
    apply hess _ hKD (prod_bot_ne_bot hK0)
    rw [prod_inf_prod, hNK, inf_bot_eq, Ideal.prod_bot_bot]

/-- **`MP_100001 P_83`** (co-Hopfian): if `x ∈ A` has zero left annihilator, so does `(x, 1) ∈ A ×
B`; hence `(x, 1)` is a unit, and so is its first coordinate `x`. -/
theorem MP_100001_P_83 : MP_100001.{u} P_83 := by
  intro A B _ _ h x hx
  have hu : IsUnit ((x, 1) : A × B) := h (x, 1) fun y hy => by
    have e1 := congrArg Prod.fst hy
    have e2 := congrArg Prod.snd hy
    simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_zero, Prod.snd_zero, mul_one] at e1 e2
    exact Prod.ext (hx _ e1) e2
  simpa using hu.map (RingHom.fst A B)

/-- **`MP_100001 P_92`** (left continuity passes to direct factors).  Both conditions are checked on
`I × 0 ⊆ A × B` and projected back along `RingHom.fst`; left ideals of `A × B` are products,
so summands project to summands (`isCompl_map_fst`).

* **C1.** `N × 0` is essential in a summand `D` of `A × B`; then `N` is essential in the summand
  `D.map fst` of `A`: a nonzero `K ≤ D.map fst` gives the nonzero `K × 0 ≤ D`, which meets
  `N × 0`.
* **C2.** If `I ≅ D` with `D` a summand of `A`, then `I × 0 ≅ D × 0` (`prodBotEquiv`) and
  `D × 0` is a summand of `A × B` (complement `D' × B`), so `I × 0` has a complement `C`, and
  `C.map fst` is a complement of `I`. -/
theorem MP_100001_P_92 : MP_100001.{u} P_92 := by
  intro A B _ _ h
  obtain ⟨hcs, hC2⟩ := h
  refine ⟨fun N => ?_, fun I D ⟨D', hD⟩ ⟨g⟩ => ?_⟩
  · obtain ⟨D, ⟨D', hDD'⟩, hle, hess⟩ := hcs (Ideal.prod N (⊥ : Ideal B))
    refine ⟨D.map (RingHom.fst A B), ⟨_, isCompl_map_fst hDD'⟩, fun x hx => ?_,
      fun K hK hK0 hNK => ?_⟩
    · exact Ideal.mem_map_of_mem (RingHom.fst A B) (x := ((x, 0) : A × B))
        (hle ((Ideal.mem_prod _ _).mpr ⟨hx, Submodule.zero_mem _⟩))
    · refine hess (Ideal.prod K (⊥ : Ideal B)) (fun z hz => ?_) ?_ ?_
      · rw [Ideal.mem_prod] at hz
        have hz2 : z.2 = 0 := hz.2
        have := mk_zero_mem_of_mem_map_fst (hK hz.1)
        rwa [← hz2] at this
      · intro hc
        apply hK0
        rw [eq_bot_iff]
        intro k hk
        have : ((k, 0) : A × B) ∈ Ideal.prod K (⊥ : Ideal B) :=
          (Ideal.mem_prod _ _).mpr ⟨hk, Submodule.zero_mem _⟩
        rw [hc] at this
        exact (Submodule.mem_bot _).mpr (congrArg Prod.fst ((Submodule.mem_bot _).mp this))
      · rw [eq_bot_iff]
        rintro ⟨x, y⟩ hz
        rw [Submodule.mem_inf, Ideal.mem_prod, Ideal.mem_prod] at hz
        obtain ⟨hx, hy⟩ := hz
        have hx' : x ∈ N ⊓ K := ⟨hx.1, hy.1⟩
        rw [hNK] at hx'
        have hy' : y = 0 := hx.2
        simp [(Submodule.mem_bot _).mp hx', hy']
  · have hcompl : IsCompl (Ideal.prod D (⊥ : Ideal B)) (Ideal.prod D' (⊤ : Ideal B)) := by
      rw [← Ideal.idealProdEquiv_symm_apply, ← Ideal.idealProdEquiv_symm_apply]
      exact Ideal.idealProdEquiv.symm.isCompl_iff.mp (Prod.isCompl_iff.mpr ⟨hD, isCompl_bot_top⟩)
    obtain ⟨C, hC⟩ := hC2 _ _ ⟨_, hcompl⟩ ⟨prodBotEquiv g⟩
    have := isCompl_map_fst hC
    rw [Ideal.map_fst_prod] at this
    exact ⟨_, this⟩

/-- **`MP_100001 P_91`** (left duality passes to direct factors).  For a left ideal `L` of `A`, the
right annihilator of `L × 0` in `A × B` is `r_A(L) × B`, so the left annihilator of that is
`l_A r_A(L) × 0`; duality of `A × B` at `L × 0` therefore gives `l_A r_A(L) = L`.  Concretely,
if `x ∈ l_A r_A(L)` then `(x, 0)` kills every `(y₁, y₂)` that `L × 0` kills, so
`(x, 0) ∈ L × 0` and `x ∈ L`. -/
theorem MP_100001_P_91 : MP_100001.{u} P_91 := by
  intro A B _ _ h L
  refine Set.Subset.antisymm (fun x hx => ?_) fun x hx y hy => hy x hx
  have hmem : ((x, 0) : A × B) ∈ ({z : A × B | ∀ y : A × B,
      (∀ b ∈ Ideal.prod L (⊥ : Ideal B), b * y = 0) → z * y = 0} : Set (A × B)) := by
    intro y hy
    have hy1 : ∀ b ∈ L, b * y.1 = 0 := fun b hb => by
      have := hy (b, 0) ((Ideal.mem_prod _ _).mpr ⟨hb, Submodule.zero_mem _⟩)
      exact congrArg Prod.fst this
    exact Prod.ext (hx y.1 hy1) (zero_mul _)
  rw [h (Ideal.prod L ⊥)] at hmem
  exact ((Ideal.mem_prod _ _).mp hmem).1

/-- **`MP_100001 P_102`** (left cogenerator rings pass to direct factors).  Given `0 ≠ m` in an
`A`-module `M`, view `M` as an `A × B`-module through `RingHom.fst`; the hypothesis gives
`f : M →ₗ[A × B] A × B` with `f m ≠ 0`.  Its first coordinate `x ↦ (f x).1` is `A`-linear, and
`(f m).2 = 0` because `m = (1, 0) • m`, so `(f m).1 ≠ 0`. -/
theorem MP_100001_P_102 : MP_100001.{u} P_102.{u} := by
  intro A B _ _ h M _ _ m hm
  let _ : Module (A × B) M := Module.compHom M (RingHom.fst A B)
  have hsmul : ∀ (r : A × B) (x : M), r • x = r.1 • x := fun _ _ => rfl
  obtain ⟨f, hf⟩ := h M m hm
  refine ⟨{ toFun := fun x => (f x).1
            map_add' := fun x y => by simp
            map_smul' := fun a x => ?_ }, ?_⟩
  · have : a • x = ((a, 0) : A × B) • x := rfl
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [this, f.map_smul]
    rfl
  · have hm1 : f m = ((1, 0) : A × B) * f m := by
      rw [← smul_eq_mul, ← f.map_smul, hsmul, one_smul]
    intro h1
    apply hf
    refine Prod.ext h1 ?_
    rw [hm1]
    simp

/-- **`MP_100001 P_80`** (left self-injectivity passes to direct factors).  By Baer's criterion it
suffices to extend `f : I →ₗ[A] A` from a left ideal `I` of `A`; lift it to
`I × 0 → A × B`, `x ↦ (f x.1, 0)`, extend that by self-injectivity of `A × B`, and restrict the
extension back to `A × 0` (`extends_of_liftHom`).  Equivalently, `A ≅ (A × B)(1, 0)` is a direct
summand of the injective module `_{A×B}(A × B)`. -/
theorem MP_100001_P_80 : MP_100001.{u} P_80 := by
  intro A B _ _ h
  change Module.Injective (A × B) (A × B) at h
  change Module.Injective A A
  have hB := (Module.Baer.iff_injective (R := A × B) (Q := A × B)).mpr h
  refine (Module.Baer.iff_injective (R := A) (Q := A)).mp fun I f => ?_
  have hT : ∀ x ∈ Ideal.prod I (⊥ : Ideal B), x.1 ∈ I := fun x hx => ((Ideal.mem_prod _ _).mp hx).1
  have hT' : ∀ x ∈ I, ((x, 0) : A × B) ∈ Ideal.prod I (⊥ : Ideal B) := fun x hx =>
    (Ideal.mem_prod _ _).mpr ⟨hx, Submodule.zero_mem _⟩
  exact extends_of_liftHom f _ hT hT' (hB _ (liftHom f _ hT))

/-- **`MP_100001 P_19`** (quasi-Frobenius passes to direct factors): left Noetherian-ness passes
along the surjection `RingHom.fst : A × B → A`, and left self-injectivity by `MP_100001_P_80`. -/
theorem MP_100001_P_19 : MP_100001.{u} P_19 := by
  intro A B _ _ h
  obtain ⟨hn, hi⟩ := h
  have : IsNoetherianRing (A × B) := hn
  exact ⟨isNoetherianRing_of_surjective (A × B) A (RingHom.fst A B) Prod.fst_surjective,
    MP_100001_P_80 hi⟩

/-- **`MP_100001 P_18`** (Frobenius passes to direct factors).  The quasi-Frobenius conjunct is
`MP_100001_P_19`.  For the socle conjunct, a socle isomorphism `soc(R) ≅ R ⧸ J(R)` is the same as a
generator `x` with `R x = soc(R)` and `l(x) = J(R)` (`P18.exists_generator_of_socleEquiv`,
`P18.nonempty_socleEquiv_of_generator`).  If `x` is such a generator for `A × B`, then `x.1`
is one for `A`: `A x.1` is the image of `(A × B) x = soc A × soc B` under `RingHom.fst`, and
`a x.1 = 0 ↔ (a, 0) x = 0 ↔ (a, 0) ∈ J(A × B) = J(A) × J(B) ↔ a ∈ J(A)`. -/
theorem MP_100001_P_18 : MP_100001.{u} P_18 := by
  intro A B _ _ h
  obtain ⟨hqf, hsoc⟩ := h
  refine ⟨MP_100001_P_19 hqf, ?_⟩
  obtain ⟨x, hspan, hann⟩ := P18.exists_generator_of_socleEquiv hsoc
  refine P18.nonempty_socleEquiv_of_generator (x := x.1) ?_ fun a => ?_
  · rw [← map_fst_socle (B := B), ← hspan, Ideal.map_span, Set.image_singleton]
    rfl
  · have := hann (a, 0)
    rw [mem_jacobson_prod_iff] at this
    simp only [Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, zero_mul, Prod.fst_zero,
      Prod.snd_zero, and_true] at this
    rw [this]
    exact and_iff_left (Submodule.zero_mem _)

/-- **`MP_100001 P_78`** (left pseudo-Frobenius passes to direct factors): both conjuncts do, left
self-injectivity by `MP_100001_P_80` and left finite cogeneration by `MP_100001_P_103`. -/
theorem MP_100001_P_78 : MP_100001.{u} P_78 := by
  intro A B _ _ h
  exact ⟨MP_100001_P_80 h.1, MP_100001_P_103 h.2⟩

/-- **`MP_100001 P_179`** (left mininjective): lift `f : T → A` on a minimal left ideal `T` to
`T × 0 → A × B`, where `T × 0` is again minimal, and restrict an extension back to `A`. -/
theorem MP_100001_P_179 : MP_100001.{u} P_179 := by
  intro A B _ _ h T hT f
  have hT₁ : ∀ x ∈ Ideal.prod T (⊥ : Ideal B), x.1 ∈ T := fun x hx => ((Ideal.mem_prod _ _).mp hx).1
  have hT₂ : ∀ x ∈ T, ((x, 0) : A × B) ∈ Ideal.prod T (⊥ : Ideal B) := fun x hx =>
    (Ideal.mem_prod _ _).mpr ⟨hx, Submodule.zero_mem _⟩
  refine extends_of_liftHom f _ hT₁ hT₂ (h _ ?_ (liftHom f _ hT₁))
  rw [← Ideal.idealProdEquiv_symm_apply]
  exact (Ideal.idealProdEquiv (R := A) (S := B)).symm.isAtom_iff _ |>.mpr (isAtom_mk_bot hT)

end DartLean
