module

public import DartLean.Slop.FPF.PageSemiperfectFPF
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.CSContinuous.CSRegularClosureChain

@[expose] public section

universe u

namespace DartLean

/-! # Simple-injectivity and self-injectivity of semiperfect FPF rings

Everything is left-handed (left ideals, left modules, `P_79.left`, `P_107.left`).

* **`P_80_left_of_P_25_of_P_79_of_P_107_of_P_101`** (T_100542): semiperfect, left FPF, left
  simple-injective, essential left socle ⟹ left self-injective.
* **`P_107_left_of_P_25_of_P_79_left_right`** (T_100543): semiperfect, FPF on both sides ⟹ left
  simple-injective.

Both start from **Page's Theorem 2.1** (`PageFPF.exists_eq_span_singleton`, S. S. Page,
*Semiperfect FPF rings*, Proc. AMS 89 (1983) 395–401): in an injective hull `ι : R ↪ E`, every
f.g. `N ⊇ ι R` is `R d` with `x ↦ x d` injective.  Writing `ι 1 = c d`, right multiplication by
`c` is injective on `R`, and an element `u ∈ E` becomes `b d`.

* T_100542: if `u ∉ ι R`, then `c` has no left inverse; the inverse of `s ↦ s c` on the (finitely
  generated, by finite uniform dimension) socle `S` has semisimple image, so simple-injectivity
  extends it: `S (1 - c a) = 0`.  Essential socle puts `1 - c a` in `J(R)`
  (`mem_jacobson_of_mul_eq_zero`), so `c a`, hence (Dedekind-finiteness of `R/J`) `a c`, is a
  unit — a contradiction.
* T_100543, step 1 (`P_107_left_of_minInjective`): applying the same trick to `u = τ 1`, where
  `τ : R → E` extends `ι ∘ f`, turns any `f : I → R` with simple image `V` into `f(x) c = x b`, so
  simple-injectivity reduces to *min*-injectivity (extend `v c ↦ v` on the simple left ideal `V c`).
* T_100543, step 2: min-injectivity, following Camillo, *How injective is a semiperfect F.P.F. ring?*,
  Comm. Algebra 17 (1989) 1951–1954.  Fix local idempotents `εᵢ` with uniform `R εᵢ`.
  - **Camillo's conditions 1 and 2** (`exists_mul_of_not_iso_or_ker`): a map `σ` from
    `X ≤ R g` into `R e` is right multiplication if `R g ≇ R e` (condition 1,
    `exists_mul_of_not_iso`) or `σ` has a nonzero kernel (condition 2, Camillo p. 1953, there with
    `g = e`).  Extend to `τ : R → E(R e)`, `u = τ g`; if `u ∉ R e`, `U = R e + R u` is f.g.
    uniform and contains `R e`, so the FPF splitting makes `U ≅ R e`, and locality of `e R e`
    gives `e = c y` with `y` the image of `u`, `c ∈ e R g`.  Under condition 1 this splits `R e`
    off `R g`; under condition 2, uniformity of `R g` gives `0 ≠ s c = s' x₀` with `σ x₀ = 0`, so
    `s e = s c y = s' x₀ y = 0` and `s c = s e c = 0`.
  - **Same type** (`exists_mul_of_le_span`): an endomorphism `σ` of `S = soc(R e)`.  Pick
    representatives `T` of the isomorphism types, `e₀ = ∑_T εₕ`, and a generator `k = e' k` of `S`
    with `e' ∈ T`.  Right FPF applied to the cyclic right module `R / (k R + (1 - e₀) R)` gives a
    two-sided ideal `Y ≠ 0` with `e₀ Y ⊆ k R` (the faithful alternative makes `R e'` a summand of
    `R (e₀ - e')`, contradicting the choice of `T`).  Fullness of `e₀` gives `0 ≠ k s ∈ Y`, and
    condition 1 (or an isomorphism `R εₕ ≅ R e`) gives `S ⊆ Y`.  Then
    `σ k = e₀ σ k ∈ e₀ Y ⊆ k R`.
-/

namespace SPFPF

open FaithPage PageFPF MulOpposite

variable {R : Type u} [Ring R]

/-! ### Extending maps with finitely generated semisimple image -/

/-- **Simple-injective ⟹ "f.g.-semisimple-injective"**: a map from a left ideal into a finite sum
of simple left ideals extends. -/
theorem exists_mul_of_le_finset_sup (h : P_107.left R) (s : Finset (Ideal R))
    (hs : ∀ V ∈ s, IsAtom V) (I : Ideal R) (f : I →ₗ[R] R) (hf : LinearMap.range f ≤ s.sup id) :
    ∃ c : R, ∀ (x : R) (hx : x ∈ I), f ⟨x, hx⟩ = x * c := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨0, fun x hx => ?_⟩
    have : f ⟨x, hx⟩ ∈ (⊥ : Ideal R) := hf (LinearMap.mem_range_self f _)
    simpa using this
  | insert V s hV ih =>
    have hs' : ∀ W ∈ s, IsAtom W := fun W hW => hs W (Finset.mem_insert_of_mem hW)
    have hVat : IsAtom V := hs V (Finset.mem_insert_self V s)
    rw [Finset.sup_insert, id] at hf
    set W := s.sup id with hW
    by_cases hdisj : V ⊓ W = ⊥
    · obtain ⟨γ, hγr, hγV, hγW⟩ := exists_proj_of_disjoint hdisj
      have hmem : ∀ x, f x ∈ V ⊔ W := fun x => hf (LinearMap.mem_range_self f x)
      set f' : I →ₗ[R] ↥(V ⊔ W) := f.codRestrict (V ⊔ W) hmem
      set f₁ : I →ₗ[R] R := γ ∘ₗ f'
      have hsub : ∀ y : ↥(V ⊔ W), (y : R) - γ y ∈ W := by
        intro y
        obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.mp y.property
        have hy : y = (⟨v, Submodule.mem_sup_left hv⟩ : ↥(V ⊔ W)) +
            ⟨w, Submodule.mem_sup_right hw⟩ := Subtype.ext (by simp [hvw])
        rw [hy, map_add, hγV _ hv, hγW _ hw]
        simpa using hw
      set f₂ : I →ₗ[R] R := f - f₁
      have hf₂ : LinearMap.range f₂ ≤ s.sup id := by
        rintro _ ⟨x, rfl⟩
        exact hsub (f' x)
      obtain ⟨c₂, hc₂⟩ := ih hs' f₂ hf₂
      -- `f₁` has image `0` or `V`
      have hf₁ : LinearMap.range f₁ ≤ V := by
        rintro _ ⟨x, rfl⟩
        rw [← hγr]; exact LinearMap.mem_range_self γ _
      obtain ⟨c₁, hc₁⟩ : ∃ c₁ : R, ∀ (x : R) (hx : x ∈ I), f₁ ⟨x, hx⟩ = x * c₁ := by
        rcases hVat.le_iff.mp hf₁ with h0 | hV'
        · refine ⟨0, fun x hx => ?_⟩
          have : f₁ ⟨x, hx⟩ ∈ (⊥ : Ideal R) := h0 ▸ LinearMap.mem_range_self f₁ _
          simpa using this
        · refine (extends_iff_eq_mulRight f₁).mp (h I f₁ ?_)
          rw [isSimpleModule_iff_isAtom, hV']
          exact hVat
      refine ⟨c₁ + c₂, fun x hx => ?_⟩
      have h2 := hc₂ x hx
      have : f ⟨x, hx⟩ = f₁ ⟨x, hx⟩ + f₂ ⟨x, hx⟩ := by simp [f₂]
      rw [this, hc₁ x hx, h2, mul_add]
    · have hVW : V ≤ W := by
        have := hVat.le_iff.mp (inf_le_left : V ⊓ W ≤ V)
        rcases this with h0 | h1
        · exact absurd h0 hdisj
        · rw [← h1]; exact inf_le_right
      exact ih hs' f (hf.trans (sup_le hVW le_rfl))

/-! ### Finite uniform dimension and the socle -/

/-- A semiperfect left FPF ring has finite left uniform dimension. -/
theorem hasFiniteUniformDimension_self (h25 : P_25 R) (hFPF : P_79.{u}.left R) :
    HasFiniteUniformDimension R R := by
  obtain ⟨n, ε, hc, -, huni⟩ := exists_decomposition h25 hFPF
  exact (udim_of_isEssential hc huni (j := LinearMap.id) Function.injective_id
    (by rw [LinearMap.range_id]; exact isEssential_top)).1

/-- In a ring of finite left uniform dimension the left socle is a finite sum of simple left
ideals. -/
theorem exists_finset_atoms_sup_eq_socle (hdim : HasFiniteUniformDimension R R) :
    ∃ s : Finset (Ideal R), (∀ V ∈ s, IsAtom V) ∧ s.sup id = Ring.socle R := by
  classical
  have hS : sSup {a | a ≤ Ring.socle R ∧ IsAtom a} = Ring.socle R := by
    apply le_antisymm (sSup_le (by intro a ha; exact ha.1))
    rw [socle_eq_sSup_atoms]
    refine sSup_le fun a ha => le_sSup ⟨?_, ha⟩
    rw [← socle_eq_sSup_atoms]
    rw [socle_eq_sSup_atoms]
    exact le_sSup ha
  obtain ⟨t, hind, hsup, hat⟩ := exists_sSupIndep_of_sSup_atoms (Ring.socle R) hS
  have hfin : t.Finite := by
    by_contra hinf
    obtain ⟨F, hFt, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((udim R R).toNat + 1)
    have hi : iSupIndep ((↑) : t → Ideal R) := (sSupIndep_iff t).mp hind
    set F' : Finset t := F.subtype (· ∈ t)
    have hF'card : F'.card = F.card := by
      rw [Finset.card_subtype]
      congr 1
      exact Finset.filter_true_of_mem fun x hx => hFt hx
    have hch := hasIndepChain_finset hi F' (fun x _ => (hat x.property).ne_bot)
    have := (hasIndepChain_le_udim (hch.mono le_top)).trans (udim_eq_toNat hdim).le
    norm_cast at this
    omega
  refine ⟨hfin.toFinset, fun V hV => hat (hfin.mem_toFinset.mp hV), ?_⟩
  rw [Finset.sup_id_eq_sSup, Set.Finite.coe_toFinset, hsup]

/-! ### Radical facts for semiperfect rings -/

/-- In a semiperfect ring, an element killed (on the right) by an essential left ideal lies in
`J(R)`: otherwise the right ideal `z R` contains a nonzero idempotent `e`, and `W ∩ R e = 0`. -/
theorem mem_jacobson_of_mul_eq_zero (h25 : P_25 R) {W : Ideal R} (hW : IsEssential W) {z : R}
    (hz : ∀ w ∈ W, w * z = 0) : z ∈ Ring.jacobson R := by
  by_contra hzJ
  obtain ⟨f, hfI, hfi, hfix⟩ := MinInjKasch.exists_isIdempotentElem_mem (P_25.symmetric h25)
    (Ideal.span {op z})
  have hzf := hfix (op z) (Ideal.subset_span rfl)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hfI
  set e : R := unop f with he
  have hez : e = z * unop a := by rw [he, ← ha]; rfl
  have hei : IsIdempotentElem e := by
    change unop f * unop f = unop f
    rw [← unop_mul, hfi.eq]
  have he0 : e ≠ 0 := by
    intro h0
    have hf0 : f = 0 := by rw [← op_unop f, ← he, h0, op_zero]
    rw [hf0, mul_zero, sub_zero] at hzf
    exact hzJ (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp hzf)
  have hspan : (Ideal.span {e} : Ideal R) ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (hW _ hspan)
  apply hx0
  have h1 : x * e = x := (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp (Submodule.mem_inf.mp hx).2
  rw [← h1, hez, ← mul_assoc, hz x (Submodule.mem_inf.mp hx).1, zero_mul]

/-- A semiperfect (indeed semilocal) ring is Dedekind-finite modulo `J`: `c a ≡ 1` forces `a c` to
be a unit. -/
theorem isUnit_mul_of_sub_mem_jacobson (h25 : P_25 R) {c a : R}
    (h : 1 - c * a ∈ Ring.jacobson R) : IsUnit (a * c) := by
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := h25.1
  set π := Ideal.Quotient.mk (Ring.jacobson R)
  have h1 : π c * π a = 1 := by
    rw [← map_mul, ← map_one π, eq_comm, Ideal.Quotient.eq]; exact h
  have h2 : π a * π c = 1 := mul_eq_one_comm.mp h1
  have h3 : a * c - 1 ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq, map_mul, h2, map_one]
  have := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.1 h3) 1
  simpa using this

/-! ### Page's theorem in element form -/

/-- **Page's Theorem 2.1, element form.**  For an injective hull `ι : R ↪ E` of a semiperfect left
FPF ring and any `u ∈ E`, there are `c b : R` and `d ∈ E` with `x ↦ x d` injective, `ι 1 = c d`
and `u = b d`.  Consequently right multiplication by `c` is injective, and if `u ∉ ι R` then `c`
has no left inverse. -/
theorem exists_page (h25 : P_25 R) (hFPF : P_79.{u}.left R) {E : Type u} [AddCommGroup E]
    [Module R E] {ι : R →ₗ[R] E} (hhull : IsInjectiveHull ι) (u : E) :
    ∃ (c b : R) (d : E), (∀ x : R, x • d = 0 → x = 0) ∧ ι 1 = c • d ∧ u = b • d ∧
      (∀ x : R, x * c = 0 → x = 0) ∧ ((∃ a : R, a * c = 1) → u ∈ LinearMap.range ι) := by
  set N : Submodule R E := LinearMap.range ι ⊔ Submodule.span R {u}
  have hNfg : N.FG := by
    refine Submodule.FG.sup ?_ (Submodule.fg_span_singleton u)
    rw [LinearMap.range_eq_map]
    exact Submodule.FG.map _ Module.Finite.fg_top
  obtain ⟨d, -, hNd, htf⟩ := exists_eq_span_singleton h25 hFPF hhull.injective_map
    hhull.essential_range hNfg le_sup_left
  have h1 : ι 1 ∈ Submodule.span R {d} := hNd ▸ Submodule.mem_sup_left ⟨1, rfl⟩
  have hu : u ∈ Submodule.span R {d} :=
    hNd ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hu
  refine ⟨c, b, d, htf, hc.symm, hb.symm, fun x hx => ?_, fun ⟨a, ha⟩ => ?_⟩
  · apply hhull.injective_map
    rw [map_zero, show x = x • (1 : R) by simp, map_smul, ← hc, smul_smul, hx, zero_smul]
  · have hd : d = ι a := by
      rw [show a = a • (1 : R) by simp, map_smul, ← hc, smul_smul, ha, one_smul]
    have : N ≤ LinearMap.range ι := by
      rw [hNd, Submodule.span_le, Set.singleton_subset_iff, hd]
      exact ⟨a, rfl⟩
    exact this (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))

theorem mulRight_comp_injective (S : Ideal R) {c : R} (hc : ∀ x ∈ S, x * c = 0 → x = 0) :
    Function.Injective (LinearMap.toSpanSingleton R R c ∘ₗ S.subtype) := fun x y hxy =>
  Subtype.ext (by
    have : ((x : R) - y) * c = 0 := by
      have h' : (x : R) * c = (y : R) * c := by simpa using hxy
      rw [sub_mul, h', sub_self]
    exact sub_eq_zero.mp (hc _ (S.sub_mem x.property y.property) this))

/-- Right multiplication by `c`, injective on the left ideal `S`, as an isomorphism of `S` onto
the left ideal `S c`. -/
noncomputable def mulEquiv (S : Ideal R) {c : R} (hc : ∀ x ∈ S, x * c = 0 → x = 0) :
    S ≃ₗ[R] ↥(LinearMap.range (LinearMap.toSpanSingleton R R c ∘ₗ S.subtype)) :=
  LinearEquiv.ofInjective _ (mulRight_comp_injective S hc)

theorem mulEquiv_symm_apply (S : Ideal R) {c : R} (hc : ∀ x ∈ S, x * c = 0 → x = 0) {s : R}
    (hs : s ∈ S) (h : s * c ∈ LinearMap.range (LinearMap.toSpanSingleton R R c ∘ₗ S.subtype)) :
    (mulEquiv S hc).symm ⟨s * c, h⟩ = ⟨s, hs⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  exact Subtype.ext (by simp [mulEquiv])

theorem mul_mem_range (S : Ideal R) (c : R) {s : R} (hs : s ∈ S) :
    s * c ∈ LinearMap.range (LinearMap.toSpanSingleton R R c ∘ₗ S.subtype) :=
  ⟨⟨s, hs⟩, by simp⟩

/-- The inverse of an injective right multiplication `s ↦ s c` on a left ideal `S`, as a map from
the left ideal `S c` back to `R`, with image `S`. -/
noncomputable def invMul (S : Ideal R) {c : R} (hc : ∀ x ∈ S, x * c = 0 → x = 0) :
    ↥(LinearMap.range (LinearMap.toSpanSingleton R R c ∘ₗ S.subtype)) →ₗ[R] R :=
  S.subtype ∘ₗ (mulEquiv S hc).symm.toLinearMap

theorem invMul_apply (S : Ideal R) {c : R} (hc : ∀ x ∈ S, x * c = 0 → x = 0) {s : R}
    (hs : s ∈ S) (h : s * c ∈ LinearMap.range (LinearMap.toSpanSingleton R R c ∘ₗ S.subtype)) :
    invMul S hc ⟨s * c, h⟩ = s := by
  simp [invMul, mulEquiv_symm_apply S hc hs h]

theorem range_invMul (S : Ideal R) {c : R} (hc : ∀ x ∈ S, x * c = 0 → x = 0) :
    LinearMap.range (invMul S hc) = S := by
  unfold invMul
  rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

/-! ### T_100542 -/

/-- **T_100542, left-handed core**: a semiperfect, left FPF, left simple-injective ring with essential
left socle is left self-injective. -/
theorem P_80_left_of_P_25_of_P_79_of_P_107_of_P_101 (h25 : P_25 R) (hFPF : P_79.{u}.left R)
    (h107 : P_107.left R) (h101 : P_101.left R) : P_80.left R := by
  obtain ⟨E, _, _, ι, hhull⟩ := exists_isInjectiveHull (R := R) R
  by_cases hsurj : Function.Surjective ι
  · exact injective_of_linearEquiv
      (LinearEquiv.ofBijective ι ⟨hhull.injective_map, hsurj⟩).symm hhull.injective_module
  exfalso
  obtain ⟨u, hu⟩ : ∃ u, u ∉ LinearMap.range ι := by
    by_contra h
    push Not at h
    exact hsurj fun y => h y
  obtain ⟨c, -, -, -, -, -, hreg, hnl⟩ := exists_page h25 hFPF hhull u
  obtain ⟨s, hs, hsS⟩ := exists_finset_atoms_sup_eq_socle (hasFiniteUniformDimension_self h25 hFPF)
  obtain ⟨a, ha⟩ := exists_mul_of_le_finset_sup h107 s hs _
    (invMul (Ring.socle R) fun x _ => hreg x)
    (by rw [range_invMul, hsS])
  have hS : ∀ w ∈ Ring.socle R, w * (1 - c * a) = 0 := by
    intro w hw
    have hmem : w * c ∈ LinearMap.range (LinearMap.toSpanSingleton R R c ∘ₗ
        (Ring.socle R).subtype) := ⟨⟨w, hw⟩, by simp⟩
    have := ha (w * c) hmem
    rw [invMul_apply _ (fun x _ => hreg x) hw] at this
    rw [mul_sub, mul_one, ← mul_assoc, ← this, sub_self]
  have hJ := mem_jacobson_of_mul_eq_zero h25 h101 hS
  obtain ⟨v, hv⟩ := (isUnit_mul_of_sub_mem_jacobson h25 hJ).exists_left_inv
  exact hu (hnl ⟨v * a, by rw [mul_assoc, hv]⟩)

/-! ### T_100543, step 1: min-injective ⟹ simple-injective -/

/-- **Over a semiperfect left FPF ring, min-injective ⟹ simple-injective.**  Extend `ι ∘ f` to
`τ : R → E` and apply Page's theorem to `u = τ 1`: `f(x) c = x b`.  The map `v c ↦ v` on the
simple left ideal `V c` (`V` the image of `f`) is `y ↦ y a`, so `f(x) = f(x) c a = x b a`. -/
theorem P_107_left_of_minInjective (h25 : P_25 R) (hFPF : P_79.{u}.left R)
    (hmin : P_179.left R) : P_107.left R := by
  intro I f hsimple
  obtain ⟨E, _, _, ι, hhull⟩ := exists_isInjectiveHull (R := R) R
  have : Module.Injective R E := hhull.injective_module
  obtain ⟨τ, hτ⟩ := Module.Baer.of_injective this I (ι ∘ₗ f)
  obtain ⟨c, b, d, htf, h1, hu, hreg, -⟩ := exists_page h25 hFPF hhull (τ 1)
  -- `f x * c = x * b`
  have hfx : ∀ (x : R) (hx : x ∈ I), f ⟨x, hx⟩ * c = x * b := by
    intro x hx
    rw [← sub_eq_zero]
    apply htf
    rw [sub_smul, sub_eq_zero, ← smul_smul, ← h1, ← smul_smul, ← hu, ← map_smul, smul_eq_mul,
      mul_one, ← map_smul, smul_eq_mul, mul_one, ← LinearMap.comp_apply, ← hτ x hx]
  set V := LinearMap.range f
  have hK : IsSimpleModule R ↥(LinearMap.range (LinearMap.toSpanSingleton R R c ∘ₗ V.subtype)) :=
    IsSimpleModule.congr (mulEquiv V fun x _ => hreg x).symm
  obtain ⟨a, ha⟩ :=
    MinInjKasch.P_179_left_iff_exists_mul.1 hmin _ hK (invMul V fun x _ => hreg x)
  refine (extends_iff_eq_mulRight f).mpr ⟨b * a, fun x hx => ?_⟩
  have hV : f ⟨x, hx⟩ ∈ V := LinearMap.mem_range_self f _
  have hmem : f ⟨x, hx⟩ * c ∈ LinearMap.range (LinearMap.toSpanSingleton R R c ∘ₗ V.subtype) :=
    ⟨⟨_, hV⟩, by simp⟩
  have := ha _ hmem
  rw [invMul_apply _ (fun x _ => hreg x) hV] at this
  rw [this, hfx x hx, mul_assoc]

/-! ### T_100543, step 2a: Camillo's condition 1 -/

section Camillo

variable {n : ℕ} {ε : Fin n → R}

/-- Inside an injective hull of a uniform module `A`, any two nonzero submodules of a submodule
`U` containing `A` meet. -/
theorem inf_ne_bot_of_hull {A : Type u} [AddCommGroup A] [Module R A]
    (hA : IsUniformSubmodule (⊤ : Submodule R A)) {E : Type u} [AddCommGroup E] [Module R E]
    {ι : A →ₗ[R] E} (hhull : IsInjectiveHull ι) {U : Submodule R E}
    (hU : LinearMap.range ι ≤ U) {K L : Submodule R U} (hK : K ≠ ⊥) (hL : L ≠ ⊥) :
    K ⊓ L ≠ ⊥ := by
  set f0 : A →ₗ[R] U := LinearMap.codRestrict U ι fun a => hU ⟨a, rfl⟩
  have hpull : ∀ K : Submodule R U, K ≠ ⊥ → K.comap f0 ≠ ⊥ := by
    intro K hK
    obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).mp hK
    have hx0' : (x : E) ≠ 0 := fun h => hx0 (Subtype.ext h)
    obtain ⟨r, hr0, ⟨a, ha⟩⟩ := exists_smul_mem_of_isEssentialIn
      (isEssentialIn_top_iff.mpr hhull.essential_range) Submodule.mem_top hx0'
    refine (Submodule.ne_bot_iff _).mpr ⟨a, ?_, fun h => hr0 (by rw [← ha, h, map_zero])⟩
    have : f0 a = r • x := Subtype.ext (by simpa [f0] using ha)
    change f0 a ∈ K
    rw [this]; exact K.smul_mem r hxK
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp
    (hA.2 _ _ le_top le_top (hpull K hK) (hpull L hL))
  refine (Submodule.ne_bot_iff _).mpr ⟨f0 a, ⟨ha.1, ha.2⟩, fun h => ha0 ?_⟩
  apply hhull.injective_map
  rw [map_zero]
  exact congrArg Subtype.val h

/-- **Camillo's conditions 1 and 2** (V. Camillo, *How injective is a semiperfect F.P.F. ring?*,
Comm. Algebra 17 (1989) 1951–1954): over a left FPF ring, presented by complete orthogonal local
idempotents with uniform principal left ideals, a map `σ` from a left ideal `X ≤ R εⱼ` into `R εᵢ`
is right multiplication, provided `R εᵢ ≇ R εⱼ` (condition 1) or `σ` has a nonzero kernel
(condition 2, stated by Camillo for `j = i`; the argument works for any `j`). -/
theorem exists_mul_of_not_iso_or_ker (hFPF : P_79.{u}.left R)
    (hc : CompleteOrthogonalIdempotents ε) (hloc : ∀ j, IsLocalIdempotent (ε j))
    (huni : ∀ i, IsUniformSubmodule (Ideal.span {ε i} : Submodule R R)) (i j : Fin n)
    (X : Ideal R) (hX : X ≤ Ideal.span {ε j}) (σ : X →ₗ[R] R)
    (hσ : LinearMap.range σ ≤ Ideal.span {ε i})
    (h : (¬ Nonempty (↥(Ideal.span ({ε i} : Set R)) ≃ₗ[R] ↥(Ideal.span ({ε j} : Set R)))) ∨
      ∃ x₀, ∃ hx₀ : x₀ ∈ X, x₀ ≠ 0 ∧ σ ⟨x₀, hx₀⟩ = 0) :
    ∃ a : R, ∀ (x : R) (hx : x ∈ X), σ ⟨x, hx⟩ = x * a := by
  set e := ε i with he_def
  set g := ε j with hg_def
  have hei : IsIdempotentElem e := hc.idem i
  have hgi : IsIdempotentElem g := hc.idem j
  set Pe := ↥(Ideal.span ({e} : Set R))
  set ee : Pe := ⟨e, Ideal.mem_span_singleton_self e⟩
  have hPe : ∀ p : Pe, p = (p : R) • ee := fun p =>
    Subtype.ext (by change (p : R) = (p : R) * e; exact ((TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp p.property).symm)
  obtain ⟨E, _, _, ιe, hhull⟩ := exists_isInjectiveHull (R := R) Pe
  set σ' : X →ₗ[R] Pe := σ.codRestrict _ fun x => hσ (LinearMap.mem_range_self σ x)
  obtain ⟨τ, hτ⟩ := Module.Baer.of_injective hhull.injective_module X (ιe ∘ₗ σ')
  set u := τ g
  have hxu : ∀ (x : R) (hx : x ∈ X), ιe (σ' ⟨x, hx⟩) = x • u := by
    intro x hx
    have hxg : x * g = x := (TauCeti.mem_span_singleton_iff_mul_eq_self hgi).mp (hX hx)
    rw [← LinearMap.comp_apply, ← hτ x hx]
    conv_lhs => rw [← hxg]
    rw [← smul_eq_mul, map_smul]
  have hgu : g • u = u := by
    change g • τ g = τ g
    rw [← map_smul, smul_eq_mul, hgi.eq]
  by_cases hu : u ∈ LinearMap.range ιe
  · obtain ⟨w, hw⟩ := hu
    refine ⟨w, fun x hx => ?_⟩
    have : σ' ⟨x, hx⟩ = x • w := hhull.injective_map (by rw [hxu x hx, map_smul, hw])
    exact congrArg Subtype.val this
  exfalso
  set U : Submodule R E := LinearMap.range ιe ⊔ Submodule.span R {u}
  have hUle : LinearMap.range ιe ≤ U := le_sup_left
  have : Module.Finite R Pe := Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton e)
  have : Module.Finite R U := by
    refine Module.Finite.iff_fg.mpr (Submodule.FG.sup ?_ (Submodule.fg_span_singleton u))
    rw [LinearMap.range_eq_map]
    exact Submodule.FG.map _ Module.Finite.fg_top
  set f0 : Pe →ₗ[R] U := LinearMap.codRestrict U ιe fun a => hUle ⟨a, rfl⟩
  have hf0 : Function.Injective f0 := fun a b h => hhull.injective_map (congrArg Subtype.val h)
  obtain ⟨θ, ρ, hρθ⟩ := exists_split_of_injective hFPF hc hloc i f0 hf0
  have huniPe : IsUniformSubmodule (⊤ : Submodule R Pe) := isUniformSubmodule_top_span (huni i)
  -- `ρ` is injective
  have hρinj : Function.Injective ρ := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hker
    have hθ0 : LinearMap.range θ ≠ ⊥ := by
      intro h0
      have : θ ee ∈ LinearMap.range θ := LinearMap.mem_range_self θ ee
      rw [h0, Submodule.mem_bot] at this
      have h2 := hρθ ee
      rw [this, map_zero] at h2
      exact (hloc i).ne_zero (congrArg Subtype.val h2).symm
    obtain ⟨y, ⟨hyk, ⟨x, rfl⟩⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp
      (inf_ne_bot_of_hull huniPe hhull hUle hker hθ0)
    apply hy0
    have hyk' : ρ (θ x) = 0 := hyk
    rw [hρθ] at hyk'
    rw [hyk', map_zero]
  set Uu : U := ⟨u, Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)⟩
  set z : R := (ρ (f0 ee) : R)
  set y : R := (ρ Uu : R)
  have hρf0 : ∀ p : Pe, ρ (f0 p) = (p : R) • ρ (f0 ee) := by
    intro p; conv_lhs => rw [hPe p]
    rw [map_smul, map_smul]
  -- `e = p z + r y`
  obtain ⟨p, r, hpr⟩ : ∃ (p : Pe) (r : R), e = (p : R) * z + r * y := by
    have hmem : (θ ee : E) ∈ U := (θ ee).property
    obtain ⟨a, ⟨p, rfl⟩, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hb
    have hθ : θ ee = f0 p + r • Uu := Subtype.ext (by simp [f0, Uu, hab])
    refine ⟨p, r, ?_⟩
    have := congrArg Subtype.val (hρθ ee)
    rw [hθ, map_add, map_smul, hρf0] at this
    simpa [z, y, ee] using this.symm
  have hz : z * e = z := (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp (ρ (f0 ee)).property
  have hy : y * e = y := (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp (ρ Uu).property
  set A1 := e * p * z
  set A2 := e * r * y
  have hA : e = A1 + A2 := by
    calc e = e * e := hei.eq.symm
      _ = e * ((p : R) * z + r * y) := by rw [← hpr]
      _ = A1 + A2 := by simp only [A1, A2, mul_add, mul_assoc]
  have hA1l : e * A1 = A1 := by simp only [A1, ← mul_assoc, hei.eq]
  have hA1r : A1 * e = A1 := by simp only [A1, mul_assoc, hz]
  have hA2l : e * A2 = A2 := by simp only [A2, ← mul_assoc, hei.eq]
  have hA2r : A2 * e = A2 := by simp only [A2, mul_assoc, hy]
  rcases (hloc i).mem_jacobson_or_isUnit A1 hA1l hA1r with hJ1 | ⟨b, -, -, -, hb⟩
  · rcases (hloc i).mem_jacobson_or_isUnit A2 hA2l hA2r with hJ2 | ⟨b, heb, -, -, hb⟩
    · have : e ∈ Ring.jacobson R := by rw [hA]; exact Ideal.add_mem _ hJ1 hJ2
      exact (hloc i).not_mem_jacobson this
    · have hgUu : g • Uu = Uu := Subtype.ext (by simpa [Uu] using hgu)
      rcases h with hnot | ⟨x₀, hx₀X, hx₀, hσx₀⟩
      · -- condition 1: `R e` splits off `R g`
        set t : R := b * e * r * g
        have ht : t * g = t := by simp only [t, mul_assoc, hgi.eq]
        set α : Pe →ₗ[R] ↥(Ideal.span ({g} : Set R)) := mulRightMap ht hgi
        set β : ↥(Ideal.span ({g} : Set R)) →ₗ[R] Pe :=
          ρ ∘ₗ LinearMap.toSpanSingleton R U Uu ∘ₗ (Ideal.span ({g} : Set R)).subtype
        have hβα : ∀ x, β (α x) = x := by
          intro x
          apply Subtype.ext
          have h1 : (x : R) * t = ((x : R) * b * e * r) * g := by simp only [t, mul_assoc]
          change (ρ (((x : R) * t) • Uu) : R) = x
          rw [h1, ← smul_smul, hgUu, map_smul]
          change (x : R) * b * e * r * y = x
          have : (x : R) * b * e * r * y = (x : R) * (b * A2) := by simp only [A2, mul_assoc]
          rw [this, hb]
          exact (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp x.property
        exact hnot (nonempty_linearEquiv_of_split (hloc i) (hloc j) α β hβα)
      · -- condition 2, Camillo's annihilator argument: `c y = e` with `c ∈ e R g`, `x₀ y = 0`
        rw [← he_def] at heb hb
        have hgy : g * y = y := by
          change g * (ρ Uu : R) = ρ Uu
          rw [← smul_eq_mul, ← Submodule.coe_smul, ← map_smul, hgUu]
        have hx₀y : x₀ * y = 0 := by
          have hx₀u : x₀ • u = 0 := by
            rw [← hxu x₀ hx₀X]
            have : σ' ⟨x₀, hx₀X⟩ = 0 := Subtype.ext hσx₀
            rw [this, map_zero]
          have : x₀ • Uu = 0 := Subtype.ext (by simpa [Uu] using hx₀u)
          change x₀ * (ρ Uu : R) = 0
          rw [← smul_eq_mul, ← Submodule.coe_smul, ← map_smul, this, map_zero,
            Submodule.coe_zero]
        set c : R := b * e * r * g
        have hcy : c * y = e := by
          calc c * y = b * (e * r * (g * y)) := by simp only [c, mul_assoc]
            _ = e := by rw [hgy]; exact hb
        have hcg : c * g = c := by simp only [c, mul_assoc, hgi.eq]
        have hec : e * c = c := by
          calc e * c = (e * b) * e * r * g := by simp only [c, mul_assoc]
            _ = c := by rw [heb]
        have hc0 : c ≠ 0 := fun h => (hloc i).ne_zero (show e = 0 by rw [← hcy, h, zero_mul])
        have hcle : Ideal.span {c} ≤ Ideal.span {g} := (Ideal.span_le).mpr
          (Set.singleton_subset_iff.mpr ((TauCeti.mem_span_singleton_iff_mul_eq_self hgi).mpr hcg))
        have hx₀le : Ideal.span {x₀} ≤ Ideal.span {g} :=
          (Ideal.span_le).mpr (Set.singleton_subset_iff.mpr (hX hx₀X))
        obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp
          ((huni j).2 (Ideal.span {c}) (Ideal.span {x₀}) hcle hx₀le
            (fun h => hc0 (Ideal.span_singleton_eq_bot.mp h))
            (fun h => hx₀ (Ideal.span_singleton_eq_bot.mp h)))
        obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp hw).1
        obtain ⟨s', hs'⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp hw).2
        have hse : s * e = 0 := by
          calc s * e = s * c * y := by rw [mul_assoc, hcy]
            _ = s' * (x₀ * y) := by rw [← hs', mul_assoc]
            _ = 0 := by rw [hx₀y, mul_zero]
        apply hw0
        rw [← hec, ← mul_assoc, hse, zero_mul]
  · -- `u` lies in `R e`
    apply hu
    set q : R := b * e * p
    have hq : ρ (f0 (q • ee)) = ee := by
      apply Subtype.ext
      rw [map_smul, map_smul]
      change b * e * (p : R) * z = e
      rw [show b * e * (p : R) * z = b * A1 by simp only [A1, mul_assoc]]
      exact hb
    have hyU : ρ Uu = ρ (f0 ((y * q) • ee)) := by
      rw [← smul_smul, map_smul, map_smul, hq]
      exact Subtype.ext (by change y = y * e; exact hy.symm)
    have := hρinj hyU
    exact ⟨(y * q) • ee, congrArg Subtype.val this.symm⟩

/-- **Camillo's condition 1** (Camillo 1989): over a left FPF ring, presented by complete
orthogonal local idempotents with uniform principal left ideals, a map from a left ideal
`X ≤ R εⱼ` into `R εᵢ ≇ R εⱼ` is right multiplication. -/
theorem exists_mul_of_not_iso (hFPF : P_79.{u}.left R) (hc : CompleteOrthogonalIdempotents ε)
    (hloc : ∀ j, IsLocalIdempotent (ε j))
    (huni : ∀ i, IsUniformSubmodule (Ideal.span {ε i} : Submodule R R)) (i j : Fin n)
    (hnot : ¬ Nonempty (↥(Ideal.span ({ε i} : Set R)) ≃ₗ[R] ↥(Ideal.span ({ε j} : Set R))))
    (X : Ideal R) (hX : X ≤ Ideal.span {ε j}) (σ : X →ₗ[R] R)
    (hσ : LinearMap.range σ ≤ Ideal.span {ε i}) :
    ∃ a : R, ∀ (x : R) (hx : x ∈ X), σ ⟨x, hx⟩ = x * a :=
  exists_mul_of_not_iso_or_ker hFPF hc hloc huni i j X hX σ hσ (Or.inl hnot)

end Camillo

/-! ### T_100543, step 2b: the same-type case -/

section SameType

variable {n : ℕ} {ε : Fin n → R}

/-- Elements implementing an isomorphism `R a ≅ R b` of principal left ideals: `p ∈ R b`,
`q ∈ R a`, and `x ↦ x p q` is the identity on `R a`. -/
theorem exists_mul_of_linearEquiv {a b : R} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (φ : ↥(Ideal.span ({a} : Set R)) ≃ₗ[R] ↥(Ideal.span ({b} : Set R))) :
    ∃ p q : R, p * b = p ∧ q * a = q ∧ (∀ x : R, x * a = x → x * p * q = x) := by
  set p : R := (φ ⟨a, Ideal.mem_span_singleton_self a⟩ : R)
  set q : R := (φ.symm ⟨b, Ideal.mem_span_singleton_self b⟩ : R)
  refine ⟨p, q, (TauCeti.mem_span_singleton_iff_mul_eq_self hb).mp (φ _).property, (TauCeti.mem_span_singleton_iff_mul_eq_self ha).mp (φ.symm _).property, fun x hx => ?_⟩
  have hxa : x ∈ Ideal.span ({a} : Set R) := (TauCeti.mem_span_singleton_iff_mul_eq_self ha).mpr hx
  have h1 : (φ ⟨x, hxa⟩ : R) = x * p := by
    have : (⟨x, hxa⟩ : ↥(Ideal.span ({a} : Set R))) = x • ⟨a, Ideal.mem_span_singleton_self a⟩ :=
      Subtype.ext (by change x = x * a; exact hx.symm)
    rw [this, map_smul]; rfl
  have hyb : x * p ∈ Ideal.span ({b} : Set R) := h1 ▸ (φ _).property
  have h2 : (φ.symm ⟨x * p, hyb⟩ : R) = x * p * q := by
    have : (⟨x * p, hyb⟩ : ↥(Ideal.span ({b} : Set R))) = (x * p) • ⟨b, Ideal.mem_span_singleton_self b⟩ :=
      Subtype.ext (by change x * p = x * p * b; exact ((TauCeti.mem_span_singleton_iff_mul_eq_self hb).mp hyb).symm)
    rw [this, map_smul]; rfl
  rw [← h2]
  have : (⟨x * p, hyb⟩ : ↥(Ideal.span ({b} : Set R))) = φ ⟨x, hxa⟩ := Subtype.ext h1.symm
  rw [this, LinearEquiv.symm_apply_apply]

/-- A set `T` of representatives of the isomorphism types of the `R εᵢ`. -/
theorem exists_reps (ε : Fin n → R) :
    ∃ T : Finset (Fin n),
      (∀ j, ∃ h ∈ T,
        Nonempty (↥(Ideal.span ({ε j} : Set R)) ≃ₗ[R] ↥(Ideal.span ({ε h} : Set R)))) ∧
      (∀ h ∈ T, ∀ h' ∈ T, h ≠ h' →
        ¬ Nonempty (↥(Ideal.span ({ε h} : Set R)) ≃ₗ[R] ↥(Ideal.span ({ε h'} : Set R)))) := by
  classical
  let rel : Fin n → Fin n → Prop := fun a b =>
    Nonempty (↥(Ideal.span ({ε a} : Set R)) ≃ₗ[R] ↥(Ideal.span ({ε b} : Set R)))
  have hsymm : ∀ {a b}, rel a b → rel b a := fun ⟨e⟩ => ⟨e.symm⟩
  have htrans : ∀ {a b c}, rel a b → rel b c → rel a c := fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩
  refine ⟨Finset.univ.filter fun j => ∀ j' < j, ¬ rel j' j, fun j => ?_, ?_⟩
  · have hne : (Finset.univ.filter fun j' => rel j' j).Nonempty :=
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨LinearEquiv.refl _ _⟩⟩⟩
    obtain ⟨h₀, hh₀, hmin⟩ : ∃ h₀ ∈ Finset.univ.filter fun j' => rel j' j,
        ∀ j' ∈ Finset.univ.filter fun j' => rel j' j, h₀ ≤ j' :=
      ⟨_, Finset.min'_mem _ hne, fun j' hj' => Finset.min'_le _ j' hj'⟩
    have hh : rel h₀ j := (Finset.mem_filter.mp hh₀).2
    refine ⟨h₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j' hj' hrel => ?_⟩, hsymm hh⟩
    have hj'j : rel j' j := htrans hrel hh
    have : h₀ ≤ j' := hmin j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'j⟩)
    exact absurd hj' (not_lt.mpr this)
  · intro h hh h' hh' hne hrel
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (Finset.mem_filter.mp hh').2 h hlt hrel
    · exact (Finset.mem_filter.mp hh).2 h' hlt (hsymm hrel)

/-- **The faithful alternative is impossible.**  With `e₀ = ∑_T εₕ` and `e' = ε b` (`b ∈ T`), a
relation `∑ αₗ xₗ = 1` with `αₗ k = 0` (`k = e' k ≠ 0`) and `αₗ e₀ = αₗ` makes `R e'` a summand
of `R (e₀ - e')`, hence isomorphic to some `R εₕ` with `h ∈ T ∖ {b}`. -/
theorem false_of_trace (hc : CompleteOrthogonalIdempotents ε)
    (hloc : ∀ j, IsLocalIdempotent (ε j)) {T : Finset (Fin n)}
    (hT : ∀ h ∈ T, ∀ h' ∈ T, h ≠ h' →
        ¬ Nonempty (↥(Ideal.span ({ε h} : Set R)) ≃ₗ[R] ↥(Ideal.span ({ε h'} : Set R))))
    {b : Fin n} (hb : b ∈ T) {k : R} (hk0 : k ≠ 0) (hkb : ε b * k = k)
    {m : ℕ} (α x : Fin m → R) (hsum : ∑ l, α l * x l = 1) (hαk : ∀ l, α l * k = 0)
    (hαe : ∀ l, α l * (∑ h ∈ T, ε h) = α l) : False := by
  classical
  set e₀ := ∑ h ∈ T, ε h with he₀_def
  set e' := ε b with he'_def
  have he' : IsIdempotentElem e' := hc.idem b
  obtain ⟨hTl, hTr, he₀⟩ := sum_subset_props hc T
  have he'e₀ : e' * e₀ = e' := hTl b hb
  have he₀e' : e₀ * e' = e' := hTr b hb
  set f := e₀ - e' with hf_def
  have hf : IsIdempotentElem f := by
    change (e₀ - e') * (e₀ - e') = e₀ - e'
    rw [sub_mul, mul_sub, mul_sub, he₀.eq, he₀e', he'e₀, he'.eq]; abel
  have hfsum : ∑ h ∈ T.erase b, ε h = f := Finset.sum_erase_eq_sub hb
  have hcorner : ∀ l, e' * α l * e' ∈ Ring.jacobson R := by
    intro l
    rcases (hloc b).mem_jacobson_or_isUnit (e' * α l * e')
        (by rw [← mul_assoc, ← mul_assoc, he'.eq]) (by rw [mul_assoc, he'.eq])
      with h | ⟨w, -, -, -, hw⟩
    · exact h
    · exfalso
      apply hk0
      calc k = e' * k := hkb.symm
        _ = w * (e' * α l * e') * k := by rw [hw]
        _ = w * e' * (α l * (e' * k)) := by noncomm_ring
        _ = 0 := by rw [hkb, hαk, mul_zero]
  set z : Fin m → R := fun l => e' * α l * f * x l * e'
  have hαsplit : ∀ l, α l = α l * e' + α l * f := by
    intro l
    rw [hf_def, mul_sub, add_sub_cancel, hαe l]
  have hdecomp : e' = ∑ l, (e' * α l * e') * (x l * e') + ∑ l, z l := by
    rw [← Finset.sum_add_distrib]
    calc e' = e' * 1 * e' := by rw [mul_one, he'.eq]
      _ = ∑ l, e' * (α l * x l) * e' := by rw [← hsum, Finset.mul_sum, Finset.sum_mul]
      _ = _ := Finset.sum_congr rfl fun l _ => by
          conv_lhs => rw [hαsplit l]
          simp only [z]
          noncomm_ring
  obtain ⟨l, hl⟩ : ∃ l, z l ∉ Ring.jacobson R := by
    by_contra hno
    push Not at hno
    apply (hloc b).not_mem_jacobson
    change e' ∈ _
    rw [hdecomp]
    exact add_mem (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hcorner l))
      (Ideal.sum_mem _ fun l _ => hno l)
  have hzl : e' * z l = z l := by simp only [z, ← mul_assoc, he'.eq]
  have hzr : z l * e' = z l := by simp only [z, mul_assoc, he'.eq]
  rcases (hloc b).mem_jacobson_or_isUnit (z l) hzl hzr with h | ⟨w, -, -, -, hw⟩
  · exact hl h
  have hfi' : IsIdempotentElem (∑ h ∈ T.erase b, ε h) := hfsum ▸ hf
  have ht : w * e' * α l * f * (∑ h ∈ T.erase b, ε h) = w * e' * α l * f := by
    rw [hfsum, mul_assoc, hf.eq]
  have ht' : f * x l * e' * e' = f * x l * e' := by rw [mul_assoc, he'.eq]
  set θ : ↥(Ideal.span ({ε b} : Set R)) →ₗ[R] ↥(Ideal.span ({∑ h ∈ T.erase b, ε h} : Set R)) :=
    mulRightMap ht hfi'
  set ρ : ↥(Ideal.span ({∑ h ∈ T.erase b, ε h} : Set R)) →ₗ[R] ↥(Ideal.span ({ε b} : Set R)) :=
    mulRightMap ht' he'
  have hρθ : ∀ y, ρ (θ y) = y := by
    intro y
    apply Subtype.ext
    simp only [θ, ρ, mulRightMap_apply]
    have key : (w * e' * α l * f) * (f * x l * e') = w * z l := by
      calc (w * e' * α l * f) * (f * x l * e') = w * (e' * α l * (f * f) * x l * e') := by
            noncomm_ring
        _ = w * z l := by rw [hf.eq]
    rw [mul_assoc (y : R), key, hw]
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self he').mp y.property
  obtain ⟨k', hk', hiso⟩ := exists_mem_of_split_sum hc hloc b (T.erase b) θ ρ hρθ
  exact hT b hb k' (Finset.mem_of_mem_erase hk') (Finset.ne_of_mem_erase hk').symm hiso

end SameType

/-! ### T_100543, step 2c: the same-type case and min-injectivity -/

section MinInj

variable {n : ℕ} {ε : Fin n → R}

/-- Right multiplication by `c` is injective on a simple left ideal `S` as soon as it does not
kill some `k ∈ S`. -/
theorem mul_injOn_of_isAtom {S : Ideal R} (hS : IsAtom S) {k c : R} (hk : k ∈ S)
    (hkc : k * c ≠ 0) : ∀ x ∈ S, x * c = 0 → x = 0 := by
  intro x hx hx0
  by_contra hne
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp ((DartLean.CSRegSocle.span_eq_of_isAtom hS hx hne).symm ▸ hk)
  exact hkc (by rw [← hr, mul_assoc, hx0, mul_zero])

/-- **The same-type case.**  Over a semiperfect two-sided FPF ring, every map from a simple left
ideal `S ≤ R εᵢ` into `R εᵢ` is right multiplication. -/
theorem exists_mul_of_le_span (hFPF : P_79.{u}.left R) (hFPFr : P_79.{u}.left Rᵐᵒᵖ)
    (hc : CompleteOrthogonalIdempotents ε) (hloc : ∀ j, IsLocalIdempotent (ε j))
    (huni : ∀ i, IsUniformSubmodule (Ideal.span {ε i} : Submodule R R)) (i : Fin n)
    (S : Ideal R) (hS : IsSimpleModule R S) (hSe : S ≤ Ideal.span {ε i}) (σ : S →ₗ[R] R)
    (hσ : LinearMap.range σ ≤ Ideal.span {ε i}) :
    ∃ a : R, ∀ (x : R) (hx : x ∈ S), σ ⟨x, hx⟩ = x * a := by
  classical
  have hSat : IsAtom S := isSimpleModule_iff_isAtom.mp hS
  obtain ⟨T, hcov, hT⟩ := exists_reps (R := R) ε
  set e₀ := ∑ h ∈ T, ε h with he₀_def
  obtain ⟨hTl, hTr, he₀⟩ := sum_subset_props hc T
  -- a generator `k = ε b * k` of `S`, with `b ∈ T`
  obtain ⟨b, hbT, k, hkS, hk0, hkb⟩ : ∃ b ∈ T, ∃ k ∈ S, k ≠ 0 ∧ ε b * k = k := by
    have : Nontrivial S := IsSimpleModule.nontrivial R S
    obtain ⟨⟨k0, hk0S⟩, hk00⟩ := exists_ne (0 : S)
    have hk00' : k0 ≠ 0 := fun h => hk00 (Subtype.ext h)
    obtain ⟨j, hj⟩ : ∃ j, ε j * k0 ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hk00'
      rw [← one_mul k0, ← hc.complete, Finset.sum_mul]
      exact Finset.sum_eq_zero fun j _ => hno j
    obtain ⟨h, hhT, ⟨φ⟩⟩ := hcov j
    obtain ⟨p, q, hp, -, hpq⟩ := exists_mul_of_linearEquiv (hc.idem j) (hc.idem h) φ
    refine ⟨h, hhT, ε h * q * k0, S.smul_mem _ hk0S, fun h0 => hj ?_, ?_⟩
    · calc ε j * k0 = ε j * p * q * k0 := by rw [hpq _ (hc.idem j).eq]
        _ = ε j * (p * ε h) * q * k0 := by rw [hp]
        _ = ε j * p * (ε h * q * k0) := by noncomm_ring
        _ = 0 := by rw [h0, mul_zero]
    · rw [← mul_assoc, ← mul_assoc, (hc.idem h).eq]
  have hSk : Ideal.span {k} = S := DartLean.CSRegSocle.span_eq_of_isAtom hSat hkS hk0
  have he₀k : e₀ * k = k := by rw [← hkb, ← mul_assoc, hTr b hbT]
  -- the two-sided ideal `Y = {t | R t ⊆ k R + (1 - e₀) R}`
  let InY : R → Prop := fun t => ∀ x : R, ∃ r r' : R, x * t = k * r + (1 - e₀) * r'
  have hYl : ∀ t s, InY t → InY (s * t) := fun t s ht x => by
    obtain ⟨r, r', h⟩ := ht (x * s)
    exact ⟨r, r', by rw [← mul_assoc, h]⟩
  have hYr : ∀ t s, InY t → InY (t * s) := fun t s ht x => by
    obtain ⟨r, r', h⟩ := ht x
    exact ⟨r * s, r' * s, by rw [← mul_assoc, h, add_mul, mul_assoc, mul_assoc]⟩
  have hYe : ∀ t, InY t → ∃ r, e₀ * t = k * r := fun t ht => by
    obtain ⟨r, r', h⟩ := ht 1
    refine ⟨r, ?_⟩
    rw [one_mul] at h
    rw [h, mul_add, ← mul_assoc, he₀k, ← mul_assoc, mul_sub, mul_one, he₀.eq, sub_self,
      zero_mul, add_zero]
  -- right FPF: `Y ≠ 0`
  let L : Submodule Rᵐᵒᵖ Rᵐᵒᵖ := Submodule.span Rᵐᵒᵖ {op k, op (1 - e₀)}
  have hLmem : ∀ x : Rᵐᵒᵖ, x ∈ L → ∃ r r' : R, unop x = k * r + (1 - e₀) * r' := by
    intro x hx
    obtain ⟨c, d, h⟩ := Submodule.mem_span_pair.mp hx
    exact ⟨unop c, unop d, by rw [← h]; simp⟩
  have hkL : op k ∈ L := Submodule.subset_span (by simp)
  have heL : op (1 - e₀) ∈ L := Submodule.subset_span (by simp)
  obtain ⟨y, hy0, hyY⟩ : ∃ y : R, y ≠ 0 ∧ InY y := by
    by_contra hno
    push Not at hno
    have hfaith : FaithfulSMul Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ L) := by
      refine ⟨fun {r₁ r₂} hr => ?_⟩
      by_contra hne
      refine hno (unop (r₁ - r₂)) (by simpa [sub_eq_zero] using hne) fun x => ?_
      have := hr (Submodule.Quotient.mk (op x))
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at this
      obtain ⟨r, r', h⟩ := hLmem _ this
      refine ⟨r, r', ?_⟩
      rw [← h]
      simp [mul_sub]
    obtain ⟨m, g, v, hgv⟩ := exists_trace_eq_one (hFPFr _ inferInstance hfaith)
    choose xs hxs using fun l => Submodule.Quotient.mk_surjective L (v l)
    set c : Fin m → Rᵐᵒᵖ := fun l => g l (Submodule.Quotient.mk 1)
    have hg : ∀ l (x : Rᵐᵒᵖ), g l (Submodule.Quotient.mk x) = x * c l := by
      intro l x
      rw [show (Submodule.Quotient.mk x : Rᵐᵒᵖ ⧸ L) = x • Submodule.Quotient.mk 1 by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
    have hzero : ∀ l (x : Rᵐᵒᵖ), x ∈ L → x * c l = 0 := by
      intro l x hx
      rw [← hg, (Submodule.Quotient.mk_eq_zero L).mpr hx, map_zero]
    refine false_of_trace hc hloc hT hbT hk0 hkb (fun l => unop (c l)) (fun l => unop (xs l))
      ?_ (fun l => ?_) (fun l => ?_)
    · have h1 : ∑ l, xs l * c l = 1 := by
        rw [← hgv]
        exact Finset.sum_congr rfl fun l _ => by rw [← hxs l, hg]
      have := congrArg unop h1
      simpa using this
    · have := congrArg unop (hzero l _ hkL)
      simpa using this
    · have := congrArg unop (hzero l _ heL)
      simp only [unop_mul, unop_op, unop_zero, mul_sub, mul_one] at this
      exact (sub_eq_zero.mp this).symm
  -- fullness of `e₀`: some `0 ≠ k s₀ ∈ Y`
  obtain ⟨s₀, hks0, hks0Y⟩ : ∃ s₀ : R, k * s₀ ≠ 0 ∧ InY (k * s₀) := by
    obtain ⟨j, hj⟩ : ∃ j, ε j * y ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hy0
      rw [← one_mul y, ← hc.complete, Finset.sum_mul]
      exact Finset.sum_eq_zero fun j _ => hno j
    obtain ⟨h, hhT, ⟨φ⟩⟩ := hcov j
    obtain ⟨p, q, hp, -, hpq⟩ := exists_mul_of_linearEquiv (hc.idem j) (hc.idem h) φ
    have hpe : p * e₀ = p := by rw [← hp, mul_assoc, hTl h hhT]
    have hw : e₀ * q * y ≠ 0 := by
      intro h0
      apply hj
      calc ε j * y = ε j * p * q * y := by rw [hpq _ (hc.idem j).eq]
        _ = ε j * (p * e₀) * q * y := by rw [hpe]
        _ = ε j * p * (e₀ * q * y) := by noncomm_ring
        _ = 0 := by rw [h0, mul_zero]
    have hwY : InY (e₀ * q * y) := hYl y (e₀ * q) hyY
    obtain ⟨s₀, hs₀⟩ := hYe _ hwY
    have he : e₀ * (e₀ * q * y) = e₀ * q * y := by rw [← mul_assoc, ← mul_assoc, he₀.eq]
    rw [he] at hs₀
    exact ⟨s₀, hs₀ ▸ hw, hs₀ ▸ hwY⟩
  obtain ⟨h, hh⟩ : ∃ h, k * s₀ * ε h ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hks0
    rw [← mul_one (k * s₀), ← hc.complete, Finset.mul_sum]
    exact Finset.sum_eq_zero fun h _ => hno h
  have hhY : InY (k * s₀ * ε h) := hYr _ _ hks0Y
  -- `S ⊆ Y`
  have hkY : InY k := by
    by_cases hiso : Nonempty (↥(Ideal.span ({ε h} : Set R)) ≃ₗ[R] ↥(Ideal.span ({ε i} : Set R)))
    · obtain ⟨φ⟩ := hiso
      obtain ⟨p, q, hp, -, hpq⟩ := exists_mul_of_linearEquiv (hc.idem h) (hc.idem i) φ
      set v := k * s₀ * ε h * p
      have hv0 : v ≠ 0 := by
        intro h0
        apply hh
        rw [← hpq (k * s₀ * ε h) (by rw [mul_assoc, (hc.idem h).eq])]
        change v * q = 0
        rw [h0, zero_mul]
      have hve : v ∈ Ideal.span {ε i} :=
        (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem i)).mpr (by simp only [v, mul_assoc, hp])
      have hvne : (Ideal.span {v} : Ideal R) ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
      have hmeet := (huni i).2 _ _ hSe
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hve)) hSat.ne_bot hvne
      have hSv : S ≤ Ideal.span {v} := by
        rcases hSat.le_iff.mp (inf_le_left : S ⊓ Ideal.span {v} ≤ S) with h0 | h1
        · exact absurd h0 hmeet
        · rw [← h1]; exact inf_le_right
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hSv hkS)
      rw [← hr]
      exact hYl _ _ (hYr _ _ hhY)
    · have hinj := mul_injOn_of_isAtom hSat hkS (c := s₀ * ε h) (by rwa [← mul_assoc])
      set X := LinearMap.range (LinearMap.toSpanSingleton R R (s₀ * ε h) ∘ₗ S.subtype)
      have hX : X ≤ Ideal.span {ε h} := by
        rintro _ ⟨x, rfl⟩
        exact (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem h)).mpr (by simp [mul_assoc, (hc.idem h).eq])
      obtain ⟨a, ha⟩ := exists_mul_of_not_iso hFPF hc hloc huni i h (fun ⟨φ⟩ => hiso ⟨φ.symm⟩)
        X hX (invMul S hinj) (by rw [range_invMul]; exact hSe)
      have := ha _ (mul_mem_range S _ hkS)
      rw [invMul_apply S hinj hkS] at this
      rw [this, ← mul_assoc]
      exact hYr _ _ hhY
  -- `σ k ∈ S`
  have hσS : σ ⟨k, hkS⟩ ∈ S := by
    by_cases h0 : σ ⟨k, hkS⟩ = 0
    · rw [h0]; exact S.zero_mem
    · have hker : LinearMap.ker σ = ⊥ := by
        rcases IsSimpleOrder.eq_bot_or_eq_top (LinearMap.ker σ) with h | h
        · exact h
        · exact absurd (LinearMap.mem_ker.mp (h ▸ Submodule.mem_top)) h0
      have hrs : IsSimpleModule R (LinearMap.range σ) :=
        IsSimpleModule.congr (LinearEquiv.ofInjective σ (LinearMap.ker_eq_bot.mp hker)).symm
      have hrat : IsAtom (LinearMap.range σ) := isSimpleModule_iff_isAtom.mp hrs
      have hmeet := (huni i).2 _ _ hσ hSe hrat.ne_bot hSat.ne_bot
      have hle : LinearMap.range σ ≤ S := by
        rcases hrat.le_iff.mp (inf_le_left : LinearMap.range σ ⊓ S ≤ _) with h | h
        · exact absurd h hmeet
        · rw [← h]; exact inf_le_right
      exact hle (LinearMap.mem_range_self σ _)
  -- `σ k = e₀ σ k ∈ e₀ Y ⊆ k R`
  have hσb : σ ⟨k, hkS⟩ = ε b * σ ⟨k, hkS⟩ := by
    conv_lhs => rw [show (⟨k, hkS⟩ : S) = ε b • ⟨k, hkS⟩ from Subtype.ext (by simp [hkb])]
    rw [map_smul, smul_eq_mul]
  have hσe₀ : e₀ * σ ⟨k, hkS⟩ = σ ⟨k, hkS⟩ := by rw [hσb, ← mul_assoc, hTr b hbT]
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
    (show σ ⟨k, hkS⟩ ∈ Ideal.span {k} by rw [hSk]; exact hσS)
  obtain ⟨a, ha⟩ := hYe (σ ⟨k, hkS⟩) (by rw [← hr]; exact hYl _ _ hkY)
  refine ⟨a, fun x hx => ?_⟩
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp
    (show x ∈ Ideal.span {k} by rw [hSk]; exact hx)
  calc σ ⟨t * k, hx⟩ = t * σ ⟨k, hkS⟩ := by
        rw [show (⟨t * k, hx⟩ : S) = t • ⟨k, hkS⟩ from rfl, map_smul, smul_eq_mul]
    _ = t * (k * a) := by rw [← hσe₀, ha]
    _ = t * k * a := (mul_assoc _ _ _).symm

/-- **Min-injectivity of a semiperfect two-sided FPF ring** (presented by a complete orthogonal
family of local idempotents with uniform principal left ideals). -/
theorem minInjective (hFPF : P_79.{u}.left R) (hFPFr : P_79.{u}.left Rᵐᵒᵖ)
    (hc : CompleteOrthogonalIdempotents ε) (hloc : ∀ j, IsLocalIdempotent (ε j))
    (huni : ∀ i, IsUniformSubmodule (Ideal.span {ε i} : Submodule R R)) :
    P_179.left R := by
  refine MinInjKasch.P_179_left_iff_exists_mul.2 fun K hK f => ?_
  have hKat : IsAtom K := isSimpleModule_iff_isAtom.mp hK
  have hcomp : ∀ j, ∃ a : R, ∀ (x : R) (hx : x ∈ K), f ⟨x, hx⟩ * ε j = x * a := by
    intro j
    have : Nontrivial K := IsSimpleModule.nontrivial R K
    obtain ⟨⟨k0, hk0K⟩, hk00⟩ := exists_ne (0 : K)
    have hk00' : k0 ≠ 0 := fun h => hk00 (Subtype.ext h)
    obtain ⟨i, hi⟩ : ∃ i, k0 * ε i ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hk00'
      rw [← mul_one k0, ← hc.complete, Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => hno i
    have hinj := mul_injOn_of_isAtom hKat hk0K hi
    set K' := LinearMap.range (LinearMap.toSpanSingleton R R (ε i) ∘ₗ K.subtype)
    have hK' : IsSimpleModule R K' := IsSimpleModule.congr (mulEquiv K hinj).symm
    have hK'le : K' ≤ Ideal.span {ε i} := by
      rintro _ ⟨x, rfl⟩
      exact (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem i)).mpr (by simp [mul_assoc, (hc.idem i).eq])
    set g : K' →ₗ[R] R :=
      LinearMap.toSpanSingleton R R (ε j) ∘ₗ f ∘ₗ (mulEquiv K hinj).symm.toLinearMap
    have hgr : LinearMap.range g ≤ Ideal.span {ε j} := by
      rintro _ ⟨x, rfl⟩
      exact (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem j)).mpr (by simp [g, mul_assoc, (hc.idem j).eq])
    have hgapp : ∀ (x : R) (hx : x ∈ K),
        g ⟨x * ε i, mul_mem_range K _ hx⟩ = f ⟨x, hx⟩ * ε j := by
      intro x hx
      simp [g, mulEquiv_symm_apply K hinj hx]
    obtain ⟨a, ha⟩ : ∃ a : R, ∀ (y : R) (hy : y ∈ K'), g ⟨y, hy⟩ = y * a := by
      by_cases hiso : Nonempty (↥(Ideal.span ({ε j} : Set R)) ≃ₗ[R]
          ↥(Ideal.span ({ε i} : Set R)))
      · obtain ⟨φ⟩ := hiso
        obtain ⟨p, q, hp, -, hpq⟩ := exists_mul_of_linearEquiv (hc.idem j) (hc.idem i) φ
        obtain ⟨a, ha⟩ := exists_mul_of_le_span hFPF hFPFr hc hloc huni i K' hK' hK'le
          (LinearMap.toSpanSingleton R R p ∘ₗ g) (by
            rintro _ ⟨y, rfl⟩
            exact (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem i)).mpr (by simp [mul_assoc, hp]))
        refine ⟨a * q, fun y hy => ?_⟩
        have h1 : g ⟨y, hy⟩ * p = y * a := by simpa using ha y hy
        have h2 : g ⟨y, hy⟩ * ε j = g ⟨y, hy⟩ :=
          (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem j)).mp (hgr (LinearMap.mem_range_self g _))
        rw [← hpq _ h2, h1, mul_assoc]
      · exact exists_mul_of_not_iso hFPF hc hloc huni j i hiso K' hK'le g hgr
    refine ⟨ε i * a, fun x hx => ?_⟩
    rw [← hgapp x hx, ha, mul_assoc]
  choose a ha using hcomp
  refine ⟨∑ j, a j, fun x hx => ?_⟩
  calc f ⟨x, hx⟩ = f ⟨x, hx⟩ * ∑ j, ε j := by rw [hc.complete, mul_one]
    _ = ∑ j, x * a j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => ha j x hx
    _ = x * ∑ j, a j := (Finset.mul_sum _ _ _).symm

end MinInj

/-- **T_100543, left-handed core**: a semiperfect ring that is FPF on both sides is left
simple-injective. -/
theorem P_107_left_of_P_25_of_P_79_left_right (h25 : P_25 R) (hl : P_79.{u}.left R)
    (hr : P_79.{u}.left Rᵐᵒᵖ) : P_107.left R := by
  obtain ⟨n, ε, hc, hloc, huni⟩ := exists_decomposition h25 hl
  exact P_107_left_of_minInjective h25 hl (minInjective hl hr hc hloc huni)

end SPFPF

end DartLean
