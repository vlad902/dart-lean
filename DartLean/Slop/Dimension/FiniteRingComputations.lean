module

public import DartLean.Slop.Dimension.ArtinianLocalGlobalDim
public import DartLean.Slop.ChainConditions.FiniteRingLength
public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.RingTheorems.T_545
public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Socle.LoewyLength

@[expose] public section

universe u

open CategoryTheory

namespace DartLean

/-! # Tools for the dimension cells of finite and Artinian rings

* **Infinite global dimension from a self-reproducing cyclic module.**  If `R ⧸ I` is not
  projective but is a retract of its own syzygy `I`, then `pd (R ⧸ I) = ∞`: `pd (R ⧸ I) ≤ n + 1`
  gives `pd I ≤ n`, hence `pd (R ⧸ I) ≤ n`, and descending to `0` makes `R ⧸ I` projective.  This
  is the usual "loop in the quiver" argument and needs no locality (cf. Walker's theorem in
  `ArtinianLocalGlobalDim.lean`, which is local-only).
* **Uniform dimension of a left Artinian ring is the length of its socle.**  The socle is
  essential and semisimple, and a semisimple module of length `n` is a direct sum of `n` simple
  (so uniform) submodules.
* **Powers of a finitely generated ideal** (`pow_eq_bot_of_words`): `Jⁿ = 0` once every word of
  length `n` in left generators of `J` vanishes — a finite check for Loewy lengths.
* **Local rings with `J² = 0 ≠ J`**: both socles and both singular ideals are `J`.
-/

section GlobalDim

variable {R : Type u} [Ring R]

/-- **`gl.dim R = ∞` when a non-projective cyclic module `R ⧸ I` is a retract of `I`.** -/
theorem globalDimension_eq_top_of_retract (I : Ideal R) (i : (R ⧸ I) →ₗ[R] I)
    (p : I →ₗ[R] (R ⧸ I)) (hpi : ∀ x, p (i x) = x) (hI : ∀ L : Ideal R, ¬ IsCompl I L) :
    globalDimension.{u} R = ⊤ := by
  have key : ∀ n : ℕ, ¬ HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) n := by
    intro n
    induction n with
    | zero =>
      intro h
      have : CategoryTheory.Projective (ModuleCat.of R (R ⧸ I)) :=
        (projective_iff_hasProjectiveDimensionLE_zero _).mpr h
      obtain ⟨L, hL⟩ := exists_isCompl_of_projective_quotient I
        ((IsProjective.iff_projective (R := R) (R ⧸ I)).mpr this)
      exact hI L hL
    | succ n ih =>
      intro h
      have hR1 : HasProjectiveDimensionLT (idealShortComplex I).X₂ 1 :=
        projective_iff_hasProjectiveDimensionLT_one.mp
          (inferInstanceAs (CategoryTheory.Projective (ModuleCat.of R R)))
      have hR : HasProjectiveDimensionLT (idealShortComplex I).X₂ (n + 1) :=
        hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega)
      have hX1 : HasProjectiveDimensionLT (idealShortComplex I).X₁ (n + 1) :=
        (idealShortComplex_shortExact I).hasProjectiveDimensionLT_X₁ (n + 1) hR h
      let r : Retract (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R I) :=
        ⟨ModuleCat.ofHom i, ModuleCat.ofHom p, ModuleCat.hom_ext (LinearMap.ext hpi)⟩
      have hX1' : HasProjectiveDimensionLT (ModuleCat.of R I) (n + 1) := hX1
      exact ih (@Retract.hasProjectiveDimensionLT _ _ _ _ _ r (n + 1) hX1')
  by_contra hne
  obtain ⟨n, hn⟩ := exists_natCast_ge_of_ne_top hne
  exact key n ((globalDimension_le_iff (R := R) n).mp hn (ModuleCat.of R (R ⧸ I)))

/-- **`gl.dim R = ∞` from a "loop" element.**  Let `I` be a two-sided ideal and `v ∈ I` a nonzero
element with `I v = 0` and `v I = 0`, and suppose there is a left-linear `φ : I → R ⧸ I` with
`φ v = 1`.  Then `R ⧸ I ↪ I` by `[r] ↦ r v` is split by `φ`, and `I` is not a direct summand of
`R`: writing `1 = a + ℓ` with `a ∈ I`, `ℓ` in a complement, `v = v a + v ℓ = v ℓ` lies in both. -/
theorem globalDimension_eq_top_of_loop (I : Ideal R) [I.IsTwoSided] {v : R} (hvI : v ∈ I)
    (hv0 : v ≠ 0) (hIv : ∀ a ∈ I, a * v = 0) (hvI' : ∀ a ∈ I, v * a = 0)
    (φ : I →ₗ[R] (R ⧸ I)) (hφ : φ ⟨v, hvI⟩ = Submodule.Quotient.mk 1) :
    globalDimension.{u} R = ⊤ := by
  let f : R →ₗ[R] I := LinearMap.toSpanSingleton R I ⟨v, hvI⟩
  have hf : I ≤ LinearMap.ker f := fun a ha => by
    rw [LinearMap.mem_ker]
    exact Subtype.ext (by simpa [f] using hIv a ha)
  refine globalDimension_eq_top_of_retract I (I.liftQ f hf) φ ?_ ?_
  · intro x
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I x
    have : (I.liftQ f hf) (Submodule.Quotient.mk r) = r • (⟨v, hvI⟩ : I) := by
      rw [Submodule.liftQ_apply]; rfl
    rw [this, map_smul, hφ, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  · intro L hL
    obtain ⟨a, ha, ℓ, hℓ, h1⟩ := Submodule.mem_sup.mp (hL.sup_eq_top ▸ Submodule.mem_top :
      (1 : R) ∈ I ⊔ L)
    have hvl : v * ℓ = v := by
      have := congrArg (v * ·) h1
      simp only [mul_add, mul_one, hvI' a ha, zero_add] at this
      exact this
    have hmemL : v * ℓ ∈ L := L.smul_mem v hℓ
    have hmemI : v * ℓ ∈ I := I.mul_mem_right ℓ hvI
    have : v * ℓ ∈ I ⊓ L := ⟨hmemI, hmemL⟩
    rw [hL.inf_eq_bot, Submodule.mem_bot, hvl] at this
    exact hv0 this

/-- **Character version of `globalDimension_eq_top_of_loop`.**  `χ : R → K` is a surjective ring
homomorphism onto a division ring (so `R ⧸ ker χ` is the simple module `K`), `v ∈ ker χ` is a
nonzero element with `(ker χ) v = 0 = v (ker χ)`, and `β : ker χ → K` is additive with
`β (r x) = χ r · β x` and `β v = 1` (the coordinate of the "loop" `v`). -/
theorem globalDimension_eq_top_of_loop_char {K : Type*} [DivisionRing K] (χ : R →+* K)
    (hχ : Function.Surjective χ) {v : R} (hvχ : χ v = 0) (hv0 : v ≠ 0)
    (hIv : ∀ a, χ a = 0 → a * v = 0) (hvI : ∀ a, χ a = 0 → v * a = 0)
    (β : RingHom.ker χ →+ K) (hβ : ∀ (r : R) (x : RingHom.ker χ), β (r • x) = χ r * β x)
    (hβv : β ⟨v, hvχ⟩ = 1) :
    globalDimension.{u} R = ⊤ := by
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
  refine globalDimension_eq_top_of_loop I (v := v) hvχ hv0 hIv hvI φ ?_
  apply hmk
  rw [hσ, map_one]
  exact hβv

end GlobalDim

section Udim

variable {R : Type u} [Ring R]

/-- A semisimple module of composition length `n` is an internal direct sum of `n` uniform (indeed
simple) submodules.  (Module version of `isUniformSum_top_of_length`.) -/
theorem isUniformSum_top_of_length_of_isSemisimpleModule :
    ∀ (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [IsSemisimpleModule R M],
      Module.length R M = (n : ℕ∞) → IsUniformSum n (⊤ : Submodule R M) := by
  intro n
  induction n with
  | zero =>
      intro M _ _ _ h
      have : Subsingleton M := Module.length_eq_zero_iff.mp (by simpa using h)
      exact ((Submodule.subsingleton_iff R).mpr this).elim _ _
  | succ n ih =>
      intro M _ _ _ h
      have : Nontrivial M := Module.length_pos_iff.mp (by rw [h]; exact_mod_cast n.succ_pos)
      obtain ⟨U, hU⟩ := IsSemisimpleModule.exists_simple_submodule (R := R) (M := M)
      obtain ⟨A, hcompl⟩ := exists_isCompl U
      have hsplit : Module.length R U + Module.length R A = ((n : ℕ∞) + 1) := by
        rw [← Module.length_prod, (U.prodEquivOfIsCompl A hcompl).length_eq, h]
        exact_mod_cast rfl
      have hlen : Module.length R A = (n : ℕ∞) := by
        have := hU
        rw [Module.length_eq_one R U, add_comm (1 : ℕ∞) (Module.length R A)] at hsplit
        simpa using hsplit
      refine ⟨U, A, isUniformSubmodule_of_isSimpleModule hU, ?_, hcompl.disjoint,
        hcompl.sup_eq_top.symm⟩
      simpa using (ih A hlen).map A.subtype_injective

/-- **The uniform dimension of a left Artinian ring is the length of its left socle.** -/
theorem udim_self_eq_of_length_socle [IsArtinianRing R] {n : ℕ}
    (h : Module.length R (Ring.socle R) = n) : udim R R = n := by
  have hE := (isUniformSum_top_of_length_of_isSemisimpleModule n (Ring.socle R) h).map
    (Ring.socle R).subtype_injective
  rw [Submodule.map_subtype_top] at hE
  exact udim_eq_of_isUniformSum hE (isEssential_socle_of_isArtinianRing R)

/-- **Finite rings with Boolean semisimple quotient**: the uniform dimension is `n` when the left
socle has `2 ^ n` elements (all simple modules then have two elements). -/
theorem udim_self_eq_of_card_socle [Finite R] (hB : ∀ r : R, r * r - r ∈ Ring.jacobson R)
    {n : ℕ} (hcard : Nat.card (Ring.socle R) = 2 ^ n) : udim R R = n := by
  have : IsArtinianRing R := isArtinian_of_finite
  exact udim_self_eq_of_length_socle (length_eq_of_card_eq_two_pow
    (fun S _ _ _ => simple_card_le_two_of_boolean hB S) hcard)

/-- Right-handed version of `udim_self_eq_of_card_socle`. -/
theorem udim_op_eq_of_card_socle [Finite R] (hB : ∀ r : R, r * r - r ∈ Ring.jacobson R)
    {n : ℕ} (hcard : Nat.card (Ring.socle Rᵐᵒᵖ) = 2 ^ n) : udim Rᵐᵒᵖ Rᵐᵒᵖ = n := by
  have hB' : ∀ r : Rᵐᵒᵖ, r * r - r ∈ Ring.jacobson Rᵐᵒᵖ := by
    intro r
    obtain ⟨r, rfl⟩ := MulOpposite.op_surjective r
    rw [← MulOpposite.op_mul, ← MulOpposite.op_sub, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]
    exact hB r
  have : Finite Rᵐᵒᵖ := Finite.of_equiv _ MulOpposite.opEquiv
  exact udim_self_eq_of_card_socle hB' hcard

/-- **Conversely, the length of the socle of a left Artinian ring is its uniform dimension.** -/
theorem length_socle_eq_of_udim [IsArtinianRing R] {n : ℕ} (h : udim R R = n) :
    Module.length R (Ring.socle R) = n := by
  have : IsNoetherianRing R := inferInstance
  have hne : Module.length R (Ring.socle R) ≠ ⊤ := Module.length_ne_top
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hk, ← h, udim_self_eq_of_length_socle hk.symm]

/-- **`udim = 3` from three independent simple submodules with essential sum.** -/
theorem udim_eq_three_of_isSimpleModule {M : Type*} [AddCommGroup M] [Module R M]
    {U₁ U₂ U₃ : Submodule R M} (h₁ : IsSimpleModule R U₁) (h₂ : IsSimpleModule R U₂)
    (h₃ : IsSimpleModule R U₃) (h₂₃ : Disjoint U₂ U₃) (h₁₂₃ : Disjoint U₁ (U₂ ⊔ U₃))
    (hE : IsEssential (U₁ ⊔ (U₂ ⊔ U₃))) : udim R M = 3 := by
  refine udim_eq_of_isUniformSum (E := U₁ ⊔ (U₂ ⊔ U₃)) ?_ hE
  refine ⟨U₁, U₂ ⊔ U₃, isUniformSubmodule_of_isSimpleModule h₁, ?_, h₁₂₃, rfl⟩
  refine ⟨U₂, U₃, isUniformSubmodule_of_isSimpleModule h₂, ?_, h₂₃, rfl⟩
  exact ⟨U₃, ⊥, isUniformSubmodule_of_isSimpleModule h₃, rfl, disjoint_bot_right,
    (sup_bot_eq _).symm⟩

theorem enat_eq_of_add_one_eq {l : ℕ∞} {n : ℕ} (h : ((n + 1 : ℕ) : ℕ∞) = l + 1) :
    l = n := by
  induction l using ENat.recTopCoe with
  | top => exact absurd h (by simp)
  | coe k =>
    have : n + 1 = k + 1 := by exact_mod_cast h
    rw [show k = n by omega]

/-- **Uniform dimension when the socle is a maximal left ideal**: then `ℓ(R) = ℓ(soc) + 1`. -/
theorem udim_self_eq_of_isCoatom_socle [IsArtinianRing R] {n : ℕ}
    (hlen : Module.length R R = ((n + 1 : ℕ) : ℕ∞)) (hc : IsCoatom (Ring.socle R)) :
    udim R R = n := by
  refine udim_self_eq_of_length_socle ?_
  rw [length_eq_add_submodule (Ring.socle R),
    Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr hc)] at hlen
  exact enat_eq_of_add_one_eq hlen.symm

end Udim

section Words

/-! ### Powers of an ideal generated by finitely many elements

If a two-sided ideal `J` is contained in the left ideal generated by `g i`, then `Jⁿ` is contained
in the left ideal generated by the words `g i₁ ⋯ g iₙ`: write `Jⁿ⁺¹ = Jⁿ J` and push the left
coefficients of `J`'s elements into `Jⁿ`.  So `Jⁿ = 0` as soon as every word of length `n`
vanishes — a finite check. -/

variable {R : Type u} [Ring R] {ι : Type*} (g : ι → R)

/-- The word `g bₙ ⋯ g b₁` attached to the list `[b₁, …, bₙ]` (read right to left). -/
def genWord : List ι → R
  | [] => 1
  | b :: l => genWord l * g b

/-- The set of words of length `n`. -/
def idealWordsOfLength (n : ℕ) : Set R := {w | ∃ l : List ι, l.length = n ∧ w = genWord g l}

theorem mul_gen_mem_span_words {n : ℕ} {a : R} (ha : a ∈ Ideal.span (idealWordsOfLength g n))
    (i : ι) :
    a * g i ∈ Ideal.span (idealWordsOfLength g (n + 1)) := by
  induction ha using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨l, hl, rfl⟩ := hw
    exact Ideal.subset_span ⟨i :: l, by simp [hl], rfl⟩
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c hx

/-- **`Jⁿ` lies in the left ideal generated by the words of length `n`.** -/
theorem pow_le_span_words (J : Ideal R) [J.IsTwoSided] (hJ : J ≤ Ideal.span (Set.range g)) :
    ∀ n : ℕ, J ^ n ≤ Ideal.span (idealWordsOfLength g n) := by
  intro n
  induction n with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨[], rfl, rfl⟩
  | succ n ih =>
    rw [Submodule.pow_succ, Submodule.mul_le]
    intro a ha b hb
    have key : ∀ b ∈ Ideal.span (Set.range g), ∀ a ∈ J ^ n,
        a * b ∈ Ideal.span (idealWordsOfLength g (n + 1)) := by
      intro b hb
      induction hb using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        exact fun a ha => mul_gen_mem_span_words g (ih ha) i
      | zero => intro a _; rw [mul_zero]; exact zero_mem _
      | add x y _ _ hx hy => intro a ha; rw [mul_add]; exact add_mem (hx a ha) (hy a ha)
      | smul c x _ hx =>
        intro a ha
        rw [smul_eq_mul, ← mul_assoc]
        exact hx _ (Ideal.mul_mem_right c _ ha)
    exact key b (hJ hb) a ha

/-- **`Jⁿ = 0` when every word of length `n` vanishes.** -/
theorem pow_eq_bot_of_words (J : Ideal R) [J.IsTwoSided] (hJ : J ≤ Ideal.span (Set.range g))
    (n : ℕ) (h : ∀ l : List ι, l.length = n → genWord g l = 0) : J ^ n = ⊥ := by
  refine le_bot_iff.mp ((pow_le_span_words g J hJ n).trans ?_)
  rw [Ideal.span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact (h l hl).symm ▸ zero_mem _

/-- A word in elements of `J` lies in the corresponding power of `J`. -/
theorem genWord_mem_pow (J : Ideal R) (hg : ∀ i, g i ∈ J) :
    ∀ l : List ι, genWord g l ∈ J ^ l.length
  | [] => by rw [List.length_nil, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | b :: l => by
    rw [List.length_cons, Submodule.pow_succ]
    exact Submodule.mul_mem_mul (genWord_mem_pow J hg l) (hg b)

end Words

section LocalSquareZero

/-! ### Local rings with `J² = 0`

In a local ring whose radical squares to zero (and is nonzero), every `R x` with `0 ≠ x ∈ J` is a
minimal left ideal, a simple left ideal cannot contain a unit, and every nonzero left ideal either
is `R` or lies in `J`.  Hence the left socle is `J`, it is essential, and the left singular ideal
is `J` as well.  The right-hand statements follow by applying this to `Rᵐᵒᵖ`. -/

variable {R : Type u} [Ring R] [IsLocalRing R]

/-- **Left socle of a local ring with `J² = 0 ≠ J`**: it is `J`. -/
theorem socle_eq_jacobson_of_isLocalRing (h2 : ∀ a ∈ Ring.jacobson R, ∀ b ∈ Ring.jacobson R,
    a * b = 0) (h0 : Ring.jacobson R ≠ ⊥) : Ring.socle R = Ring.jacobson R := by
  apply le_antisymm
  · rw [socle_eq_sSup_atoms]
    refine sSup_le fun S hS => ?_
    by_contra hSJ
    obtain ⟨s, hsS, hsJ⟩ := IsConcreteLE.not_le_iff_exists.mp hSJ
    have hu : IsUnit s := isUnit_iff_notMem_jacobson_of_isLocalRing.mpr hsJ
    have hStop : S = ⊤ := Ideal.eq_top_of_isUnit_mem S hsS hu
    rw [hStop] at hS
    obtain ⟨j, hj, hj0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    have hle : Ring.jacobson R ≤ ⊤ := le_top
    rcases hS.le_iff.mp hle with h | h
    · exact h0 h
    · have : (1 : R) ∈ Ring.jacobson R := h ▸ Submodule.mem_top
      exact (isUnit_iff_notMem_jacobson_of_isLocalRing.mp isUnit_one) this
  · intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact zero_mem _
    refine TauCeti.le_socle (m := Submodule.span R {x}) ?_ (Submodule.mem_span_singleton_self x)
    rw [isSimpleModule_iff_isAtom]
    refine ⟨by simpa using hx0, fun L hL => ?_⟩
    rw [lt_iff_le_and_ne] at hL
    by_contra hL0
    obtain ⟨y, hyL, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hL.1 hyL)
    have hr : r ∉ Ring.jacobson R := fun hr => hy0 (by simpa using h2 r hr x hx)
    obtain ⟨u, rfl⟩ := isUnit_iff_notMem_jacobson_of_isLocalRing.mpr hr
    apply hL.2
    refine le_antisymm hL.1 ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    have := L.smul_mem (↑u⁻¹ : R) hyL
    rwa [smul_eq_mul, smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul] at this

/-- In a local ring every proper left ideal lies in `J`. -/
theorem le_jacobson_of_ne_top_of_isLocalRing {L : Ideal R} (hL : L ≠ ⊤) : L ≤ Ring.jacobson R :=
  fun x hx => by
    by_contra hxJ
    exact hL (Ideal.eq_top_of_isUnit_mem L hx (isUnit_iff_notMem_jacobson_of_isLocalRing.mpr hxJ))

/-- In a local ring with `J ≠ 0`, `J` is an essential left ideal. -/
theorem isEssential_jacobson_of_isLocalRing (h0 : Ring.jacobson R ≠ ⊥) :
    IsEssential (Ring.jacobson R) := by
  intro L hL
  by_cases hLt : L = ⊤
  · rw [hLt, inf_top_eq]; exact h0
  · rwa [inf_eq_right.mpr (le_jacobson_of_ne_top_of_isLocalRing hLt)]

/-- **Left singular ideal of a local ring with `J² = 0 ≠ J`**: it is `J`. -/
theorem mem_singularIdeal_iff_of_isLocalRing (h2 : ∀ a ∈ Ring.jacobson R,
    ∀ b ∈ Ring.jacobson R, a * b = 0) (h0 : Ring.jacobson R ≠ ⊥) {z : R} :
    z ∈ singularIdeal R ↔ z ∈ Ring.jacobson R := by
  rw [mem_singularIdeal]
  constructor
  · intro h
    by_contra hz
    obtain ⟨u, rfl⟩ := isUnit_iff_notMem_jacobson_of_isLocalRing.mpr hz
    have hbot : leftAnnihilator {(u : R)} = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      rw [mem_leftAnnihilator_singleton] at ha
      rw [Submodule.mem_bot]
      simpa using congrArg (· * (↑u⁻¹ : R)) ha
    have := h ⊤ (by simp)
    rw [hbot, bot_inf_eq] at this
    exact this rfl
  · intro hz
    refine IsEssential.mono (fun a ha => ?_) (isEssential_jacobson_of_isLocalRing h0)
    rw [mem_leftAnnihilator_singleton]
    exact h2 a ha z hz

omit [IsLocalRing R] in
/-- `J(Rᵐᵒᵖ) ^ 2 = 0` in the elementwise form used above, from the same on `R`. -/
theorem op_jacobson_mul_eq_zero (h2 : ∀ a ∈ Ring.jacobson R, ∀ b ∈ Ring.jacobson R, a * b = 0) :
    ∀ a ∈ Ring.jacobson Rᵐᵒᵖ, ∀ b ∈ Ring.jacobson Rᵐᵒᵖ, a * b = 0 := by
  intro a ha b hb
  obtain ⟨a, rfl⟩ := MulOpposite.op_surjective a
  obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
  rw [TauCeti.Ring.op_mem_jacobson_mulOpposite_iff] at ha hb
  rw [← MulOpposite.op_mul, h2 b hb a ha, MulOpposite.op_zero]

omit [IsLocalRing R] in
theorem op_jacobson_ne_bot (h0 : Ring.jacobson R ≠ ⊥) : Ring.jacobson Rᵐᵒᵖ ≠ ⊥ := by
  obtain ⟨j, hj, hj0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  intro h
  have : MulOpposite.op j ∈ Ring.jacobson Rᵐᵒᵖ :=
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj
  rw [h, Submodule.mem_bot] at this
  exact hj0 (MulOpposite.op_injective this)

/-- **Left socle of a local ring with `J² = 0 ≠ J`**, elementwise. -/
theorem mem_socle_iff_of_isLocalRing (h2 : ∀ a ∈ Ring.jacobson R, ∀ b ∈ Ring.jacobson R,
    a * b = 0) (h0 : Ring.jacobson R ≠ ⊥) {x : R} :
    x ∈ Ring.socle R ↔ x ∈ Ring.jacobson R := by
  rw [socle_eq_jacobson_of_isLocalRing h2 h0]

/-- **Right socle of a local ring with `J² = 0 ≠ J`**: it is `J`. -/
theorem op_mem_socle_iff_of_isLocalRing (h2 : ∀ a ∈ Ring.jacobson R, ∀ b ∈ Ring.jacobson R,
    a * b = 0) (h0 : Ring.jacobson R ≠ ⊥) {x : R} :
    MulOpposite.op x ∈ Ring.socle Rᵐᵒᵖ ↔ x ∈ Ring.jacobson R := by
  rw [mem_socle_iff_of_isLocalRing (op_jacobson_mul_eq_zero h2) (op_jacobson_ne_bot h0),
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]

/-- **Right singular ideal of a local ring with `J² = 0 ≠ J`**: it is `J`. -/
theorem op_mem_singularIdeal_iff_of_isLocalRing (h2 : ∀ a ∈ Ring.jacobson R,
    ∀ b ∈ Ring.jacobson R, a * b = 0) (h0 : Ring.jacobson R ≠ ⊥) {x : R} :
    MulOpposite.op x ∈ singularIdeal Rᵐᵒᵖ ↔ x ∈ Ring.jacobson R := by
  rw [mem_singularIdeal_iff_of_isLocalRing (op_jacobson_mul_eq_zero h2) (op_jacobson_ne_bot h0),
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]

/-- `J ^ 2 = ⊥` in elementwise form. -/
theorem jacobson_mul_eq_zero_of_sq_eq_bot {S : Type*} [Ring S] (h : Ring.jacobson S ^ 2 = ⊥) :
    ∀ a ∈ Ring.jacobson S, ∀ b ∈ Ring.jacobson S, a * b = 0 := by
  intro a ha b hb
  have : a * b ∈ Ring.jacobson S ^ 2 := by
    rw [jacobson_sq_eq_mul]; exact Submodule.mul_mem_mul ha hb
  rw [h, Ideal.mem_bot] at this
  exact this

end LocalSquareZero

end DartLean
