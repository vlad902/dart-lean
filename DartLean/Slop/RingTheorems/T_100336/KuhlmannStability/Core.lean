module

public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.Lemma55

@[expose] public section

/-!
# The core induction of the stability theorem; `𝒞` is closed under finite extensions
-/

/-!
## The core induction

Kuhlmann 2010 §5, proof of (R4).  `N ∈ 𝒞` over an
algebraically closed `K`.

* `isDefectless_and_isGaussCompletion_of_isGalois` — finite Galois extensions of members of `𝒞`
  are defectless and again in `𝒞` (induction on the degree: inertia field `T`
  (`exists_inertiaField`),
  a degree-`p` Galois step `T₁/T` (the degree-`p` normal forms via Lemma 5.5), towers
  (`isDefectless_of_tower`)).
* `isDefectless_and_isGaussCompletion_of_isPurelyInseparable` — the same for finite purely
  inseparable extensions (degree-`p` steps: `isDefectless_of_isPurelyInseparable_of_charP`).
* `isDefectless_of_isGaussCompletion'` — every finite extension of a member of `𝒞` is defectless
  (normal hull = Galois part + purely inseparable part).
-/

universe u

namespace DartLean

section

open IsLocalRing Polynomial

variable {K : Type u} [Field K]

/-- The integral closure of a valuation ring in its own fraction field is finite. -/
theorem isDefectless_self {N : Type u} [Field N] (O : ValuationSubring N) : IsDefectless O N := by
  let : Algebra O N := ((algebraMap N N).comp (algebraMap O N)).toAlgebra
  change Module.Finite O (integralClosure O N)
  have hint : ∀ z : N, IsIntegral O z → z ∈ O := fun z hz =>
    mem_of_isIntegral_of_algebraMap_mem O (R := O) (fun r => r.property) hz
  refine Module.finite_def.2 ⟨{1}, eq_top_iff.2 fun z _ => ?_⟩
  have hzO := hint z z.property
  have : z = (⟨(z : N), hzO⟩ : O) • (1 : integralClosure O N) := by
    apply Subtype.ext
    rw [Subalgebra.coe_smul, Algebra.smul_def, OneMemClass.coe_one, mul_one]
    rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- **Galois case of the core.** -/
theorem isDefectless_and_isGaussCompletion_of_isGalois [IsAlgClosed K] (n : ℕ) :
    ∀ (N : Type u) [Field N] [Algebra K N] (O : ValuationSubring N), IsGaussCompletion K N O →
    ∀ t : N, IsGaussData K O t →
    ∀ (M : Type u) [Field M] [Algebra N M] [Algebra K M] [IsScalarTower K N M]
      [FiniteDimensional N M] [IsGalois N M] (W : ValuationSubring M),
      W.comap (algebraMap N M) = O → Module.finrank N M ≤ n →
      IsDefectless O M ∧ IsGaussCompletion K M W ∧ IsGaussData K W (algebraMap N M t) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N _ _ O hN t hNt M _ _ _ _ _ _ W hW hn
  have hO := hN.complete
  have hdiv := hN.hasDivisibleValueGroup
  obtain ⟨T, hTunr, hTp⟩ := exists_inertiaField O hO hdiv M
  set WT := W.comap (algebraMap T M)
  have hWT : WT.comap (algebraMap N T) = O := hW
  obtain ⟨hT𝒞, hTt⟩ := hN.of_isUnramifiedOver_data hNt T hTunr WT hWT
  have hTdef : IsDefectless O T := hTunr.1
  by_cases hTtop : T = ⊤
  · -- `M` is unramified over `N`
    refine ⟨isDefectless_of_algHom O
      { toFun := fun z => ⟨z, hTtop ▸ IntermediateField.mem_top⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl
        map_smul' := fun _ _ => rfl } hTdef, ?_⟩
    obtain ⟨s, hts, ht, halg, hdense⟩ := hNt
    obtain ⟨α, hα, g, hg, hgc, hgα⟩ := exists_adjoin_eq_top_of_isUnramifiedOver hO
      (IntermediateField.adjoin K (s : Set N) : Set N) hdense T hTunr
    have hα' : IntermediateField.adjoin N {(α : M)} = ⊤ := by
      change IntermediateField.adjoin N {T.val α} = ⊤
      have := congrArg (IntermediateField.map T.val) hα
      rw [IntermediateField.adjoin_map, Set.image_singleton] at this
      rw [this, ← hTtop]
      ext z
      rw [IntermediateField.mem_map]
      exact ⟨fun ⟨w, _, hw⟩ => hw ▸ w.property, fun hz => ⟨⟨z, hz⟩, trivial, rfl⟩⟩
    refine hN.of_adjoin_eq_top s t hts ht halg hdense M W hW α hα'
      (isAlgebraic_of_aeval_eq_zero_adjoin halg hg (fun i => ?_) ?_)
    · rcases hgc i with h | h | h
      · exact h
      · rw [h]; exact zero_mem _
      · rw [h]; exact one_mem _
    · rw [show (α : M) = T.val α from rfl, aeval_algHom_apply, hgα, map_zero]
  -- a degree-`p` Galois step
  have hPnt : (⊥ : Subgroup Gal(M/T)) ≠ ⊤ := by
    intro h
    apply hTtop
    rw [← IntermediateField.finrank_eq_one_iff_eq_top,
      ← IntermediateField.bot_eq_top_iff_finrank_eq_one, ← IsGalois.fixedField_top, ← h,
      IntermediateField.fixedField_bot]
  set p := ringExpChar (ResidueField O)
  have hexp : ExpChar (ResidueField O) p := ringExpChar.of_eq rfl
  have hpp : p.Prime := by
    rcases expChar_is_prime_or_one (ResidueField O) p with h | h
    · exact h
    · exfalso
      apply hPnt
      rw [eq_top_iff]
      intro g _
      obtain ⟨k, hk⟩ := hTp g
      rw [h, one_pow, pow_one] at hk
      rw [hk]; exact Subgroup.one_mem _
  have : Fact p.Prime := ⟨hpp⟩
  have : CharP (ResidueField O) p := (expChar_prime_iff _ hpp).1 hexp
  obtain ⟨H₁, -, hH₁n, hH₁i⟩ := IsPGroup.exists_normal_index_eq hTp ⊥ hPnt
  set T₁ := IntermediateField.fixedField H₁
  have : IsScalarTower K T M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hfinT₁ : Module.finrank T T₁ = p := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.fixingSubgroup_fixedField, hH₁i]
  have : IsGalois T T₁ := IsGalois.of_fixedField_normal_subgroup H₁
  set WT₁ := W.comap (algebraMap T₁ M)
  have hWT₁ : WT₁.comap (algebraMap T T₁) = WT := rfl
  have hCT : CharP (ResidueField WT) p := charP_residueField_of_comap hWT p
  have hpT : ringExpChar (ResidueField WT) = p := ringExpChar.eq _ p
  have hTig := hT𝒞.isInertiallyGenerated
  have hT₁def := hTig.isDefectless_of_isGalois p hpT T₁ hfinT₁
  have hT₁𝒞 : IsGaussCompletion K T₁ WT₁ ∧
      IsGaussData K WT₁ (algebraMap T T₁ (algebraMap N T t)) := by
    rcases charP_or_charZero_of_residueField (O := WT) p with h | h
    · exact hT𝒞.of_isGalois_of_charP_data hTt p T₁ hfinT₁ WT₁ hWT₁
    · exact hT𝒞.of_isGalois_of_charZero_data hTt p T₁ hfinT₁ WT₁ hWT₁
  -- the induction hypothesis for `M / T₁`
  have hlt : Module.finrank T₁ M < n := by
    have h1 : Module.finrank T₁ M = Nat.card H₁ := IntermediateField.finrank_fixedField_eq_card H₁
    have h2 : Module.finrank T M = Nat.card H₁ * p := by
      rw [← IsGalois.card_aut_eq_finrank, ← H₁.card_mul_index, hH₁i]
    have h3 : Module.finrank T M ≤ Module.finrank N M := by
      rw [← Module.finrank_mul_finrank N T M]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
    have h4 : 0 < Nat.card H₁ := Nat.card_pos
    rw [h1]
    calc Nat.card H₁ < Nat.card H₁ * p := lt_mul_of_one_lt_right h4 hpp.one_lt
      _ = Module.finrank T M := h2.symm
      _ ≤ Module.finrank N M := h3
      _ ≤ n := hn
  have : IsScalarTower K T₁ M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hMdef, hM𝒞, hMt⟩ := ih _ hlt T₁ WT₁ hT₁𝒞.1 _ hT₁𝒞.2 M W rfl le_rfl
  refine ⟨?_, hM𝒞, hMt⟩
  have hT₁defN : IsDefectless O T₁ := isDefectless_of_tower O hO T T₁ WT hWT hTdef hT₁def
  have : IsScalarTower N T₁ M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional N T₁ := Module.Finite.trans T T₁
  exact isDefectless_of_tower O hO T₁ M WT₁ hW hT₁defN hMdef

/-- **Purely inseparable case of the core.** -/
theorem isDefectless_and_isGaussCompletion_of_isPurelyInseparable [IsAlgClosed K] (n : ℕ) :
    ∀ (Y : Type u) [Field Y] [Algebra K Y] (O : ValuationSubring Y), IsGaussCompletion K Y O →
    ∀ t : Y, IsGaussData K O t →
    ∀ (E : Type u) [Field E] [Algebra Y E] [Algebra K E] [IsScalarTower K Y E]
      [FiniteDimensional Y E] [IsPurelyInseparable Y E] (W : ValuationSubring E),
      W.comap (algebraMap Y E) = O → Module.finrank Y E ≤ n →
      IsDefectless O E ∧ IsGaussCompletion K E W ∧ IsGaussData K W (algebraMap Y E t) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Y _ _ O hY t hYt E _ _ _ _ _ _ W hW hn
  have hO := hY.complete
  by_cases h1 : Module.finrank Y E = 1
  · -- `E = Y`
    have hbot : (⊥ : IntermediateField Y E) = ⊤ :=
      IntermediateField.bot_eq_top_iff_finrank_eq_one.2 h1
    have hbij : Function.Bijective (Algebra.ofId Y E) := by
      refine ⟨(algebraMap Y E).injective, fun z => ?_⟩
      have : z ∈ (⊥ : IntermediateField Y E) := hbot ▸ IntermediateField.mem_top
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 this
      exact ⟨c, hc⟩
    refine ⟨isDefectless_of_algHom O (AlgEquiv.ofBijective (Algebra.ofId Y E) hbij).symm.toAlgHom
      (isDefectless_self O), ?_⟩
    obtain ⟨s, hts, ht, halg, hdense⟩ := hYt
    refine hY.of_adjoin_eq_top s t hts ht halg hdense E W hW 1 ?_ isAlgebraic_one
    rw [← hbot]
    exact IntermediateField.adjoin_simple_eq_bot_iff.2 (one_mem _)
  -- the exponential characteristic
  set p := ringExpChar Y
  have hexp : ExpChar Y p := ringExpChar.of_eq rfl
  have hp1 : p ≠ 1 := by
    intro hp
    rw [hp] at hexp
    have : CharZero Y := (expChar_one_iff Y).1 hexp
    have hsep : Algebra.IsSeparable Y E := Algebra.IsAlgebraic.isSeparable_of_perfectField
    have : (⊥ : IntermediateField Y E) = ⊤ := by
      rw [← separableClosure.eq_bot_iff.2 inferInstance, (separableClosure.eq_top_iff Y E).2 hsep]
    exact h1 (IntermediateField.bot_eq_top_iff_finrank_eq_one.1 this)
  have hpp : p.Prime := (expChar_is_prime_or_one Y p).resolve_right hp1
  have : Fact p.Prime := ⟨hpp⟩
  have : CharP Y p := (expChar_prime_iff Y hpp).1 hexp
  have : CharP E p := charP_of_injective_algebraMap (algebraMap Y E).injective p
  -- an element `β ∉ Y` with `β ^ p ∈ Y`
  obtain ⟨z, hz⟩ : ∃ z : E, z ∉ Set.range (algebraMap Y E) := by
    by_contra h
    push Not at h
    apply h1
    have : (⊥ : IntermediateField Y E) = ⊤ := eq_top_iff.2 fun z _ => by
      obtain ⟨c, hc⟩ := h z
      rw [← hc]; exact IntermediateField.algebraMap_mem _ c
    exact IntermediateField.bot_eq_top_iff_finrank_eq_one.1 this
  have hex : ∃ k, z ^ p ^ k ∈ Set.range (algebraMap Y E) := by
    obtain ⟨k, hk⟩ := IsPurelyInseparable.pow_mem Y p z
    exact ⟨k, hk⟩
  have hk₀ := Nat.find_spec hex
  have hk₀0 : Nat.find hex ≠ 0 := by
    intro h; rw [h, pow_zero, pow_one] at hk₀; exact hz hk₀
  set β := z ^ p ^ (Nat.find hex - 1) with hβdef
  have hβ : β ∉ Set.range (algebraMap Y E) := Nat.find_min hex (by omega)
  obtain ⟨b, hb⟩ : ∃ b, algebraMap Y E b = β ^ p := by
    have : β ^ p = z ^ p ^ Nat.find hex := by
      rw [hβdef, ← pow_mul, ← pow_succ]; congr 2; omega
    rw [this]; exact hk₀
  have hβnp : ∀ c : Y, c ^ p ≠ b := by
    intro c hc
    apply hβ
    refine ⟨c, ?_⟩
    have : (β - algebraMap Y E c) ^ p = 0 := by
      rw [sub_pow_char, ← hb, ← map_pow, hc, sub_self]
    exact (sub_eq_zero.1 (pow_eq_zero_iff hpp.ne_zero |>.1 this)).symm
  have hβroot : aeval β (X ^ p - Polynomial.C b) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]; rw [hb, sub_self]
  have hβint : IsIntegral Y β := ⟨_, monic_X_pow_sub_C _ hpp.ne_zero, by
    rw [← aeval_def]; exact hβroot⟩
  set E₁ := IntermediateField.adjoin Y {β}
  have hfinE₁ : Module.finrank Y E₁ = p := by
    rw [IntermediateField.adjoin.finrank hβint,
      ← minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C_of_prime hpp hβnp) hβroot
        (monic_X_pow_sub_C _ hpp.ne_zero), natDegree_X_pow_sub_C]
  set β₁ := IntermediateField.AdjoinSimple.gen Y β
  have hβ₁gen : IntermediateField.adjoin Y {β₁} = ⊤ :=
    IntermediateField.adjoin_adjoinSimple_gen_eq_top β
  have hβ₁N : β₁ ∉ Set.range (algebraMap Y E₁) := by
    rintro ⟨c, hc⟩
    exact hβ ⟨c, congrArg Subtype.val hc⟩
  have hβ₁b : β₁ ^ p = algebraMap Y E₁ b := Subtype.ext (by
    rw [SubmonoidClass.coe_pow]; exact hb.symm)
  set WE₁ := W.comap (algebraMap E₁ E)
  have hWE₁ : WE₁.comap (algebraMap Y E₁) = O := hW
  have hE₁𝒞 := hY.of_pow_char_data hYt p E₁ WE₁ hWE₁ β₁ hβ₁gen hβ₁N b hβ₁b
  have hE₁def : IsDefectless O E₁ :=
    isDefectless_of_isPurelyInseparable_of_charP K O p hY.isInertiallyGenerated E₁ hfinE₁
  -- the induction hypothesis for `E / E₁`
  have hlt : Module.finrank E₁ E < n := by
    have h2 := Module.finrank_mul_finrank Y E₁ E
    have h3 : 0 < Module.finrank E₁ E := Module.finrank_pos
    rw [hfinE₁] at h2
    have : Module.finrank E₁ E < Module.finrank Y E := by
      rw [← h2]; exact lt_mul_of_one_lt_left h3 hpp.one_lt
    omega
  have : IsScalarTower K E₁ E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hEdef, hE𝒞, hEt⟩ := ih _ hlt E₁ WE₁ hE₁𝒞.1 _ hE₁𝒞.2 E W rfl le_rfl
  exact ⟨isDefectless_of_tower O hO E₁ E WE₁ hWE₁ hE₁def hEdef, hE𝒞, hEt⟩

/-- **The core**: every finite extension of a member of `𝒞` is defectless. -/
theorem isDefectless_of_isGaussCompletion' [IsAlgClosed K] {N : Type u} [Field N] [Algebra K N]
    {O : ValuationSubring N} (hN : IsGaussCompletion K N O) (E : Type u) [Field E] [Algebra N E]
    [FiniteDimensional N E] : IsDefectless O E := by
  classical
  have hO := hN.complete
  set Ω := AlgebraicClosure E
  let : Algebra K Ω := ((algebraMap N Ω).comp (algebraMap K N)).toAlgebra
  have : IsScalarTower K N Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure N Ω := ⟨AlgebraicClosure.isAlgClosed E, Algebra.IsAlgebraic.trans N E Ω⟩
  have : Normal N Ω := IsAlgClosure.normal N Ω
  set M₀ := IntermediateField.normalClosure N E Ω
  have : FiniteDimensional N M₀ := normalClosure.is_finiteDimensional N E Ω
  set L := separableClosure N M₀
  have : FiniteDimensional N L :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom N L M₀).toLinearMap
    Subtype.val_injective
  obtain ⟨W₀, hW₀, -, -⟩ := exists_unique_extension O hO M₀
  set WL := W₀.comap (algebraMap L M₀)
  have hWL : WL.comap (algebraMap N L) = O := hW₀
  have : IsScalarTower K L M₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨t, hNt⟩ := hN.exists_isGaussData
  obtain ⟨hLdef, hL𝒞, hLt⟩ :=
    isDefectless_and_isGaussCompletion_of_isGalois _ N O hN t hNt L WL hWL le_rfl
  have : FiniteDimensional L M₀ := Module.Finite.of_restrictScalars_finite N L M₀
  obtain ⟨hMdef, -⟩ := isDefectless_and_isGaussCompletion_of_isPurelyInseparable _ L WL hL𝒞 _
    hLt M₀ W₀ rfl le_rfl
  have hM₀def : IsDefectless O M₀ := isDefectless_of_tower O hO L M₀ WL hWL hLdef hMdef
  refine isDefectless_of_algHom O ?_ hM₀def
  exact
    { toFun := fun x => ⟨algebraMap E Ω x,
        AlgHom.fieldRange_le_normalClosure (IsScalarTower.toAlgHom N E Ω) ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      commutes' := fun r => Subtype.ext (IsScalarTower.algebraMap_apply N E Ω r).symm }

end

/-!
## `𝒞` is closed under finite extensions

* `exists_span_of_algHom_isGalois` — a separable finite extension `E/N` embedded in a Galois
  extension `L ∈ 𝒞` (with the Gauss element of `N`) has an `N`-basis in `W` of elements algebraic
  over `K(t)` (trace argument: `Tr_{L/E}` is continuous, preserves `K(t)`-algebraicity and is
  nonzero on the dense algebraic subfield of `L`).
* `IsGaussCompletion.of_finiteDimensional'` — `𝒞` is closed under finite extensions (separable part
  by the trace argument,
  purely inseparable part by the core induction).
-/

section

open IsLocalRing Polynomial

variable {K : Type u} [Field K]

/-- Algebraicity over `K(t)` reflects along injective `K`-algebra maps. -/
theorem isAlgebraic_of_map {E L : Type*} [Field E] [Field L] [Algebra K E] [Algebra K L]
    (f : E →ₐ[K] L) {t a : E} (h : IsAlgebraic (IntermediateField.adjoin K {f t}) (f a)) :
    IsAlgebraic (IntermediateField.adjoin K {t}) a := by
  set A := IntermediateField.adjoin K {t}
  have hmapA : A.map f = IntermediateField.adjoin K {f t} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
  let eA : A ≃ₐ[K] IntermediateField.adjoin K {f t} :=
    (A.equivMap f).trans (IntermediateField.equivOfEq hmapA)
  have hcomp : ((f : E →+* L).comp (algebraMap A E)) =
      (algebraMap (IntermediateField.adjoin K {f t}) L).comp eA.toRingHom :=
    RingHom.ext fun _ => rfl
  obtain ⟨P, hP0, hP⟩ := h
  refine ⟨P.map eA.symm.toRingHom,
    (Polynomial.map_ne_zero_iff eA.symm.toRingHom.injective).2 hP0, ?_⟩
  apply f.injective
  rw [map_zero, ← hP, aeval_def, aeval_def]
  change (f : E →+* L) (eval₂ _ _ _) = _
  rw [hom_eval₂, hcomp, ← eval₂_map, Polynomial.map_map]
  have hid : eA.toRingHom.comp eA.symm.toRingHom = RingHom.id _ := by
    ext; simp
  rw [hid, Polynomial.map_id]
  rfl

section Trace

variable {N : Type u} [Field N] [Algebra K N] {O : ValuationSubring N}

/-- **The trace argument.**  A finite extension `E/N` embedded in a finite Galois `L/N` whose
elements algebraic over `K(t)` are dense has an `N`-basis in `W` of elements algebraic over
`K(t)`. -/
theorem exists_span_of_algHom_isGalois (hN : IsGaussCompletion K N O) {t : N}
    (L : Type u) [Field L] [Algebra N L] [Algebra K L] [IsScalarTower K N L]
    [FiniteDimensional N L] [IsGalois N L] (WL : ValuationSubring L)
    (hWL : WL.comap (algebraMap N L) = O) (hLt : IsGaussData K WL (algebraMap N L t))
    (E : Type u) [Field E] [Algebra N E] [Algebra K E] [IsScalarTower K N E]
    [FiniteDimensional N E] (ι : E →ₐ[N] L) (WE : ValuationSubring E)
    (hWE : WE.comap (algebraMap N E) = O) :
    ∃ B : Finset E, (∀ b ∈ B, b ∈ WE) ∧
      (∀ b ∈ B, IsAlgebraic (IntermediateField.adjoin K {algebraMap N E t}) b) ∧
      Submodule.span N (B : Set E) = ⊤ := by
  classical
  have hO := hN.complete
  obtain ⟨ϖ, D⟩ := exists_rankOneData hO
  let : Algebra E L := ι.toRingHom.toAlgebra
  have : IsScalarTower N E L := IsScalarTower.of_algebraMap_eq fun r => (ι.commutes r).symm
  have : IsGalois E L := IsGalois.tower_top_of_isGalois N E L
  have : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite N E L
  set tL := algebraMap N L t
  set tE := algebraMap N E t
  have hιt : ι tE = tL := ι.commutes t
  -- integrality and the trace
  let : Algebra O E := ((algebraMap N E).comp (algebraMap O N)).toAlgebra
  have : IsScalarTower O N E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra O L := ((algebraMap N L).comp (algebraMap O N)).toAlgebra
  have : IsScalarTower O N L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower O E L := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap N L r = algebraMap E L (algebraMap N E r)
    rw [← IsScalarTower.algebraMap_apply]
  have hWEiff : ∀ z : E, z ∈ WE ↔ IsIntegral O z := fun z => D.mem_iff_isIntegral O WE hWE
  have hWLiff : ∀ z : L, z ∈ WL ↔ IsIntegral O z := fun z => D.mem_iff_isIntegral O WL hWL
  set Tr := Algebra.trace E L
  have hTrW : ∀ w ∈ WL, Tr w ∈ WE := fun w hw =>
    (hWEiff _).2 (Algebra.isIntegral_trace ((hWLiff w).1 hw))
  -- the dense algebraic subfield of `L`
  obtain ⟨sL, -, -, halgL, hdenseL⟩ := hLt
  set AL := IntermediateField.adjoin K (sL : Set L)
  set C := algebraicClosure (IntermediateField.adjoin K {tL}) L
  have hALC : ∀ γ ∈ AL, γ ∈ C := fun γ hγ => mem_algebraicClosure_iff.2 (halgL γ hγ)
  -- the trace preserves algebraicity over `K(t)`
  have hfix : ∀ σ : Gal(L/E), ∀ c ∈ IntermediateField.adjoin K {tL}, σ c = c := by
    intro σ c hc
    have hle : IntermediateField.adjoin K {tL} ≤ (ι.restrictScalars K).fieldRange := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact ⟨tE, hιt⟩
    obtain ⟨e, he⟩ := hle hc
    rw [← he]
    exact σ.commutes e
  have hσC : ∀ σ : Gal(L/E), ∀ γ ∈ C, σ γ ∈ C := by
    intro σ γ hγ
    obtain ⟨P, hP0, hP⟩ := mem_algebraicClosure_iff.1 hγ
    refine mem_algebraicClosure_iff.2 ⟨P, hP0, ?_⟩
    have : σ (aeval γ P) = aeval (σ γ) P := by
      rw [aeval_def, aeval_def]
      change (σ : L →+* L) (eval₂ _ _ _) = _
      rw [hom_eval₂]
      congr 1
      ext c
      exact hfix σ c c.property
    rw [← this, hP, map_zero]
  have hTrC : ∀ γ ∈ C, algebraMap E L (Tr γ) ∈ C := by
    intro γ hγ
    rw [trace_eq_sum_automorphisms]
    exact C.sum_mem fun σ _ => hσC σ γ hγ
  -- a dense element of nonzero trace
  have hϖL : algebraMap N L ϖ ≠ 0 := (_root_.map_ne_zero _).2 D.ne_zero
  obtain ⟨u, huAL, hu⟩ : ∃ u ∈ AL, Tr u ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨z, hz⟩ : ∃ z : L, Tr z ≠ 0 := by
      by_contra h'
      push Not at h'
      exact Algebra.trace_ne_zero E L (LinearMap.ext h')
    apply hz
    refine hausdorff_of_comap WE D hWE fun n => ?_
    obtain ⟨γ, hγ, hzγ⟩ := hdenseL z (algebraMap N L ϖ ^ n) (pow_ne_zero _ hϖL)
    refine ⟨Tr ((z - γ) / algebraMap N L ϖ ^ n), hTrW _ hzγ, ?_⟩
    have e1 : z - γ = algebraMap E L (algebraMap N E ϖ ^ n) * ((z - γ) / algebraMap N L ϖ ^ n) := by
      rw [map_pow, ← IsScalarTower.algebraMap_apply]
      field_simp
    calc Tr z = Tr (z - γ) := by rw [map_sub, h γ hγ, sub_zero]
      _ = Tr (algebraMap E L (algebraMap N E ϖ ^ n) * ((z - γ) / algebraMap N L ϖ ^ n)) := by
        rw [← e1]
      _ = _ := by rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  set τ := Tr u
  have hτC : algebraMap E L τ ∈ C := hTrC u (hALC u huAL)
  -- density of the algebraic elements of `E`
  have hdenseE : ∀ z ε : E, ε ≠ 0 → ∃ a : E, algebraMap E L a ∈ C ∧ (z - a) / ε ∈ WE := by
    intro z ε hε
    have hετ : algebraMap E L (ε * τ) ≠ 0 := (_root_.map_ne_zero _).2 (mul_ne_zero hε hu)
    obtain ⟨γ, hγ, hzγ⟩ := hdenseL (algebraMap E L z * u) (algebraMap E L (ε * τ)) hετ
    refine ⟨Tr γ / τ, ?_, ?_⟩
    · rw [map_div₀]; exact C.div_mem (hTrC γ (hALC γ hγ)) hτC
    · have h1 : Tr ((algebraMap E L z * u - γ) / algebraMap E L (ε * τ)) =
          (ε * τ)⁻¹ * (z * τ - Tr γ) := by
        rw [div_eq_inv_mul, ← map_inv₀, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul,
          map_sub, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
      rw [show (z - Tr γ / τ) / ε = (ε * τ)⁻¹ * (z * τ - Tr γ) by field_simp, ← h1]
      exact hTrW _ hzγ
  -- an algebraic basis
  obtain ⟨Bs, hBs⟩ := exists_basis_mem_of_comap (O := O) (N := N) (E := E)
  have hBW : ∀ i, Bs i ∈ WE := fun i => hBs WE hWE i
  obtain ⟨k, hk⟩ := D.linearIndependent_of_close hWE (fun i => Bs i) hBW Bs.linearIndependent
  have hϖE : algebraMap N E ϖ ^ k ≠ 0 := pow_ne_zero _ ((_root_.map_ne_zero _).2 D.ne_zero)
  have happ : ∀ i, ∃ a : E, algebraMap E L a ∈ C ∧
      ∃ y ∈ WE, a - Bs i = algebraMap N E ϖ ^ k * y := by
    intro i
    obtain ⟨a, haC, ha⟩ := hdenseE (Bs i) (algebraMap N E ϖ ^ k) hϖE
    refine ⟨a, haC, -((Bs i - a) / algebraMap N E ϖ ^ k), WE.neg_mem _ ha, ?_⟩
    field_simp
    ring
  choose a haC y hy hay using happ
  have hli := hk a fun i => ⟨y i, hy i, hay i⟩
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by simp)
  refine ⟨Finset.univ.image a, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    have : a i = Bs i + algebraMap N E ϖ ^ k * y i := by rw [← hay]; ring
    rw [this]
    exact WE.add_mem _ _ (hBW i) (WE.mul_mem _ _
      (WE.pow_mem ((algebraMap_mem_iff WE hWE).2 D.mem) _) (hy i))
  · intro b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    refine isAlgebraic_of_map (ι.restrictScalars K) ?_
    change IsAlgebraic (IntermediateField.adjoin K {ι tE}) (ι (a i))
    rw [hιt]
    exact mem_algebraicClosure_iff.1 (haC i)
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hsp

end Trace

/-- Finite extensions of members of `𝒞` are in `𝒞`. -/
theorem IsGaussCompletion.of_finiteDimensional' [IsAlgClosed K] {N : Type u} [Field N]
    [Algebra K N] {O : ValuationSubring N} (hN : IsGaussCompletion K N O) (E : Type u) [Field E]
    [Algebra N E] [Algebra K E] [IsScalarTower K N E] [FiniteDimensional N E]
    (W : ValuationSubring E) (hW : W.comap (algebraMap N E) = O) : IsGaussCompletion K E W := by
  classical
  have hO := hN.complete
  obtain ⟨t, hNt⟩ := hN.exists_isGaussData
  set Es := separableClosure N E
  have : FiniteDimensional N Es := Module.Finite.of_injective
    (IsScalarTower.toAlgHom N Es E).toLinearMap Subtype.val_injective
  obtain ⟨M, hMfin, hMgal, ⟨ι⟩⟩ := exists_isGalois_algHom (X := N) Es
  have := hMfin
  have := hMgal
  obtain ⟨WM, hWM, -, -⟩ := exists_unique_extension O hO M
  obtain ⟨-, -, hMt⟩ :=
    isDefectless_and_isGaussCompletion_of_isGalois _ N O hN t hNt M WM hWM le_rfl
  set WEs := W.comap (algebraMap Es E)
  have hWEs : WEs.comap (algebraMap N Es) = O := hW
  obtain ⟨s, hts, ht, halg, hdense⟩ := hNt
  obtain ⟨B, hBW, hBalg, hBspan⟩ := exists_span_of_algHom_isGalois hN M WM hWM hMt Es ι WEs hWEs
  obtain ⟨hEs𝒞, hEst⟩ := hN.of_span Es WEs hWEs s t hts ht halg hdense B hBW hBalg hBspan
  have : FiniteDimensional Es E := Module.Finite.of_restrictScalars_finite N Es E
  have : IsScalarTower K Es E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (isDefectless_and_isGaussCompletion_of_isPurelyInseparable _ Es WEs hEs𝒞 _ hEst E W rfl
    le_rfl).2.1

end

end DartLean
