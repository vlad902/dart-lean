module

public import DartLean.Slop.Injectivity.InjectivityRules
public import DartLean.Slop.ChainConditions.UniformDimPi

@[expose] public section

universe u

namespace DartLean

/-! # Page's theorem: essential f.g. extensions of a semiperfect FPF ring are free of rank one

S. S. Page, *Semiperfect FPF rings*, Proc. Amer. Math. Soc. 89 (1983) 395–401, **Theorem 2.1**:
if `R` is semiperfect and FPF, every finitely generated module between `R` and its injective hull
is isomorphic to `R`.  Here everything is left-handed (`P_79.left`, left modules).

Fix a complete orthogonal family of local idempotents `ε : Fin n → R` (each `R εᵢ` uniform by
Faith–Page 2.1A, `InjectivityRules.uniform_of_fpf`), and a f.g. module `M` with an injective
`j : R → M` of essential range; so `udim M = udim R = n`.

1. **Peeling** (`Peel`): among decompositions `M ≅ (∏_{s<m} R ε_{σ s}) × Y` take one with `m`
   maximal (`m ≤ n` by uniform dimension).
2. **`Y` contains no copy of any `R εᵢ`**: otherwise `Y × R g` (`g` the sum of the `εₕ` with
   `R εₕ ≇ R εᵢ`) is f.g. faithful, so `R εᵢ` splits off it, hence off `Y`
   (`exists_split_of_injective`), contradicting maximality.
3. **`Y = 0`**: by 2, `r ↦ (j r)_Y` is non-injective on each uniform `R εᵢ`, so its kernel contains
   a chain of length `n`, which lands in the first factor; a nonzero `Y` would push the uniform
   dimension of `M` to `n + 1`.  Now `m = n`.
4. **Counting types** (Page's ideal `A`): for an isomorphism type `t`, the left ideal
   `A_t = {r | r R εₕ = 0 for all h of type ≠ t}` is nonzero (else `R g` would be f.g. faithful
   and `R ε_t` would split off it) and meets every `R εⱼ` of type `t`; it embeds in the type-`t`
   factors of `∏ R ε_{σ s}`, so `σ` hits type `t` at least as often as the family `ε` does.
   Both totals are `n`, so the multiplicities agree and `∏ R ε_{σ s} ≅ ∏ R εⱼ ≅ R`.

The main results are `nonempty_linearEquiv_of_isEssential` and the injective-hull form
`exists_eq_span_singleton`.
-/

namespace PageFPF

open FaithPage

variable {R : Type u} [Ring R]

/-! ### Preliminaries -/

/-- A semiperfect left FPF ring has a complete orthogonal family of local idempotents whose
principal left ideals are uniform. -/
theorem exists_decomposition (h25 : P_25 R) (hFPF : P_79.{u}.left R) :
    ∃ (n : ℕ) (ε : Fin n → R), CompleteOrthogonalIdempotents ε ∧
      (∀ i, IsLocalIdempotent (ε i)) ∧
      ∀ i, IsUniformSubmodule (Ideal.span {ε i} : Submodule R R) := by
  have hI0 := isSemipotentRing_of_p25 h25
  have horth := orthogonallyFinite_of_isArtinianRing_quotient h25.1
  obtain ⟨l, hprim, hpair, -, hlsum⟩ := exists_splitsIntoPrimitives_one horth
  have hloc : ∀ a ∈ l, IsLocalIdempotent a := fun a ha =>
    isLocalIdempotent_of_isPrimitiveIdempotent hI0 (hprim a ha)
  let ε : Fin l.length → R := fun i => l[i]
  have hsum : ∑ i, ε i = 1 := by
    change ∑ i : Fin l.length, l[(i : ℕ)] = 1
    rw [Fin.sum_univ_getElem, hlsum]
  have hlocε : ∀ i, IsLocalIdempotent (ε i) := fun i => hloc _ (List.getElem_mem _)
  have hcoi : CompleteOrthogonalIdempotents ε := by
    refine ⟨⟨fun i => (hlocε i).isIdempotentElem, fun i j hij => ?_⟩, hsum⟩
    have hpair' := hpair
    rw [List.pairwise_iff_getElem] at hpair'
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact (hpair' i j i.isLt j.isLt h).1
    · exact (hpair' j i j.isLt i.isLt h).2
  refine ⟨l.length, ε, hcoi, hlocε, fun i => ?_⟩
  have hei := (hlocε i).isIdempotentElem
  refine ⟨fun h => (hlocε i).ne_zero (Ideal.span_singleton_eq_bot.mp h),
    fun K L hK hL hK0 hL0 hKL => ?_⟩
  rcases InjectivityRules.uniform_of_fpf hFPF hcoi hlocε i
      (fun y hy => (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp (hK hy))
      (fun y hy => (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp (hL hy))
      (fun y hy1 hy2 => by
        have : y ∈ K ⊓ L := Submodule.mem_inf.mpr ⟨hy1, hy2⟩
        rwa [hKL, Submodule.mem_bot] at this) with h | h
  · exact hK0 (eq_bot_iff.mpr fun y hy => (Submodule.mem_bot R).mpr (h y hy))
  · exact hL0 (eq_bot_iff.mpr fun y hy => (Submodule.mem_bot R).mpr (h y hy))

variable {n : ℕ} {ε : Fin n → R}

/-- The principal left ideals of a complete orthogonal family are independent. -/
theorem iSupIndep_span (hc : CompleteOrthogonalIdempotents ε) :
    iSupIndep (fun i => (Ideal.span ({ε i} : Set R) : Submodule R R)) := by
  intro i
  have hle : (⨆ (k) (_ : k ≠ i), (Ideal.span ({ε k} : Set R) : Submodule R R)) ≤
      LinearMap.ker (LinearMap.mulRight R (ε i)) := by
    refine iSup₂_le fun k hk y hy => ?_
    rw [LinearMap.mem_ker, LinearMap.mulRight_apply, ← (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem k)).mp hy,
      mul_assoc, hc.ortho hk, mul_zero]
  refine Submodule.disjoint_def.mpr fun y hy hy' => ?_
  have h1 := (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem i)).mp hy
  have h2 : y * ε i = 0 := hle hy'
  rw [← h1, h2]

/-- A uniform principal left ideal is a uniform module. -/
theorem isUniformSubmodule_top_span {e : R}
    (h : IsUniformSubmodule (Ideal.span ({e} : Set R) : Submodule R R)) :
    IsUniformSubmodule (⊤ : Submodule R ↥(Ideal.span ({e} : Set R))) :=
  IsUniformSubmodule.of_map (Submodule.injective_subtype _)
    (by rwa [Submodule.map_top, Submodule.range_subtype])

/-- Partial sums of a complete orthogonal family. -/
theorem sum_subset_props (hc : CompleteOrthogonalIdempotents ε) (S : Finset (Fin n)) :
    (∀ j ∈ S, ε j * (∑ k ∈ S, ε k) = ε j) ∧ (∀ j ∈ S, (∑ k ∈ S, ε k) * ε j = ε j) ∧
      IsIdempotentElem (∑ k ∈ S, ε k) := by
  have hmulg : ∀ j ∈ S, ε j * (∑ k ∈ S, ε k) = ε j := by
    intro j hj
    rw [Finset.mul_sum, Finset.sum_eq_single j (fun k _ hkj => hc.ortho (Ne.symm hkj))
      (fun h => absurd hj h)]
    exact (hc.idem j).eq
  have hgmul : ∀ j ∈ S, (∑ k ∈ S, ε k) * ε j = ε j := by
    intro j hj
    rw [Finset.sum_mul, Finset.sum_eq_single j (fun k _ hkj => hc.ortho hkj)
      (fun h => absurd hj h)]
    exact (hc.idem j).eq
  refine ⟨hmulg, hgmul, ?_⟩
  change (∑ k ∈ S, ε k) * (∑ k ∈ S, ε k) = ∑ k ∈ S, ε k
  conv_lhs => rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl hmulg]

/-- If `R εᵢ` splits off `R g` with `g = ∑_{h ∈ S} εₕ`, then `R εᵢ ≅ R εₕ` for some `h ∈ S`. -/
theorem exists_mem_of_split_sum (hc : CompleteOrthogonalIdempotents ε)
    (hloc : ∀ j, IsLocalIdempotent (ε j)) (i : Fin n) (S : Finset (Fin n))
    (θ : ↥(Ideal.span ({ε i} : Set R)) →ₗ[R] ↥(Ideal.span ({∑ k ∈ S, ε k} : Set R)))
    (ρ : ↥(Ideal.span ({∑ k ∈ S, ε k} : Set R)) →ₗ[R] ↥(Ideal.span ({ε i} : Set R)))
    (h : ∀ x, ρ (θ x) = x) :
    ∃ k ∈ S, Nonempty (↥(Ideal.span ({ε i} : Set R)) ≃ₗ[R] ↥(Ideal.span ({ε k} : Set R))) := by
  obtain ⟨hmulg, -, hgidem⟩ := sum_subset_props hc S
  have hsum : ∑ k : {k // k ∈ S}, ε k.val = ∑ k ∈ S, ε k := Finset.sum_coe_sort S ε
  obtain ⟨k, θ'', ρ'', h''⟩ := exists_split_of_sum_idem (hloc i) hgidem
    (u := fun k : {k // k ∈ S} => ε k.val) (fun k => hc.idem k.val)
    (fun k => hmulg k.val k.property) hsum θ ρ h
  exact ⟨k.val, k.property, nonempty_linearEquiv_of_split (hloc i) (hloc k.val) θ'' ρ'' h''⟩

/-- **FPF splitting from an embedding.**  Over a left FPF ring, if `R εᵢ` embeds in a finitely
generated module `Y`, then `R εᵢ` is (isomorphic to) a direct summand of `Y`.

`Y × R g`, with `g` the sum of the `εₕ` such that `R εₕ ≇ R εᵢ`, is faithful, so `R εᵢ` splits
off it; it cannot split off `R g`. -/
theorem exists_split_of_injective (hFPF : P_79.{u}.left R) (hc : CompleteOrthogonalIdempotents ε)
    (hloc : ∀ j, IsLocalIdempotent (ε j)) (i : Fin n)
    {Y : Type u} [AddCommGroup Y] [Module R Y] [Module.Finite R Y]
    (f : ↥(Ideal.span ({ε i} : Set R)) →ₗ[R] Y) (hf : Function.Injective f) :
    ∃ (θ : ↥(Ideal.span ({ε i} : Set R)) →ₗ[R] Y) (ρ : Y →ₗ[R] ↥(Ideal.span ({ε i} : Set R))),
      ∀ x, ρ (θ x) = x := by
  classical
  set S : Finset (Fin n) := {j | ¬ Nonempty (↥(Ideal.span ({ε i} : Set R)) ≃ₗ[R]
    ↥(Ideal.span ({ε j} : Set R)))} with hSdef
  have hmemS : ∀ j, j ∈ S ↔ ¬ Nonempty (↥(Ideal.span ({ε i} : Set R)) ≃ₗ[R]
      ↥(Ideal.span ({ε j} : Set R))) := by
    intro j; rw [hSdef]; simp
  set g : R := ∑ j ∈ S, ε j with hgdef
  obtain ⟨-, hgmul, -⟩ := sum_subset_props hc S
  have : Module.Finite R ↥(Ideal.span ({g} : Set R)) := Module.Finite.of_fg ⟨{g}, by simp⟩
  have hfaith : FaithfulSMul R (Y × ↥(Ideal.span ({g} : Set R))) := by
    constructor
    intro r₁ r₂ hr
    rw [← sub_eq_zero]
    set r : R := r₁ - r₂ with hrdef
    have hz : ∀ z : Y × ↥(Ideal.span ({g} : Set R)), r • z = 0 := by
      intro z; rw [hrdef, sub_smul, hr z, sub_self]
    have hkillRe : ∀ x : ↥(Ideal.span ({ε i} : Set R)), r • x = 0 := by
      intro x
      apply hf
      rw [map_smul, map_zero]
      exact congrArg Prod.fst (hz (f x, 0))
    have hkillg : r * g = 0 := by
      have h1 := congrArg (fun w : Y × ↥(Ideal.span ({g} : Set R)) => (w.2 : R))
        (hz (0, ⟨g, Ideal.mem_span_singleton_self g⟩))
      simpa using h1
    have hall : ∀ j, r * ε j = 0 := by
      intro j
      by_cases hj : j ∈ S
      · rw [← hgmul j hj, ← mul_assoc, hkillg, zero_mul]
      · obtain ⟨φ⟩ : Nonempty (↥(Ideal.span ({ε i} : Set R)) ≃ₗ[R]
            ↥(Ideal.span ({ε j} : Set R))) := by
          by_contra hcon
          exact hj ((hmemS j).mpr hcon)
        obtain ⟨x, hx⟩ := φ.surjective ⟨ε j, Ideal.mem_span_singleton_self (ε j)⟩
        have hzero : r • (⟨ε j, Ideal.mem_span_singleton_self (ε j)⟩ :
            ↥(Ideal.span ({ε j} : Set R))) = 0 := by
          rw [← hx, ← map_smul, hkillRe x, map_zero]
        simpa using congrArg Subtype.val hzero
    calc r = r * 1 := (mul_one r).symm
      _ = r * ∑ j, ε j := by rw [hc.complete]
      _ = ∑ j, r * ε j := Finset.mul_sum _ _ _
      _ = 0 := by simp [hall]
  obtain ⟨θ, ρ, hρθ⟩ := exists_split_of_trace (hloc i)
    (exists_trace_eq_one (hFPF _ inferInstance hfaith))
  rcases exists_split_prod (hloc i) θ ρ hρθ with ⟨θ', ρ', h'⟩ | ⟨θ', ρ', h'⟩
  · exact ⟨θ', ρ', h'⟩
  · exfalso
    obtain ⟨k, hk, hiso⟩ := exists_mem_of_split_sum hc hloc i S θ' ρ' h'
    exact (hmemS k).mp hk hiso

/-- A split monomorphism `θ : A → Y` (with retraction `ρ`) decomposes `Y ≅ A × ker ρ`. -/
def prodEquivOfSplit {A Y : Type*} [AddCommGroup A] [Module R A] [AddCommGroup Y] [Module R Y]
    (θ : A →ₗ[R] Y) (ρ : Y →ₗ[R] A) (h : ∀ x, ρ (θ x) = x) :
    Y ≃ₗ[R] A × LinearMap.ker ρ where
  toFun y := (ρ y, ⟨y - θ (ρ y), by simp [h]⟩)
  map_add' x y := by
    ext
    · simp
    · simp only [map_add, Prod.snd_add, Submodule.coe_add]
      abel
  map_smul' r x := by
    ext
    · simp
    · simp [smul_sub]
  invFun p := θ p.1 + p.2
  left_inv y := by simp
  right_inv p := by
    obtain ⟨a, k, hk⟩ := p
    rw [LinearMap.mem_ker] at hk
    ext
    · simp [h, hk]
    · simp [h, hk]

/-- An injective map with essential range into a submodule restricts to one with essential
range. -/
theorem isEssential_range_codRestrict {E : Type*} [AddCommGroup E] [Module R E]
    {A : Type*} [AddCommGroup A] [Module R A] {ι : A →ₗ[R] E}
    (hess : IsEssential (LinearMap.range ι)) (N : Submodule R E) (hle : LinearMap.range ι ≤ N) :
    IsEssential (LinearMap.range (LinearMap.codRestrict N ι fun a => hle ⟨a, rfl⟩)) := by
  intro K hK hcon
  obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).mp hK
  have hx0' : (x : E) ≠ 0 := fun h => hx0 (Subtype.ext h)
  obtain ⟨r, hr0, ⟨a, ha⟩⟩ :=
    exists_smul_mem_of_isEssentialIn (isEssentialIn_top_iff.mpr hess) Submodule.mem_top hx0'
  have hmem : r • x ∈ K ⊓ LinearMap.range (LinearMap.codRestrict N ι fun a => hle ⟨a, rfl⟩) :=
    ⟨K.smul_mem r hxK, ⟨a, Subtype.ext (by simpa using ha)⟩⟩
  rw [inf_comm, hcon, Submodule.mem_bot] at hmem
  exact hr0 (by simpa using congrArg Subtype.val hmem)

/-! ### The main argument -/

section Main

variable (hFPF : P_79.{u}.left R) (hc : CompleteOrthogonalIdempotents ε)
  (hloc : ∀ j, IsLocalIdempotent (ε j))
  (huni : ∀ i, IsUniformSubmodule (Ideal.span {ε i} : Submodule R R))
include huni

/-- Products of the `R εᵢ` have uniform dimension the number of factors. -/
theorem udim_pi {ι' : Type*} [Fintype ι'] (σ : ι' → Fin n) :
    HasFiniteUniformDimension R (∀ s, ↥(Ideal.span ({ε (σ s)} : Set R))) ∧
      udim R (∀ s, ↥(Ideal.span ({ε (σ s)} : Set R))) = Fintype.card ι' :=
  hasFiniteUniformDimension_pi_and_udim_of_uniform _
    fun s => isUniformSubmodule_top_span (huni (σ s))

include hc in
/-- An essential extension of `R` has uniform dimension `n`. -/
theorem udim_of_isEssential {M : Type u} [AddCommGroup M] [Module R M] {j : R →ₗ[R] M}
    (hj : Function.Injective j) (hess : IsEssential (LinearMap.range j)) :
    HasFiniteUniformDimension R M ∧ udim R M = n := by
  obtain ⟨hPfin, hPdim⟩ := udim_pi huni (id : Fin n → Fin n)
  set e := (piEquivOfCompleteOrthogonalIdempotents hc).symm
  have hRfin : HasFiniteUniformDimension R R := hasFiniteUniformDimension_congr e hPfin
  have hRdim : udim R R = n := by
    rw [← udim_congr e]
    exact hPdim.trans (by rw [Fintype.card_fin])
  obtain ⟨k, E0, hk, hE0, hE0ess⟩ := exists_isUniformSum_udim hRfin
  rw [hRdim, Nat.cast_inj] at hk
  subst hk
  have h1 : IsEssentialIn (E0.map j) (LinearMap.range j) := by
    have := (isEssentialIn_top_iff.mpr hE0ess).map hj
    rwa [Submodule.map_top] at this
  have h2 : IsEssential (E0.map j) :=
    isEssentialIn_top_iff.mp (h1.trans (isEssentialIn_top_iff.mpr hess))
  exact ⟨hasFiniteUniformDimension_of_isUniformSum (hE0.map hj) h2,
    udim_eq_of_isUniformSum (hE0.map hj) h2⟩

/-- `Peel ε M m`: `M ≅ (∏_{s < m} R ε_{σ s}) × Y` for some `σ` and `Y`. -/
def Peel (ε : Fin n → R) (M : Type u) [AddCommGroup M] [Module R M] (m : ℕ) : Prop :=
  ∃ (σ : Fin m → Fin n) (Y : Type u) (_ : AddCommGroup Y) (_ : Module R Y),
    Nonempty (M ≃ₗ[R] (∀ s, ↥(Ideal.span ({ε (σ s)} : Set R))) × Y)

include hFPF hc hloc in
/-- **Page, Theorem 2.1 (module form).**  Over a semiperfect left FPF ring (presented by a
complete orthogonal family of local idempotents with uniform principal left ideals), every
finitely generated module `M` containing an essential copy of `R` is isomorphic to `R`. -/
theorem nonempty_linearEquiv_of_isEssential' {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] {j : R →ₗ[R] M} (hj : Function.Injective j)
    (hess : IsEssential (LinearMap.range j)) : Nonempty (R ≃ₗ[R] M) := by
  classical
  obtain ⟨-, hMdim⟩ := udim_of_isEssential hc huni hj hess
  -- Step 1: peelings are bounded by `n`.
  have hbound : ∀ m, Peel ε M m → m ≤ n := by
    rintro m ⟨σ, Y, _, _, ⟨φ⟩⟩
    obtain ⟨-, hPdim⟩ := udim_pi huni σ
    have := (udim_le_of_injective (f := LinearMap.inl R _ Y) LinearMap.inl_injective).trans
      (udim_le_of_injective (f := φ.symm.toLinearMap) φ.symm.injective)
    rw [hPdim, Fintype.card_fin, hMdim] at this
    exact_mod_cast this
  -- Step 2: a maximal peeling.
  obtain ⟨m, hm, hmax⟩ : ∃ m, Peel ε M m ∧ ¬ Peel ε M (m + 1) := by
    by_contra hno
    push Not at hno
    have h0 : Peel ε M 0 := ⟨Fin.elim0, M, inferInstance, inferInstance,
      ⟨(LinearEquiv.uniqueProd).symm⟩⟩
    have hall : ∀ k, Peel ε M k := fun k => by
      induction k with
      | zero => exact h0
      | succ k ih => exact hno k ih
    have := hbound _ (hall (n + 1))
    omega
  obtain ⟨σ, Y, _, _, ⟨φ⟩⟩ := hm
  set P := ∀ s, ↥(Ideal.span ({ε (σ s)} : Set R)) with hPdef
  have hYfin : Module.Finite R Y :=
    Module.Finite.of_surjective (LinearMap.snd R P Y ∘ₗ (φ : M →ₗ[R] P × Y))
      (fun y => ⟨φ.symm (0, y), by simp⟩)
  -- Step 3: no `R εᵢ` embeds in `Y`.
  have hnoinj : ∀ i (f : ↥(Ideal.span ({ε i} : Set R)) →ₗ[R] Y), ¬ Function.Injective f := by
    intro i f hf
    obtain ⟨θ, ρ, hρθ⟩ := exists_split_of_injective hFPF hc hloc i f hf
    apply hmax
    let e2 := prodEquivOfSplit θ ρ hρθ
    refine ⟨Fin.cons i σ, LinearMap.ker ρ, inferInstance, inferInstance, ⟨?_⟩⟩
    let e3 : (P × ↥(Ideal.span ({ε i} : Set R))) ≃ₗ[R]
        (∀ s : Fin (m + 1), ↥(Ideal.span ({ε ((Fin.cons i σ : Fin (m + 1) → Fin n) s)} : Set R))) :=
      LinearEquiv.prodComm R _ _ ≪≫ₗ Fin.consLinearEquiv R
        (fun s : Fin (m + 1) => ↥(Ideal.span ({ε ((Fin.cons i σ : Fin (m + 1) → Fin n) s)} :
          Set R)))
    let e4 : (P × Y) ≃ₗ[R] (P × (↥(Ideal.span ({ε i} : Set R)) × LinearMap.ker ρ)) :=
      (LinearEquiv.refl R P).prodCongr e2
    let e5 : (P × (↥(Ideal.span ({ε i} : Set R)) × LinearMap.ker ρ)) ≃ₗ[R]
        ((P × ↥(Ideal.span ({ε i} : Set R))) × LinearMap.ker ρ) :=
      (LinearEquiv.prodAssoc R P (↥(Ideal.span ({ε i} : Set R))) (LinearMap.ker ρ)).symm
    exact φ ≪≫ₗ e4 ≪≫ₗ e5 ≪≫ₗ e3.prodCongr (LinearEquiv.refl R (LinearMap.ker ρ))
  -- Step 4: `Y = 0`.
  set F : R →ₗ[R] P × Y := (φ : M →ₗ[R] P × Y) ∘ₗ j with hFdef
  have hF : Function.Injective F := φ.injective.comp hj
  set g : R →ₗ[R] Y := LinearMap.snd R P Y ∘ₗ F with hgdef
  have hK : ∀ i, LinearMap.ker g ⊓ (Ideal.span {ε i} : Submodule R R) ≠ ⊥ := by
    intro i hbot
    apply hnoinj i (g ∘ₗ (Ideal.span ({ε i} : Set R)).subtype)
    intro x y hxy
    have hmem : ((x : R) - y) ∈ LinearMap.ker g ⊓ (Ideal.span {ε i} : Submodule R R) :=
      ⟨LinearMap.mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr hxy), sub_mem x.property y.property⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact Subtype.ext (sub_eq_zero.mp hmem)
  have hindep : iSupIndep (fun i => LinearMap.ker g ⊓ (Ideal.span {ε i} : Submodule R R)) :=
    (iSupIndep_span hc).mono fun i => inf_le_right
  have hch := hasIndepChain_finset hindep Finset.univ (fun i _ => hK i)
  rw [Finset.card_univ, Fintype.card_fin] at hch
  have hch' : HasIndepChain n (LinearMap.ker g) := hch.mono (iSup₂_le fun i _ => inf_le_left)
  have hchF := hch'.map hF
  have hmapinl : (LinearMap.ker g).map F ≤ LinearMap.range (LinearMap.inl R P Y) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(F x).1, Prod.ext rfl ?_⟩
    exact (LinearMap.mem_ker.mp hx).symm
  have hYsub : Subsingleton Y := by
    refine ⟨fun a b => ?_⟩
    by_contra hab
    have hy : a - b ≠ 0 := sub_ne_zero.mpr hab
    set V := (Submodule.span R {a - b}).map (LinearMap.inr R P Y)
    have hV0 : V ≠ ⊥ := (map_ne_bot_iff LinearMap.inr_injective).mpr
      (by simpa [Submodule.span_singleton_eq_bot] using hy)
    have hdisj : Disjoint V ((LinearMap.ker g).map F) := by
      have h := (Submodule.disjoint_fst_snd R P Y).symm
      rw [← LinearMap.range_inl, ← LinearMap.range_inr] at h
      exact h.mono LinearMap.map_le_range hmapinl
    have hchain : HasIndepChain (n + 1) (⊤ : Submodule R (P × Y)) :=
      ⟨V, _, hV0, le_top, le_top, hdisj, hchF⟩
    have := hasIndepChain_le_udim (hchain.top_of_injective φ.symm.injective)
    rw [hMdim] at this
    norm_cast at this
    omega
  -- So `M ≅ P`.
  set φ' : M ≃ₗ[R] P := LinearEquiv.ofBijective (LinearMap.fst R P Y ∘ₗ (φ : M →ₗ[R] P × Y))
    ⟨fun x y hxy => φ.injective (Prod.ext hxy (Subsingleton.elim _ _)),
      fun p => ⟨φ.symm (p, 0), by simp⟩⟩ with hφ'
  obtain ⟨-, hPdim⟩ := udim_pi huni σ
  have hmn : m = n := by
    have h1 := hbound m ⟨σ, Y, inferInstance, inferInstance, ⟨φ⟩⟩
    have h2 := udim_le_of_injective φ'.injective
    rw [hMdim, hPdim, Fintype.card_fin] at h2
    norm_cast at h2
    omega
  -- Step 5: counting isomorphism types.
  let rel : Fin n → Fin n → Prop := fun a b =>
    Nonempty (↥(Ideal.span ({ε a} : Set R)) ≃ₗ[R] ↥(Ideal.span ({ε b} : Set R)))
  have hrel_symm : ∀ {a b}, rel a b → rel b a := fun ⟨e⟩ => ⟨e.symm⟩
  have hrel_trans : ∀ {a b c}, rel a b → rel b c → rel a c := fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩
  -- the key inequality: `σ` hits each type at least as often as `ε` does
  have hkey : ∀ t : Fin n, (Finset.univ.filter fun i => rel i t).card ≤
      (Finset.univ.filter fun s => rel (σ s) t).card := by
    intro t
    -- Page's ideal `A_t`
    let A : Submodule R R :=
      { carrier := {r | ∀ x : R, ∀ h, ¬ rel h t → r * x * ε h = 0}
        add_mem' := fun {a b} ha hb x h hh => by rw [add_mul, add_mul, ha x h hh, hb x h hh,
          add_zero]
        zero_mem' := fun x h _ => by simp
        smul_mem' := fun c a ha x h hh => by
          rw [smul_eq_mul, mul_assoc, mul_assoc, ← mul_assoc a, ha x h hh, mul_zero] }
    have hmemA : ∀ r, r ∈ A ↔ ∀ x : R, ∀ h, ¬ rel h t → r * x * ε h = 0 := fun r => Iff.rfl
    have hAright : ∀ r ∈ A, ∀ s, r * s ∈ A := by
      intro r hr s x h hh
      rw [mul_assoc r, hr _ h hh]
    -- `A_t ≠ 0`, by FPF
    have hA0 : A ≠ ⊥ := by
      intro hAbot
      set S : Finset (Fin n) := Finset.univ.filter fun h => ¬ rel h t with hSdef
      set G : R := ∑ k ∈ S, ε k with hGdef
      obtain ⟨-, hGmul, -⟩ := sum_subset_props hc S
      have : Module.Finite R ↥(Ideal.span ({G} : Set R)) := Module.Finite.of_fg ⟨{G}, by simp⟩
      have hfaith : FaithfulSMul R ↥(Ideal.span ({G} : Set R)) := by
        constructor
        intro r₁ r₂ hr
        rw [← sub_eq_zero]
        have hrA : r₁ - r₂ ∈ A := by
          intro x h hh
          have hhS : h ∈ S := by simp [hSdef, hh]
          have h1 := congrArg Subtype.val (hr ⟨x * G, (TauCeti.mem_span_singleton_iff_mul_eq_self
            (sum_subset_props hc S).2.2).mpr (by rw [mul_assoc, (sum_subset_props hc S).2.2.eq])⟩)
          simp only [SetLike.val_smul, smul_eq_mul] at h1
          rw [← mul_assoc, ← mul_assoc] at h1
          rw [← hGmul h hhS, ← mul_assoc, sub_mul, sub_mul, ← hGdef, h1, sub_self, zero_mul]
        rw [hAbot] at hrA
        exact hrA
      obtain ⟨θ, ρ, hρθ⟩ := exists_split_of_trace (hloc t)
        (exists_trace_eq_one (hFPF _ inferInstance hfaith))
      obtain ⟨k, hk, hiso⟩ := exists_mem_of_split_sum hc hloc t S θ ρ hρθ
      exact (Finset.mem_filter.mp hk).2 (hrel_symm hiso)
    -- `A_t` meets every `R εⱼ` of type `t`
    have hAj : ∀ i, rel i t → A ⊓ (Ideal.span {ε i} : Submodule R R) ≠ ⊥ := by
      intro i hi
      obtain ⟨a, haA, ha0⟩ := (Submodule.ne_bot_iff A).mp hA0
      obtain ⟨k, hk⟩ : ∃ k, a * ε k ≠ 0 := by
        by_contra hno
        push Not at hno
        apply ha0
        rw [← mul_one a, ← hc.complete, Finset.mul_sum]
        exact Finset.sum_eq_zero fun k _ => hno k
      have hkt : rel k t := by
        by_contra hkt
        exact hk (by simpa using haA 1 k hkt)
      obtain ⟨ψ⟩ := hrel_trans hkt (hrel_symm hi)
      have hyk : a * ε k ∈ (Ideal.span ({ε k} : Set R)) :=
        (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem k)).mpr (by rw [mul_assoc, (hc.idem k).eq])
      set b : R := (ψ ⟨ε k, Ideal.mem_span_singleton_self (ε k)⟩ : R)
      have hψ : (ψ ⟨a * ε k, hyk⟩ : R) = a * ε k * b := by
        have : (⟨a * ε k, hyk⟩ : ↥(Ideal.span ({ε k} : Set R))) =
            (a * ε k) • ⟨ε k, Ideal.mem_span_singleton_self (ε k)⟩ :=
          Subtype.ext (by
            change a * ε k = a * ε k * ε k
            rw [mul_assoc, (hc.idem k).eq])
        rw [this, map_smul]
        rfl
      refine (Submodule.ne_bot_iff _).mpr ⟨a * ε k * b, ⟨?_, ?_⟩, ?_⟩
      · exact hAright _ (hAright a haA _) b
      · rw [← hψ]; exact (ψ _).property
      · rw [← hψ]
        intro h0
        have : ψ ⟨a * ε k, hyk⟩ = 0 := Subtype.ext h0
        rw [LinearEquiv.map_eq_zero_iff] at this
        exact hk (congrArg Subtype.val this)
    -- a chain in `A_t` of length `#{i | i ~ t}`
    have hindA : iSupIndep (fun i => A ⊓ (Ideal.span {ε i} : Submodule R R)) :=
      (iSupIndep_span hc).mono fun i => inf_le_right
    have hchA := (hasIndepChain_finset hindA (Finset.univ.filter fun i => rel i t)
      (fun i hi => hAj i (Finset.mem_filter.mp hi).2)).mono
        (iSup₂_le fun i _ => inf_le_left)
    -- `A_t` embeds in the type-`t` factors of `P`
    let T := {s : Fin m // rel (σ s) t}
    let F' : R →ₗ[R] ∀ s : T, ↥(Ideal.span ({ε (σ s.val)} : Set R)) :=
      LinearMap.pi fun s => LinearMap.proj s.val ∘ₗ (φ' : M →ₗ[R] P) ∘ₗ j
    have hdisj : Disjoint (LinearMap.ker F') A := by
      rw [Submodule.disjoint_def]
      intro r hrK hrA
      have hv : φ' (j r) = 0 := by
        funext s
        by_cases hs : rel (σ s) t
        · exact congrFun (LinearMap.mem_ker.mp hrK) ⟨s, hs⟩
        · have hjr : φ' (j r) = r • φ' (j 1) := by
            rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
          rw [hjr]
          apply Subtype.ext
          set w := φ' (j 1) s
          change r * (w : R) = 0
          rw [← (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem (σ s))).mp w.property, ← mul_assoc]
          exact hrA _ _ hs
      exact hj (φ'.injective (by rw [hv, map_zero, map_zero]))
    have hchT := hchA.map_of_disjoint_ker hdisj
    obtain ⟨-, hTdim⟩ := udim_pi huni (fun s : T => σ s.val)
    have := hasIndepChain_le_udim (hchT.mono le_top)
    rw [hTdim, Fintype.card_subtype] at this
    exact_mod_cast this
  -- the multiplicities agree
  let st : Setoid (Fin n) := ⟨rel, ⟨fun a => ⟨LinearEquiv.refl _ _⟩, hrel_symm, hrel_trans⟩⟩
  have hq : ∀ a b : Fin n, (⟦a⟧ : Quotient st) = ⟦b⟧ ↔ rel a b := fun a b => Quotient.eq
  have hkey' : ∀ q : Quotient st, (Finset.univ.filter fun i : Fin n => ⟦i⟧ = q).card ≤
      (Finset.univ.filter fun s : Fin m => ⟦σ s⟧ = q).card := by
    intro q
    induction q using Quotient.inductionOn with
    | h t => simpa only [hq] using hkey t
  have hsumn : n = ∑ q : Quotient st, (Finset.univ.filter fun i : Fin n => ⟦i⟧ = q).card := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun i : Fin n => (⟦i⟧ : Quotient st))
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    simpa using this
  have hsumm : m = ∑ q : Quotient st, (Finset.univ.filter fun s : Fin m => ⟦σ s⟧ = q).card := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun s : Fin m => (⟦σ s⟧ : Quotient st))
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    simpa using this
  have heq : ∀ q : Quotient st, (Finset.univ.filter fun i : Fin n => ⟦i⟧ = q).card =
      (Finset.univ.filter fun s : Fin m => ⟦σ s⟧ = q).card :=
    fun q => (Finset.sum_eq_sum_iff_of_le fun q _ => hkey' q).mp
      (by rw [← hsumn, ← hsumm, hmn]) q (Finset.mem_univ q)
  -- a type-preserving bijection `Fin m ≃ Fin n`
  let τ : Fin m ≃ Fin n := Equiv.ofFiberEquiv (f := fun s : Fin m => (⟦σ s⟧ : Quotient st))
    (g := fun i : Fin n => (⟦i⟧ : Quotient st)) fun q => Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]; exact (heq q).symm)
  have hτ : ∀ s, rel (τ s) (σ s) := fun s =>
    (hq _ _).mp (Equiv.ofFiberEquiv_map (f := fun s : Fin m => (⟦σ s⟧ : Quotient st))
      (g := fun i : Fin n => (⟦i⟧ : Quotient st)) _ s)
  -- assemble `R ≅ ∏ⱼ R εⱼ ≅ ∏ₛ R ε_{τ s} ≅ ∏ₛ R ε_{σ s} ≅ M`
  exact ⟨piEquivOfCompleteOrthogonalIdempotents hc ≪≫ₗ
    (LinearEquiv.piCongrLeft R (fun i => ↥(Ideal.span ({ε i} : Set R))) τ).symm ≪≫ₗ
    LinearEquiv.piCongrRight (fun s => (hτ s).some) ≪≫ₗ φ'.symm⟩

end Main

/-- **Page, *Semiperfect FPF rings*, PAMS 89 (1983), Theorem 2.1** (left-handed, module form):
over a semiperfect left FPF ring, every finitely generated left module containing `R` as an
essential submodule is isomorphic to `R`. -/
theorem nonempty_linearEquiv_of_isEssential (h25 : P_25 R) (hFPF : P_79.{u}.left R)
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] {j : R →ₗ[R] M}
    (hj : Function.Injective j) (hess : IsEssential (LinearMap.range j)) :
    Nonempty (R ≃ₗ[R] M) := by
  obtain ⟨n, ε, hc, hloc, huni⟩ := exists_decomposition h25 hFPF
  exact nonempty_linearEquiv_of_isEssential' hFPF hc hloc huni hj hess

/-- **Page's Theorem 2.1, injective-hull form.**  If `ι : R → E` is injective with essential
range, then every finitely generated `N` with `ι R ⊆ N ⊆ E` is `R d` for some `d ∈ N` with zero
left annihilator. -/
theorem exists_eq_span_singleton (h25 : P_25 R) (hFPF : P_79.{u}.left R)
    {E : Type u} [AddCommGroup E] [Module R E] {ι : R →ₗ[R] E} (hι : Function.Injective ι)
    (hess : IsEssential (LinearMap.range ι)) {N : Submodule R E} (hN : N.FG)
    (hle : LinearMap.range ι ≤ N) :
    ∃ d ∈ N, N = Submodule.span R {d} ∧ ∀ x : R, x • d = 0 → x = 0 := by
  have : Module.Finite R N := Module.Finite.iff_fg.mpr hN
  obtain ⟨ψ⟩ := nonempty_linearEquiv_of_isEssential h25 hFPF
    (j := LinearMap.codRestrict N ι fun a => hle ⟨a, rfl⟩)
    (fun a b h => hι (congrArg Subtype.val h)) (isEssential_range_codRestrict hess N hle)
  refine ⟨(ψ 1 : E), (ψ 1).property, le_antisymm (fun y hy => ?_) ?_, fun x hx => ?_⟩
  · have hy' : (⟨y, hy⟩ : N) = ψ.symm ⟨y, hy⟩ • ψ 1 := by
      rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
    rw [Submodule.mem_span_singleton]
    exact ⟨ψ.symm ⟨y, hy⟩, by simpa using (congrArg Subtype.val hy').symm⟩
  · exact (Submodule.span_le).mpr (Set.singleton_subset_iff.mpr (ψ 1).property)
  · have h0 : ψ x = 0 := by
      apply Subtype.ext
      rw [show x = x • (1 : R) by simp, map_smul]
      exact hx
    simpa using h0

/-- In an essential extension of a semiperfect left FPF ring, every element has the same
left annihilator as some element of the ring. Apply Page's theorem to the submodule generated
by the element and the image of `1`. -/
theorem exists_mul_eq_zero_iff_smul_eq_zero (h25 : P_25 R) (hFPF : P_79.{u}.left R)
    {E : Type u} [AddCommGroup E] [Module R E] {ι : R →ₗ[R] E}
    (hι : Function.Injective ι) (hess : IsEssential (LinearMap.range ι)) (c : E) :
    ∃ y : R, ∀ b : R, b * y = 0 ↔ b • c = 0 := by
  let N := Submodule.span R {ι 1, c}
  have hN : N.FG := Submodule.fg_span (Set.toFinite _)
  have hle : LinearMap.range ι ≤ N := by
    rintro _ ⟨r, rfl⟩
    rw [show ι r = r • ι 1 by rw [← map_smul, smul_eq_mul, mul_one]]
    exact N.smul_mem r (Submodule.subset_span (Set.mem_insert _ _))
  obtain ⟨d, -, hNd, hd⟩ := exists_eq_span_singleton h25 hFPF hι hess hN hle
  have hc : c ∈ N := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp (hNd ▸ hc)
  refine ⟨y, fun b => ?_⟩
  rw [← hy, ← mul_smul]
  exact ⟨fun h => by rw [h, zero_smul], hd _⟩

end PageFPF

end DartLean
