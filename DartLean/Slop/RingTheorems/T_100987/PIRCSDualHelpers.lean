module

public import DartLean.Slop.Divisibility.PIRSerial

/-! # Left Artinian, left principal ideal, left CS rings are left dual

Main result: `DartLean.PIRCSDual.P_91_left`, a left Artinian, left principal ideal ring that is
left CS (`P_110.left`) is left dual (`P_91.left`). It rests on
`PIRCSDual.exists_mul_ne_zero`, the double-annihilator separation: for a left ideal `B` and
`b ∉ B` there is `c` with `B c = 0` and `b c ≠ 0`.

Key declarations:
* `PIRCSDual.exists_mul_of_orth`: graph extension; a left-linear map from a left ideal of `R f`
  (`f` local, `R f` uniserial) into `R e` is right multiplication by an element of `R`.
* `PIRCSDual.RInj`, `PIRCSDual.rInj_add`, `PIRCSDual.rInj_sum`: relative injectivity of `R e`
  and its additivity along orthogonal idempotents.
* `PIRCSDual.rInj_one_of_partner`: `R (c i)` is injective when `c i` has an isomorphic partner.
* `PIRCSDual.exists_mul_ne_zero_of_rInj`, `PIRCSDual.exists_socle_elt`,
  `PIRCSDual.exists_maxAvoid`: the cogenerator step with an injective target.
* `PIRCSDual.central_of_no_partner`, `PIRCSDual.exists_ann_eq`: the central uniserial block case,
  where annihilators are counted by length in a finite chain.

Proof route: split `1` into a complete family of local idempotents, handle each block either by
injectivity (a partner exists, via `PIRSerial.dichotomy` and the block condition) or by
centrality, and conclude `P_91.left`.

Used by `DartLean.T_100987`: `P_66.left ∧ P_110.left ∧ P_63.left → P_91.left`.
-/

@[expose] public section

universe u

open MulOpposite

namespace DartLean

namespace PIRCSDual

open PIRSerial

variable {R : Type u} [Ring R]

/-- In a local `R e`, an element `x = x e` outside `J` generates `R e` modulo `J`. -/
theorem exists_sub_mul_mem_jacobson {e x : R} (he : IsLocalIdempotent e) (hxe : x * e = x)
    (hx : x ∉ Ring.jacobson R) : ∃ t, e - t * x ∈ Ring.jacobson R := by
  have hm := isMaximal_topKernel_of_isLocalIdempotent he
  have hxm : x ∉ topKernel R e := by rw [mem_topKernel, hxe]; exact hx
  obtain ⟨t, k, hk, hsum⟩ := hm.exists_inv hxm
  refine ⟨t, ?_⟩
  have : e - t * x = k * e := by
    calc e - t * x = (t * x + k) * e - t * x := by rw [hsum, one_mul]
      _ = k * e := by rw [add_mul, mul_assoc, hxe]; abel
  rw [this]
  exact (mem_topKernel).mp hk

/-- **Graph extension.**  In a left Artinian left CS ring with the block condition, let `e, f` be
orthogonal idempotents with `f` local and `R f` uniserial.  Every left-linear map `g : X → R e` from
a left ideal `X ⊆ R f` is right multiplication by an element of `R`.

The graph `G = {x + g x}` is essential in a summand `D = R δ`; right multiplication by `f` is
injective on `D` (its kernel misses `G`), so `D` is uniserial, `δ` is local, `R δ ≅ R f`
(`dichotomy`), and an injectivity–surjectivity count in the Artinian module `R f` gives `d₀ ∈ D`
with `d₀ f = f`.  Then `x d₀ = x + g x` for `x ∈ X`, and `c = d₀ e` works. -/
theorem exists_mul_of_orth (hcs : P_110.left R) [IsArtinianRing R] (hB : BlockCond R) {e f : R}
    (hf : IsLocalIdempotent f) (hLf : LChain f) (hef : e * f = 0) (hfe : f * e = 0)
    (X : Ideal R) (hX : X ≤ Ideal.span {f}) (g : X →ₗ[R] R) (hg : ∀ x, g x * e = g x) :
    ∃ c, ∀ x : X, g x = x * c := by
  classical
  have hXf : ∀ x : X, (x : R) * f = x := fun x =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self hf.isIdempotentElem).mp (hX x.property)
  have hgf : ∀ x : X, g x * f = 0 := fun x => by rw [← hg x, mul_assoc, hef, mul_zero]
  have hxe : ∀ x : X, (x : R) * e = 0 := fun x => by rw [← hXf x, mul_assoc, hfe, mul_zero]
  set φ : X →ₗ[R] R := X.subtype + g with hφ
  have hφapp : ∀ x : X, φ x = x + g x := fun x => rfl
  have hφf : ∀ x : X, φ x * f = x := fun x => by rw [hφapp, add_mul, hXf, hgf, add_zero]
  by_cases hX0 : X = ⊥
  · refine ⟨0, fun x => ?_⟩
    have hx : x = 0 := Subtype.ext (by
      have h := x.property; simp only [hX0, Submodule.mem_bot] at h; simpa using h)
    simp [hx]
  set G := LinearMap.range φ with hGdef
  have hG0 : G ≠ ⊥ := by
    intro h
    apply hX0
    rw [eq_bot_iff]
    intro x hx
    have hmem : φ ⟨x, hx⟩ ∈ G := LinearMap.mem_range_self _ _
    rw [h, Submodule.mem_bot] at hmem
    have := hφf ⟨x, hx⟩
    rw [hmem, zero_mul] at this
    rw [Submodule.mem_bot]; exact this.symm
  obtain ⟨D, ⟨D', hDD'⟩, hGD⟩ := hcs G hG0
  have h1mem : (1 : R) ∈ D ⊔ D' := by rw [hDD'.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨δ, hδD, δ', hδ'D', hsum⟩ := Submodule.mem_sup.mp h1mem
  have hdδ : ∀ d ∈ D, d * δ = d := by
    intro d hd
    have h1 : d * δ' ∈ D' := D'.mul_mem_left d hδ'D'
    have h2 : d * δ' ∈ D := by
      have : d * δ' = d - d * δ := by
        rw [eq_sub_iff_add_eq, ← mul_add, add_comm, hsum, mul_one]
      rw [this]; exact D.sub_mem hd (D.mul_mem_left d hδD)
    have h0 : d * δ' = 0 := by
      have hmem : d * δ' ∈ D ⊓ D' := Submodule.mem_inf.mpr ⟨h2, h1⟩
      rw [hDD'.inf_eq_bot, Submodule.mem_bot] at hmem; exact hmem
    calc d * δ = d * δ + d * δ' := by rw [h0, add_zero]
      _ = d := by rw [← mul_add, hsum, mul_one]
  have hker : ∀ d ∈ D, d * f = 0 → d = 0 := by
    intro d hd hdf
    by_contra hd0
    have hK : Ideal.span {d} ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    have hKD : Ideal.span {d} ≤ D := (Ideal.span_singleton_le_iff_mem _).mpr hd
    apply hGD.2 _ hKD hK
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨hyG, hyK⟩ := Submodule.mem_inf.mp hy
    obtain ⟨x, rfl⟩ := hyG
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hyK
    have hx0 : (x : R) = 0 := by rw [← hφf x, ← hs, mul_assoc, hdf, mul_zero]
    have : x = 0 := Subtype.ext hx0
    rw [Submodule.mem_bot, this, map_zero]
  have hδidem : IsIdempotentElem δ := hdδ δ hδD
  have hGle : G ≤ D := hGD.1
  have hD0 : D ≠ ⊥ := fun h => hG0 (le_bot_iff.mp (h ▸ hGle))
  have hδ0 : δ ≠ 0 := by
    intro h; apply hD0; rw [eq_bot_iff]; intro d hd
    rw [Submodule.mem_bot, ← hdδ d hd, h, mul_zero]
  have hspanδ : Ideal.span {δ} = D :=
    le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr hδD)
      (fun d hd => Ideal.mem_span_singleton'.mpr ⟨d, hdδ d hd⟩)
  have hchain : ∀ N N' : Ideal R, N ≤ Ideal.span {δ} → N' ≤ Ideal.span {δ} →
      N ≤ N' ∨ N' ≤ N := by
    intro N N' hN hN'
    rw [hspanδ] at hN hN'
    let μ := LinearMap.toSpanSingleton R R f
    have hμ : ∀ y, μ y = y * f := fun y => by simp [μ, LinearMap.toSpanSingleton_apply]
    have hmap : ∀ M : Ideal R, Submodule.map μ M ≤ Ideal.span {f} := by
      rintro M _ ⟨y, -, rfl⟩
      rw [hμ]; exact Ideal.mul_mem_left _ y (Ideal.mem_span_singleton_self f)
    have hback : ∀ M M' : Ideal R, M ≤ D → M' ≤ D → Submodule.map μ M ≤ Submodule.map μ M' →
        M ≤ M' := by
      intro M M' hM hM' hle y hy
      obtain ⟨y', hy', hyy'⟩ := hle ⟨y, hy, rfl⟩
      rw [hμ, hμ] at hyy'
      have h0 : y' - y = 0 := hker _ (D.sub_mem (hM' hy') (hM hy)) (by rw [sub_mul, hyy', sub_self])
      rw [sub_eq_zero] at h0; rw [← h0]; exact hy'
    rcases hLf _ _ (hmap N) (hmap N') with h | h
    · exact Or.inl (hback _ _ hN hN' h)
    · exact Or.inr (hback _ _ hN' hN h)
  have hδloc : IsLocalIdempotent δ := isLocalIdempotent_of_chain hδidem hδ0 hchain
  have hδf : δ * f ≠ 0 := fun h => hδ0 (hker δ hδD h)
  rcases dichotomy hB hδloc hf with h0 | ⟨a, u, -, -, -, huδ, -, hua⟩
  · exact absurd (by simpa using h0 1) hδf
  -- right multiplication by `u f` is an injective endomorphism of `R f`
  have hmemf : ∀ y : R, y * (u * f) ∈ Ideal.span {f} := fun y => by
    rw [← mul_assoc]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f)
  let ψ : ↥(Ideal.span {f}) →ₗ[R] ↥(Ideal.span {f}) :=
    (LinearMap.toSpanSingleton R R (u * f)).restrict (fun y _ => by
      simpa [LinearMap.toSpanSingleton_apply] using hmemf y)
  have hψ : ∀ y : ↥(Ideal.span {f}), (ψ y : R) = y * (u * f) := fun y => by
    simp [ψ, LinearMap.toSpanSingleton_apply]
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker] at hy
    have hy0 : (y : R) * (u * f) = 0 := by rw [← hψ, hy]; rfl
    have hyuD : (y : R) * u ∈ D := by
      rw [← hspanδ]; exact Ideal.mem_span_singleton'.mpr ⟨y * u, by rw [mul_assoc, huδ]⟩
    have hyu : (y : R) * u = 0 := hker _ hyuD (by rw [mul_assoc, hy0])
    have hyf : (y : R) * f = y :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self hf.isIdempotentElem).mp y.property
    rw [Submodule.mem_bot]
    apply Subtype.ext
    rw [Submodule.coe_zero, ← hyf]
    calc (y : R) * f = (y : R) * (u * a) := by rw [hua]
      _ = 0 := by rw [← mul_assoc, hyu, zero_mul]
  have hsurj := IsArtinian.surjective_of_injective_endomorphism ψ hinj
  obtain ⟨y, hy⟩ := hsurj ⟨f, Ideal.mem_span_singleton_self f⟩
  have hyuf : (y : R) * u * f = f := by
    have := congrArg Subtype.val hy
    rw [hψ] at this; rw [mul_assoc]; exact this
  have hd₀D : (y : R) * u ∈ D := by
    rw [← hspanδ]; exact Ideal.mem_span_singleton'.mpr ⟨y * u, by rw [mul_assoc, huδ]⟩
  refine ⟨(y : R) * u * e, fun x => ?_⟩
  have hφD : φ x ∈ D := hGle (LinearMap.mem_range_self _ _)
  have hxd : (x : R) * ((y : R) * u) = φ x := by
    have h0 := hker ((x : R) * ((y : R) * u) - φ x) (D.sub_mem (D.mul_mem_left _ hd₀D) hφD)
      (by rw [sub_mul, hφf, mul_assoc, hyuf, hXf, sub_self])
    rwa [sub_eq_zero] at h0
  rw [← mul_assoc, hxd, hφapp, add_mul, hxe, zero_add, hg]

/-- **Relative injectivity of `R e`**: every left-linear map from a left ideal inside `R ε` into
`R e` is right multiplication by an element of `R`. -/
def RInj (e ε : R) : Prop :=
  ∀ X : Ideal R, X ≤ Ideal.span {ε} → ∀ g : X →ₗ[R] R, (∀ x, g x * e = g x) →
    ∃ c, ∀ x : X, g x = x * c

/-- Relative injectivity is additive along orthogonal idempotents (`M` is `A`- and `B`-injective
⟹ `A ⊕ B`-injective). -/
theorem rInj_add {e ε ε' : R} (he : IsIdempotentElem e) (hε : IsIdempotentElem ε)
    (hε' : IsIdempotentElem ε') (h1 : ε * ε' = 0) (h2 : ε' * ε = 0) (hA : RInj e ε)
    (hB : RInj e ε') : RInj e (ε + ε') := by
  intro X hX g hg
  have hεε' : IsIdempotentElem (ε + ε') := by
    change (ε + ε') * (ε + ε') = ε + ε'
    rw [add_mul, mul_add, mul_add, hε.eq, hε'.eq, h1, h2, add_zero, zero_add]
  have hXmem : ∀ x : X, (x : R) * (ε + ε') = x := fun x =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self hεε').mp (hX x.property)
  obtain ⟨c₁, hc₁⟩ := hA (X ⊓ Ideal.span {ε}) inf_le_right
    (g.comp (Submodule.inclusion inf_le_left)) (fun x => hg _)
  have hc₁' : ∀ x : ↥(X ⊓ Ideal.span {ε}), g (Submodule.inclusion inf_le_left x) =
      (x : R) * (ε * (c₁ * e)) := by
    intro x
    have hxε : (x : R) * ε = x :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self hε).mp (Submodule.mem_inf.mp x.property).2
    rw [← mul_assoc, hxε, ← mul_assoc, ← hg, ← LinearMap.comp_apply, hc₁]
  let π : X →ₗ[R] R := (LinearMap.toSpanSingleton R R ε').comp X.subtype
  have hπ : ∀ x : X, π x = (x : R) * ε' := fun x => by
    simp [π, LinearMap.toSpanSingleton_apply]
  let f₀ : X →ₗ[R] R := g - (LinearMap.toSpanSingleton R R (ε * (c₁ * e))).comp X.subtype
  have hf₀ : ∀ x : X, f₀ x = g x - (x : R) * (ε * (c₁ * e)) := fun x => by
    simp [f₀, LinearMap.toSpanSingleton_apply]
  have hker : LinearMap.ker π ≤ LinearMap.ker f₀ := by
    intro x hx
    rw [LinearMap.mem_ker, hπ] at hx
    rw [LinearMap.mem_ker, hf₀, sub_eq_zero]
    have hxε : (x : R) * ε = x := by
      have := hXmem x; rwa [mul_add, hx, add_zero] at this
    have hmem : (x : R) ∈ X ⊓ Ideal.span {ε} :=
      Submodule.mem_inf.mpr ⟨x.property, (TauCeti.mem_span_singleton_iff_mul_eq_self hε).mpr hxε⟩
    have := hc₁' ⟨x, hmem⟩
    exact this
  let g₂ : ↥(LinearMap.range π) →ₗ[R] R :=
    (Submodule.liftQ (LinearMap.ker π) f₀ hker).comp
      (LinearMap.quotKerEquivRange π).symm.toLinearMap
  have hg₂ : ∀ x : X, g₂ ⟨π x, LinearMap.mem_range_self π x⟩ = f₀ x := by
    intro x
    change (Submodule.liftQ (LinearMap.ker π) f₀ hker)
      ((LinearMap.quotKerEquivRange π).symm ⟨π x, LinearMap.mem_range_self π x⟩) = f₀ x
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    simp
  have hY : LinearMap.range π ≤ Ideal.span {ε'} := by
    rintro _ ⟨x, rfl⟩
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self hε', hπ, mul_assoc, hε'.eq]
  obtain ⟨c₂, hc₂⟩ := hB _ hY g₂ (by
    rintro ⟨_, ⟨x, rfl⟩⟩
    rw [hg₂, hf₀, sub_mul, hg, mul_assoc, mul_assoc, mul_assoc, he.eq])
  refine ⟨ε * (c₁ * e) + ε' * c₂, fun x => ?_⟩
  have := hc₂ ⟨π x, LinearMap.mem_range_self π x⟩
  rw [hg₂, hf₀] at this
  have h' : g x - (x : R) * (ε * (c₁ * e)) = (x : R) * ε' * c₂ := by rw [this]; exact congrArg (· * c₂) (hπ x)
  rw [mul_add, ← mul_assoc (x : R) ε' c₂, ← h']
  abel

/-- Relative injectivity over every partial sum of a complete orthogonal family. -/
theorem rInj_sum {e : R} (he : IsIdempotentElem e) {n : ℕ} {c : Fin n → R}
    (hc : OrthogonalIdempotents c) (h : ∀ j, RInj e (c j)) :
    ∀ s : Finset (Fin n), RInj e (∑ j ∈ s, c j) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro X hX g _
    refine ⟨0, fun x => ?_⟩
    have hx : (x : R) = 0 := by
      have := hX x.property; simpa using this
    have : x = 0 := Subtype.ext hx
    simp [this]
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    refine rInj_add he (hc.idem a) hc.isIdempotentElem_sum (hc.mul_sum_of_notMem has) ?_ (h a) ih
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun j hj => hc.ortho (fun hja => has (hja ▸ hj))

section Main

variable [IsArtinianRing R] [IsPrincipalIdealRing R]

omit [IsPrincipalIdealRing R] in
/-- A complete orthogonal family of local idempotents in a left Artinian ring. -/
theorem exists_local_family :
    ∃ (n : ℕ) (c : Fin n → R), CompleteOrthogonalIdempotents c ∧ ∀ i, IsLocalIdempotent (c i) := by
  obtain ⟨k, hk⟩ : IsNilpotent (Ring.jacobson R) := IsSemiprimaryRing.isNilpotent
  exact FaithPage.exists_completeOrthogonalIdempotents_isLocalIdempotent R
    IsSemiprimaryRing.isSemisimpleRing fun x hx => ⟨k, by
      have := Ideal.pow_mem_pow hx k
      rwa [hk, Submodule.zero_eq_bot, Ideal.mem_bot] at this⟩

theorem lchain_of_local {e : R} (he : IsLocalIdempotent e) : LChain e :=
  lchain_of_P_77 blockCond_of_isPrincipalIdealRing P_77_left_of_isPrincipalIdealRing he

/-- **`R c_i` is injective** when `c_i` has an isomorphic orthogonal partner `c_k` in the family
(`a ∈ c_i R c_k`, `a u = c_i`): maps out of `R c_j`, `j ≠ i`, extend by the graph argument, and
maps out of `R c_i` are first transported to `R c_k` along `· a`. -/
theorem rInj_one_of_partner (hcs : P_110.left R) {n : ℕ} {c : Fin n → R}
    (hc : CompleteOrthogonalIdempotents c) (hcl : ∀ i, IsLocalIdempotent (c i)) {i k : Fin n}
    (hki : k ≠ i) {a u : R} (hak : a * c k = a) (hau : a * u = c i) : RInj (c i) 1 := by
  have hB : BlockCond R := blockCond_of_isPrincipalIdealRing
  have hall : ∀ j, RInj (c i) (c j) := by
    intro j
    by_cases hji : j = i
    · subst hji
      intro X hX g hg
      have hXi : ∀ x ∈ X, x * c j = x := fun x hx =>
        (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem j)).mp (hX hx)
      let X' : Ideal R := Submodule.map (LinearMap.toSpanSingleton R R a) X
      have hX'mem : ∀ y ∈ X', y * u ∈ X := by
        rintro _ ⟨x, hx, rfl⟩
        simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul]
        rw [mul_assoc, hau, hXi x hx]; exact hx
      have hX' : X' ≤ Ideal.span {c k} := by
        rintro _ ⟨x, -, rfl⟩
        simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul]
        rw [TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem k), mul_assoc, hak]
      let τ : X' →ₗ[R] X := (LinearMap.toSpanSingleton R R u).restrict (fun y hy => by
        simpa [LinearMap.toSpanSingleton_apply] using hX'mem y hy)
      obtain ⟨c', hc'⟩ := exists_mul_of_orth hcs hB (hcl k) (lchain_of_local (hcl k))
        (hc.ortho (Ne.symm hki)) (hc.ortho hki) X' hX' (g.comp τ) (fun y => hg _)
      refine ⟨a * c', fun x => ?_⟩
      have hxa : (x : R) * a ∈ X' := ⟨x, x.property, by simp [LinearMap.toSpanSingleton_apply]⟩
      have := hc' ⟨_, hxa⟩
      have hτ : τ ⟨_, hxa⟩ = x := Subtype.ext (by
        simp [τ, LinearMap.toSpanSingleton_apply, mul_assoc, hau, hXi x x.property])
      rw [LinearMap.comp_apply, hτ] at this
      rw [this, mul_assoc]
    · exact fun X hX g hg => exists_mul_of_orth hcs hB (hcl j) (lchain_of_local (hcl j))
        (hc.ortho (Ne.symm hji)) (hc.ortho hji) X hX g hg
  have := rInj_sum (hc.idem i) hc.toOrthogonalIdempotents hall Finset.univ
  rwa [hc.complete] at this

omit [IsArtinianRing R] [IsPrincipalIdealRing R] in
/-- A left ideal `N` maximal among those containing `B` and avoiding `b`, together with the
maximal left ideal `m = (N : b)`. -/
theorem exists_maxAvoid {B : Ideal R} {b : R} (hb : b ∉ B) :
    ∃ N : Ideal R, B ≤ N ∧ b ∉ N ∧ (∀ I : Ideal R, B ≤ I → b ∉ I → ¬ N < I) ∧
      Ideal.IsMaximal (Submodule.comap (LinearMap.toSpanSingleton R R b) N) := by
  obtain ⟨N, hLN, hbN, hNmax⟩ := P19.exists_le_maximal_notMem hb
  refine ⟨N, hLN, hbN, hNmax, ?_⟩
  let m : Ideal R := Submodule.comap (LinearMap.toSpanSingleton R R b) N
  have hmemm : ∀ x : R, x ∈ m ↔ x * b ∈ N := fun x => by
    simp [m, Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  change m.IsMaximal
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => hbN (by simpa using (hmemm 1).mp h1), fun J x hmJ hxm hxJ => ?_⟩
  have hxbN : x * b ∉ N := fun h => hxm ((hmemm x).mpr h)
  have hlt : N < N ⊔ Ideal.span {x * b} :=
    lt_of_le_of_ne le_sup_left fun heq =>
      hxbN (heq ▸ Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  have hbmem : b ∈ N ⊔ Ideal.span {x * b} := by
    by_contra hcon
    exact hNmax _ (hLN.trans le_sup_left) hcon hlt
  obtain ⟨n, hn, y, hy, hnyb⟩ := Submodule.mem_sup.mp hbmem
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hy
  have h1sx : (1 - s * x) ∈ m := by
    rw [hmemm]
    have heq : (1 - s * x) * b = n := by
      rw [sub_mul, one_mul, mul_assoc, hs, ← hnyb]
      abel
    rw [heq]
    exact hn
  have hone : (1 : R) = (1 - s * x) + s * x := by abel
  rw [hone]
  exact J.add_mem (hmJ h1sx) (J.mul_mem_left s hxJ)

omit [IsArtinianRing R] [IsPrincipalIdealRing R] in
/-- **The cogenerator step with a relatively injective target** (the argument of
`P19.exists_mul_ne_zero_of_notMem`, with `R e` injective in place of `R`). -/
theorem exists_mul_ne_zero_of_rInj {e : R} (hinj : RInj e 1) {N : Ideal R} {b c₀ : R}
    (hc₀e : c₀ * e = c₀) (hc₀ : c₀ ≠ 0) (hm : ∀ s, s * b ∈ N → s * c₀ = 0) :
    ∃ c : R, (∀ x ∈ N, x * c = 0) ∧ b * c ≠ 0 := by
  let π : ↥N × R →ₗ[R] R := LinearMap.coprod N.subtype (LinearMap.toSpanSingleton R R b)
  let f₀ : ↥N × R →ₗ[R] R := (LinearMap.toSpanSingleton R R c₀).comp (LinearMap.snd R ↥N R)
  have hf₀ : ∀ p, f₀ p = p.2 * c₀ := fun p => by simp [f₀, LinearMap.toSpanSingleton_apply]
  have hker : LinearMap.ker π ≤ LinearMap.ker f₀ := by
    rintro ⟨n, s⟩ h
    rw [LinearMap.mem_ker] at h ⊢
    have hsum : (n : R) + s * b = 0 := by
      simpa [π, LinearMap.toSpanSingleton_apply, smul_eq_mul] using h
    have hsb : s * b ∈ N := by
      rw [eq_neg_of_add_eq_zero_right hsum]
      exact N.neg_mem n.property
    rw [hf₀]; exact hm s hsb
  let g₁ : ↥(LinearMap.range π) →ₗ[R] R :=
    (Submodule.liftQ (LinearMap.ker π) f₀ hker).comp
      (LinearMap.quotKerEquivRange π).symm.toLinearMap
  have hg₁ : ∀ p : ↥N × R, g₁ ⟨π p, LinearMap.mem_range_self π p⟩ = f₀ p := by
    intro p
    change (Submodule.liftQ (LinearMap.ker π) f₀ hker)
      ((LinearMap.quotKerEquivRange π).symm ⟨π p, LinearMap.mem_range_self π p⟩) = f₀ p
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    simp
  obtain ⟨c, hc⟩ := hinj (LinearMap.range π) (by rw [Ideal.span_singleton_one]; exact le_top) g₁
    (by rintro ⟨_, ⟨p, rfl⟩⟩; rw [hg₁, hf₀, mul_assoc, hc₀e])
  refine ⟨c, fun x hxN => ?_, ?_⟩
  · have := hc ⟨π (⟨x, hxN⟩, 0), LinearMap.mem_range_self π _⟩
    rw [hg₁, hf₀] at this
    simpa [π] using this.symm
  · have := hc ⟨π (0, 1), LinearMap.mem_range_self π _⟩
    rw [hg₁, hf₀] at this
    have hbc : b * c = c₀ := by
      simpa [π, LinearMap.toSpanSingleton_apply] using this.symm
    rw [hbc]; exact hc₀

/-- **A socle element of `R e` of the type of a given maximal left ideal.**  If `e = c i` is local,
`m` maximal and `e ∉ m`, there is `0 ≠ c₀ ∈ R e` with `m c₀ = 0`.  (A simple `R z ⊆ R e` has
`f z ≠ 0` for some `f = c j`, which the block condition makes isomorphic to `e`; transporting gives
`w ∈ e R z`, and `c₀ = r₁ e w` where `r₁ e ≡ 1 mod m`.) -/
theorem exists_socle_elt {n : ℕ} {c : Fin n → R} (hc : CompleteOrthogonalIdempotents c)
    (hcl : ∀ i, IsLocalIdempotent (c i)) (i : Fin n) (m : Ideal R) [hm : m.IsMaximal]
    (hcm : c i ∉ m) : ∃ c₀, c₀ * c i = c₀ ∧ c₀ ≠ 0 ∧ ∀ s ∈ m, s * c₀ = 0 := by
  classical
  have hB : BlockCond R := blockCond_of_isPrincipalIdealRing
  have hJm : Ring.jacobson R ≤ m := Ring.jacobson_le_of_isMaximal m
  -- a nonzero `z ∈ R c_i` with `J z = 0`
  have hspan0 : Ideal.span {c i} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact (hcl i).ne_zero
  obtain ⟨A, hA, hAle⟩ := (eq_bot_or_exists_atom_le (Ideal.span {c i})).resolve_left hspan0
  obtain ⟨z, hzA, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA.1
  have hJz : ∀ j ∈ Ring.jacobson R, j * z = 0 := by
    intro j hj
    by_contra hjz
    have hle : Ideal.span {j * z} ≤ A :=
      (Ideal.span_singleton_le_iff_mem _).mpr (A.mul_mem_left j hzA)
    have hne : Ideal.span {j * z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    have heq := (hA.le_iff.mp hle).resolve_left hne
    have hzmem : z ∈ Ideal.span {j * z} := heq ▸ hzA
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hzmem
    have hunit := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson ((Ring.jacobson R).mul_mem_left r hj)
    apply hz0
    have h0 : (1 - r * j) * z = 0 := by rw [sub_mul, one_mul, mul_assoc, hr, sub_self]
    obtain ⟨v, hv⟩ := hunit.exists_left_inv
    calc z = (v * (1 - r * j)) * z := by rw [hv, one_mul]
      _ = 0 := by rw [mul_assoc, h0, mul_zero]
  have hzc : z * c i = z :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem i)).mp (hAle hzA)
  -- some `c j` with `c j z ≠ 0`
  obtain ⟨j, hj⟩ : ∃ j, c j * z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hz0
    calc z = (∑ j, c j) * z := by rw [hc.complete, one_mul]
      _ = 0 := by rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun j _ => hcon j
  rcases dichotomy hB (hcl j) (hcl i) with h0 | ⟨a, u, -, -, hiu, -, hau, -⟩
  · exact absurd (by rw [← hzc, ← mul_assoc]; exact h0 z) hj
  set w := u * z with hw
  have hw0 : w ≠ 0 := fun h => hj (by rw [← hau, mul_assoc, ← hw, h, mul_zero])
  have hwc : w * c i = w := by rw [hw, mul_assoc, hzc]
  have hcw : c i * w = w := by rw [hw, ← mul_assoc, hiu]
  have hJw : ∀ j ∈ Ring.jacobson R, j * w = 0 := fun j hj => by
    rw [hw, ← mul_assoc]; exact hJz _ ((Ring.jacobson R).mul_mem_right u hj)
  obtain ⟨r₁, k, hk, hsum⟩ := hm.exists_inv hcm
  refine ⟨r₁ * c i * w, by rw [mul_assoc, hwc], ?_, ?_⟩
  · intro h0
    have hr₁J : r₁ * c i ∉ Ring.jacobson R := fun hJ =>
      hm.ne_top ((Ideal.eq_top_iff_one m).mpr (hsum ▸ m.add_mem (hJm hJ) hk))
    obtain ⟨t, ht⟩ := exists_sub_mul_mem_jacobson (hcl i)
      (by rw [mul_assoc, (hc.idem i).eq]) hr₁J
    apply hw0
    calc w = (c i - t * (r₁ * c i)) * w + t * (r₁ * c i * w) := by
          rw [sub_mul, hcw, mul_assoc t]; abel
      _ = 0 := by rw [hJw _ ht, h0, mul_zero, add_zero]
  · intro s hs
    have hxm : s * (r₁ * c i) ∈ m := by
      have : s * (r₁ * c i) = s - s * k := by
        rw [eq_sub_iff_add_eq, ← mul_add, hsum, mul_one]
      rw [this]; exact m.sub_mem hs (m.mul_mem_left s hk)
    have hxJ : s * (r₁ * c i) ∈ Ring.jacobson R := by
      by_contra hxJ
      obtain ⟨t, ht⟩ := exists_sub_mul_mem_jacobson (hcl i)
        (by rw [mul_assoc, mul_assoc, (hc.idem i).eq]) hxJ
      apply hcm
      have : c i = (c i - t * (s * (r₁ * c i))) + t * (s * (r₁ * c i)) := by abel
      rw [this]; exact m.add_mem (hJm ht) (m.mul_mem_left t hxm)
    have := hJw _ hxJ
    rw [mul_assoc s] at this
    exact this

omit [IsArtinianRing R] [IsPrincipalIdealRing R] in
/-- With no isomorphic partner, a local idempotent of the family is central. -/
theorem central_of_no_partner {n : ℕ} {c : Fin n → R} (hc : CompleteOrthogonalIdempotents c)
    (i : Fin n) (h : ∀ k, k ≠ i → ∀ r, c i * r * c k = 0 ∧ c k * r * c i = 0) (r : R) :
    c i * r = r * c i := by
  classical
  have h1 : c i * r = c i * r * c i := by
    calc c i * r = c i * r * ∑ k, c k := by rw [hc.complete, mul_one]
      _ = ∑ k, c i * r * c k := Finset.mul_sum _ _ _
      _ = c i * r * c i := Finset.sum_eq_single i (fun k _ hk => (h k hk r).1) (by simp)
  have h2 : r * c i = c i * r * c i := by
    calc r * c i = (∑ k, c k) * r * c i := by rw [hc.complete, one_mul]
      _ = ∑ k, c k * r * c i := by rw [Finset.sum_mul, Finset.sum_mul]
      _ = c i * r * c i := Finset.sum_eq_single i (fun k _ hk => (h k hk r).2) (by simp)
  rw [h1, h2]

/-- **Annihilators in a central uniserial block.**  If `e` is a central idempotent with `R e`
uniserial (left Artinian, left PIR), every left ideal `K ⊆ R e` is `{u ∈ R e | u w = 0}` for some
`w ∈ R e`.  The map `P = R w ↦ ann_{Re}(w)` on the (finite) chain of left ideals below `R e` is
injective, since `R e / ann_{Re}(w) ≅ R w` and comparable left ideals of equal length coincide;
so it is onto. -/
theorem exists_ann_eq {e : R} (he : IsIdempotentElem e) (hcen : ∀ r, e * r = r * e)
    (hL : LChain e) (K : Ideal R) (hK : K ≤ Ideal.span {e}) :
    ∃ w, w * e = w ∧ ∀ u ∈ Ideal.span {e}, u * w = 0 ↔ u ∈ K := by
  classical
  let S : Set (Ideal R) := {P | P ≤ Ideal.span {e}}
  have hSch : IsChain (· < ·) S := by
    intro P hP P' hP' hne
    rcases hL P P' hP hP' with h | h
    · exact Or.inl (lt_of_le_of_ne h hne)
    · exact Or.inr (lt_of_le_of_ne h (Ne.symm hne))
  have hSfin : S.Finite := hSch.finite_of_wellFoundedLT_of_wellFoundedGT
  let annE : R → Ideal R := fun w =>
    Ideal.span {e} ⊓ LinearMap.ker (LinearMap.toSpanSingleton R R w)
  have hannE : ∀ w u, u ∈ annE w ↔ u ∈ Ideal.span {e} ∧ u * w = 0 := by
    intro w u; simp [annE, LinearMap.toSpanSingleton_apply]
  let gen : Ideal R → R := fun P => Submodule.IsPrincipal.generator P
  have hgen : ∀ P : Ideal R, Ideal.span {gen P} = P := fun P => Ideal.span_singleton_generator P
  have hiso : ∀ w ∈ Ideal.span {e}, Nonempty ((↥(Ideal.span {e}) ⧸
      Submodule.comap (Ideal.span {e}).subtype (annE w)) ≃ₗ[R] ↥(Ideal.span {w})) := by
    intro w hw
    have hwe : w * e = w := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp hw
    let ρ : ↥(Ideal.span {e}) →ₗ[R] ↥(Ideal.span {w}) :=
      (LinearMap.toSpanSingleton R R w).restrict (p := Ideal.span {e}) (q := Ideal.span {w})
        (fun y _ => by
          simpa [LinearMap.toSpanSingleton_apply] using
            Ideal.mul_mem_left _ y (Ideal.mem_span_singleton_self w))
    have hρ : ∀ y, (ρ y : R) = y * w := fun y => by simp [ρ, LinearMap.toSpanSingleton_apply]
    have hsurj : Function.Surjective ρ := by
      rintro ⟨y, hy⟩
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      refine ⟨⟨r * e, Ideal.mul_mem_left _ r (Ideal.mem_span_singleton_self e)⟩,
        Subtype.ext ?_⟩
      rw [hρ]
      change r * e * w = r * w
      rw [mul_assoc, hcen, hwe]
    have hker : LinearMap.ker ρ = Submodule.comap (Ideal.span {e}).subtype (annE w) := by
      ext y
      rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, hannE]
      constructor
      · intro h; exact ⟨y.property, by rw [← hρ, h]; rfl⟩
      · intro h; exact Subtype.ext (by rw [hρ]; exact h.2)
    exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (ρ.quotKerEquivOfSurjective hsurj)⟩
  have hinj : ∀ P ∈ S, ∀ P' ∈ S, annE (gen P) = annE (gen P') → P = P' := by
    intro P hP P' hP' h
    obtain ⟨i1⟩ := hiso _ (hP (Submodule.IsPrincipal.generator_mem P))
    obtain ⟨i2⟩ := hiso _ (hP' (Submodule.IsPrincipal.generator_mem P'))
    rw [h] at i1
    have hlen : Module.length R ↥P = Module.length R ↥P' := by
      have := (i1.symm.trans i2).length_eq
      rwa [hgen, hgen] at this
    rw [Module.length_submodule, Module.length_submodule] at hlen
    rcases hL P P' hP hP' with hle | hle
    · by_contra hne
      exact (Submodule.height_strictMono (lt_of_le_of_ne hle hne)).ne hlen
    · by_contra hne
      exact (Submodule.height_strictMono (lt_of_le_of_ne hle (Ne.symm hne))).ne hlen.symm
  have : Finite S := hSfin.to_subtype
  let Φ : S → S := fun P => ⟨annE (gen P), (inf_le_left : annE (gen P) ≤ Ideal.span {e})⟩
  have hΦ : Function.Injective Φ := fun P P' h =>
    Subtype.ext (hinj P P.property P' P'.property (congrArg Subtype.val h))
  obtain ⟨P, hP⟩ := (Finite.injective_iff_surjective.mp hΦ) ⟨K, hK⟩
  have hPK : annE (gen P) = K := congrArg Subtype.val hP
  refine ⟨gen P, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp
    (P.property (Submodule.IsPrincipal.generator_mem _)), fun u hu => ?_⟩
  rw [← hPK, hannE]
  exact ⟨fun h => ⟨hu, h⟩, fun h => h.2⟩

/-- **The double-annihilator separation**: in a left Artinian, left principal ideal, left CS ring,
for every left ideal `B` and `b ∉ B` there is `c` with `B c = 0` and `b c ≠ 0`. -/
theorem exists_mul_ne_zero (hcs : P_110.left R) {B : Ideal R} {b : R} (hb : b ∉ B) :
    ∃ c : R, (∀ x ∈ B, x * c = 0) ∧ b * c ≠ 0 := by
  classical
  have hB : BlockCond R := blockCond_of_isPrincipalIdealRing
  obtain ⟨N, hBN, hbN, hNmax, hm⟩ := exists_maxAvoid hb
  set m : Ideal R := Submodule.comap (LinearMap.toSpanSingleton R R b) N with hmdef
  have hmemm : ∀ x : R, x ∈ m ↔ x * b ∈ N := fun x => by
    simp [m, Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  obtain ⟨n, c, hc, hcl⟩ := exists_local_family (R := R)
  obtain ⟨i, hi⟩ : ∃ i, c i ∉ m := by
    by_contra hcon
    push Not at hcon
    apply hm.ne_top
    rw [Ideal.eq_top_iff_one, ← hc.complete]
    exact Submodule.sum_mem _ fun j _ => hcon j
  by_cases hp : ∃ k, k ≠ i ∧ ∃ a u : R, a * c k = a ∧ a * u = c i
  · obtain ⟨k, hki, a, u, hak, hau⟩ := hp
    have hinj := rInj_one_of_partner hcs hc hcl hki hak hau
    obtain ⟨c₀, hc₀e, hc₀, hc₀m⟩ := exists_socle_elt hc hcl i m hi
    obtain ⟨y, hNy, hby⟩ := exists_mul_ne_zero_of_rInj hinj hc₀e hc₀
      (fun s hs => hc₀m s ((hmemm s).mpr hs))
    exact ⟨y, fun x hx => hNy x (hBN hx), hby⟩
  · have hno : ∀ k, k ≠ i → ∀ r, c i * r * c k = 0 ∧ c k * r * c i = 0 := by
      intro k hki r
      constructor
      · rcases dichotomy hB (hcl i) (hcl k) with h | ⟨a, u, -, hak, -, -, hau, -⟩
        · exact h r
        · exact absurd ⟨k, hki, a, u, hak, hau⟩ hp
      · rcases dichotomy hB (hcl k) (hcl i) with h | ⟨a, u, -, -, -, huk, -, hua⟩
        · exact h r
        · exact absurd ⟨k, hki, u, a, huk, hua⟩ hp
    have hcen := central_of_no_partner hc i hno
    set e := c i with he
    have hee : IsIdempotentElem e := hc.idem i
    have h1e : 1 - e ∈ N := by
      by_contra h
      have hlt : N < N ⊔ Ideal.span {1 - e} :=
        lt_of_le_of_ne le_sup_left fun heq =>
          h (heq ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
      have hbI : b ∈ N ⊔ Ideal.span {1 - e} := by
        by_contra hcon
        exact hNmax _ (hBN.trans le_sup_left) hcon hlt
      obtain ⟨n', hn', y', hy', hsum⟩ := Submodule.mem_sup.mp hbI
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy'
      apply hi
      rw [hmemm, ← hsum, mul_add, ← mul_assoc, hcen r, mul_assoc, mul_sub, mul_one, hee.eq,
        sub_self, mul_zero, add_zero]
      exact N.mul_mem_left e hn'
    obtain ⟨w, hwe, hw⟩ := exists_ann_eq hee hcen (lchain_of_local (hcl i))
      (N ⊓ Ideal.span {e}) inf_le_right
    have hew : e * w = w := by rw [hcen, hwe]
    have hmemE : ∀ x : R, x * e ∈ Ideal.span {e} := fun x =>
      Ideal.mul_mem_left _ x (Ideal.mem_span_singleton_self e)
    refine ⟨w, fun x hx => ?_, fun h0 => ?_⟩
    · have hxe : x * e ∈ N ⊓ Ideal.span {e} :=
        ⟨by rw [← hcen]; exact N.mul_mem_left e (hBN hx), hmemE x⟩
      rw [← hew, ← mul_assoc]
      exact (hw _ (hmemE x)).mpr hxe
    · have hbe : b * e ∈ N := ((hw _ (hmemE b)).mp (by rw [mul_assoc, hew, h0])).1
      apply hbN
      have hb1 : b * (1 - e) ∈ N := N.mul_mem_left b h1e
      have : b = b * e + b * (1 - e) := by rw [mul_sub, mul_one]; abel
      rw [this]; exact N.add_mem hbe hb1

/-- **A left Artinian, left principal ideal, left CS ring is left dual.** -/
theorem P_91_left (hcs : P_110.left R) : P_91.left R := by
  intro B
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨fun hx => ?_, fun hx y hy => hy x hx⟩
  by_contra hxB
  obtain ⟨y, hBy, hxy⟩ := exists_mul_ne_zero hcs hxB
  exact hxy (hx y hBy)

end Main

end PIRCSDual

end DartLean
