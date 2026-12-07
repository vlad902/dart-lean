module

public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.Rings.R_190.NormalForm

@[expose] public section

namespace DartLean

variable {prm : R_190.Param}

/-! # `PROP_000009` (prime) holds for `RING_000190`

DART records `PROP_000009` `has_on_left = true` for `RING_000190`, symmetric, with the reason
*"Using the `xRy` criterion, and the grading mentioned in the article"*.  This file carries that
argument out on the normal form of `NormalForm.lean`. -/

/-! ### List combinatorics: splitting at a marker, and the long bridge -/

/-- A prefix of `l₁ ++ N :: l₂` that avoids `N` is a prefix of `l₁`. -/
theorem prefix_split_190 {N : ℕ} :
    ∀ (l₁ l₂ t : List ℕ), t <+: l₁ ++ N :: l₂ → N ∉ t → t <+: l₁ := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ t ht hN
      cases t with
      | nil => exact List.nil_prefix
      | cons c t' =>
          exfalso
          obtain ⟨u, hu⟩ := ht
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hu
          exact hN (hu.1 ▸ List.mem_cons_self)
  | cons c l₁' ih =>
      intro l₂ t ht hN
      cases t with
      | nil => exact List.nil_prefix
      | cons d t' =>
          obtain ⟨u, hu⟩ := ht
          simp only [List.cons_append, List.cons.injEq] at hu
          obtain ⟨rfl, hu2⟩ := hu
          have ht' : t' <+: l₁' ++ N :: l₂ := ⟨u, hu2⟩
          have hN' : N ∉ t' := fun h => hN (List.mem_cons_of_mem _ h)
          exact List.cons_prefix_cons.mpr ⟨rfl, ih l₂ t' ht' hN'⟩

/-- An infix of `l₁ ++ N :: l₂` that avoids `N` is an infix of `l₁` or of `l₂`. -/
theorem infix_split_190 {N : ℕ} :
    ∀ (l₁ l₂ t : List ℕ), t <:+: l₁ ++ N :: l₂ → N ∉ t → t <:+: l₁ ∨ t <:+: l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ t ht hN
      obtain ⟨s, u, hs⟩ := ht
      cases s with
      | nil =>
          right
          have hpre : t <+: [] ++ N :: l₂ := ⟨u, by simpa using hs⟩
          have := prefix_split_190 [] l₂ t hpre hN
          rw [List.prefix_nil.mp this]
          exact List.nil_infix
      | cons c s' =>
          right
          refine ⟨s', u, ?_⟩
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hs
          exact hs.2
  | cons c l₁' ih =>
      intro l₂ t ht hN
      obtain ⟨s, u, hs⟩ := ht
      cases s with
      | nil =>
          left
          have hpre : t <+: (c :: l₁') ++ N :: l₂ := ⟨u, by simpa using hs⟩
          exact (prefix_split_190 (c :: l₁') l₂ t hpre hN).isInfix
      | cons d s' =>
          simp only [List.cons_append, List.cons.injEq] at hs
          obtain ⟨rfl, hs2⟩ := hs
          rcases ih l₂ t ⟨s', u, hs2⟩ hN with h | h
          · exact Or.inl (h.trans (List.infix_cons (List.infix_refl _)))
          · exact Or.inr h

/-- Splitting a list at an occurrence of a marker `N` that the two prefixes avoid. -/
theorem split_first_190 {N : ℕ} :
    ∀ (p p' q q' : List ℕ), (∀ i ∈ p, i ≠ N) → (∀ i ∈ p', i ≠ N) →
      p ++ N :: q = p' ++ N :: q' → p = p' ∧ q = q' := by
  intro p
  induction p with
  | nil =>
      intro p' q q' _ hp' h
      cases p' with
      | nil => simpa using h
      | cons c p'' =>
          exfalso
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          exact hp' c List.mem_cons_self h.1.symm
  | cons c p ih =>
      intro p' q q' hp hp' h
      cases p' with
      | nil =>
          exfalso
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          exact hp c List.mem_cons_self h.1
      | cons c' p'' =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h2⟩ := h
          obtain ⟨h3, h4⟩ := ih p'' q q'
            (fun i hi => hp i (List.mem_cons_of_mem _ hi))
            (fun i hi => hp' i (List.mem_cons_of_mem _ hi)) h2
          exact ⟨by rw [h3], h4⟩

/-- **The long bridge.**  Two good block lists joined by one sufficiently large block stay
good: a bad window either sits inside one of the halves, or contains the bridge block `N` and is
therefore longer than the whole list. -/
theorem not_badL190_bridge {l₁ l₂ : List ℕ} {N : ℕ} (h1 : ¬ BadL190 l₁) (h2 : ¬ BadL190 l₂)
    (hlen : l₁.length + l₂.length + 1 < 2 ^ N + 2) :
    ¬ BadL190 (l₁ ++ N :: l₂) := by
  rintro ⟨k, hk, t, ht, hlent, hle⟩
  by_cases hNt : N ∈ t
  · have hNk : N ≤ k := hle N hNt
    have hpow : (2 : ℕ) ^ N ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hNk
    have hlt : t.length ≤ (l₁ ++ N :: l₂).length := ht.length_le
    simp only [List.length_append, List.length_cons] at hlt
    omega
  · rcases infix_split_190 l₁ l₂ t ht hNt with h | h
    · exact h1 ⟨k, hk, t, h, hlent, hle⟩
    · exact h2 ⟨k, hk, t, h, hlent, hle⟩


/-! ### Separating the right `ℚ(X)`-coefficients

Every junction of a normal-form word with the inserted bridge contributes a *single* rational
coordinate `μ_t(s · f)` of the product of the right coefficient `s ∈ S` of the left factor with a
scalar `f` we get to choose.  Since several basis vectors `s` can occur in the same word, the
junction coefficient is a sum `Σ_s e_s · μ_t(s f)`; the lemma below says that such a sum can
always be made nonzero by choosing `f`, which is what lets us keep one chosen monomial alive. -/

/-- The coordinate functional of DART's basis `S` at `t`. -/
noncomputable def muS_190 (t : SIdx190 prm) : RatFunc ℚ →ₗ[ℚ] ℚ :=
  (Finsupp.lapply t).comp (basis_190 prm).repr.toLinearMap

theorem muS_190_apply (t : SIdx190 prm) (c : RatFunc ℚ) : muS_190 t c = (basis_190 prm).repr c t := rfl

theorem muS_190_one_eq (prm : R_190.Param) : muS_190 (one_S190 prm) = mu1_190 prm := rfl

theorem muS_190_basis_self (s : SIdx190 prm) : muS_190 s (s : RatFunc ℚ) = 1 := by
  rw [muS_190_apply, repr_190_coe, Finsupp.single_eq_same]

theorem muS_190_basis_ne {s t : SIdx190 prm} (h : s ≠ t) : muS_190 t (s : RatFunc ℚ) = 0 := by
  rw [muS_190_apply, repr_190_coe]
  exact Finsupp.single_apply_eq_zero.mpr fun hst => absurd hst (Ne.symm h)

/-- `ℚ`-linearity of the coordinate functionals, stated multiplicatively.

`RatFunc ℚ` carries two non-defeq `SMul ℚ`-instances (the one instance search picks, and the one
its `Module ℚ`-structure uses), so `ℚ`-scalars are written throughout this file as
multiplication by `algebraMap ℚ (ℚ(X))`, never as `•`. -/
theorem muS_190_algMul (t : SIdx190 prm) (q : ℚ) (x : RatFunc ℚ) :
    muS_190 t (algebraMap ℚ (RatFunc ℚ) q * x) = q * muS_190 t x := by
  rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]

theorem mu1_190_algebraMap (prm : R_190.Param) (q : ℚ) : mu1_190 prm (algebraMap ℚ (RatFunc ℚ) q) = q := by
  have h := muS_190_algMul (one_S190 prm) q 1
  rw [mul_one] at h
  rw [← muS_190_one_eq]
  rw [h, show muS_190 (one_S190 prm) 1 = 1 from muS_190_basis_self (one_S190 prm), mul_one]

theorem repr_eq_zero_190 {c : RatFunc ℚ} (h : ∀ t, (basis_190 prm).repr c t = 0) : c = 0 := by
  have hz : (basis_190 prm).repr c = 0 := Finsupp.ext h
  simpa using congrArg (basis_190 prm).repr.symm hz

/-- **Junction separation.**  Given a finite family `e` of `ℚ(X)`-coefficients attached to basis
vectors `σ j ∈ S`, with `e j₀ ≠ 0` and `σ` injective at `j₀` on the nonzero part, some scalar `f`
makes the junction coefficient `Σ_j μ_t(σ j · f) · e j` nonzero.

This is what makes the `xRy` criterion work at an `a`/`b` junction: the junction only sees the
single coordinate `μ_t` of the product of the right coefficient with `f`, so a priori the whole
top layer could conspire to cancel; it cannot, because the functionals `f ↦ μ_t(s f)` attached to
distinct basis vectors `s ∈ S` are linearly independent (evaluate at `f = z⁻¹ t`). -/
theorem exists_sum_muS_ne_zero_190 {ι : Type*} (T : Finset ι) (σ : ι → SIdx190 prm)
    (e : ι → RatFunc ℚ) (t : SIdx190 prm) {j₀ : ι} (hj₀ : j₀ ∈ T) (he : e j₀ ≠ 0)
    (hinj : ∀ j ∈ T, e j ≠ 0 → σ j = σ j₀ → j = j₀) :
    ∃ f : RatFunc ℚ,
      ∑ j ∈ T, algebraMap ℚ (RatFunc ℚ) (muS_190 t ((σ j : RatFunc ℚ) * f)) * e j ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : SIdx190 prm, muS_190 t₀ (e j₀) ≠ 0 := by
    by_contra h
    push Not at h
    exact he (repr_eq_zero_190 h)
  set z : RatFunc ℚ :=
    ∑ j ∈ T, algebraMap ℚ (RatFunc ℚ) (muS_190 t₀ (e j)) * (σ j : RatFunc ℚ) with hzdef
  have hzrepr : muS_190 (σ j₀) z = muS_190 t₀ (e j₀) := by
    rw [hzdef, map_sum, Finset.sum_eq_single_of_mem j₀ hj₀ ?_]
    · rw [muS_190_algMul, muS_190_basis_self, mul_one]
    · intro b hb hne
      rw [muS_190_algMul]
      by_cases hb2 : σ b = σ j₀
      · by_cases he2 : e b = 0
        · rw [he2, map_zero, zero_mul]
        · exact absurd (hinj b hb he2 hb2) hne
      · rw [muS_190_basis_ne hb2, mul_zero]
  have hz : z ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hzrepr
    exact ht₀ hzrepr.symm
  have key : ∀ f : RatFunc ℚ, muS_190 t (z * f) = 0 := by
    intro f
    have h1 := congrArg (muS_190 t₀) (hcon f)
    rw [map_sum, map_zero] at h1
    have h2 : z * f
        = ∑ j ∈ T, algebraMap ℚ (RatFunc ℚ) (muS_190 t₀ (e j)) * ((σ j : RatFunc ℚ) * f) := by
      rw [hzdef, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    rw [h2, map_sum, ← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [muS_190_algMul, muS_190_algMul, mul_comm]
  have hfin := key (z⁻¹ * (t : RatFunc ℚ))
  rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul, muS_190_basis_self] at hfin
  exact one_ne_zero hfin


/-! ### Expanding the action of a ring element through its normal form -/

theorem single_apply_ne_190 {M : Type*} [Zero M] {i j : Idx190 prm} (h : j ≠ i) (e : M) :
    (Finsupp.single i e) j = 0 :=
  Finsupp.single_apply_eq_zero.mpr fun hh => absurd hh h

theorem evL_mul_190 (x z : (R_190 prm)) : evL_190 prm (x * z) = rhoR_190 prm x (evL_190 prm z) := by
  rw [evL_190_apply, evL_190_apply, map_mul]
  rfl

/-- The normal form is a section: `σ (ev x) = x`. -/
theorem sigma190_evL_190 (x : (R_190 prm)) : sigma190 prm (evL_190 prm x) = x := by
  obtain ⟨y, rfl⟩ := sigma190_surjective prm x
  rw [evL_sigma190, sigma190_proj190]

/-- **The left-multiplication formula in normal form.**  The operator of `x` is the sum, over the
normal-form monomials of `x`, of the monomial's operator scaled by its left coefficient. -/
theorem rhoR_apply_eq_sum_190 (x : (R_190 prm)) (w : W190 prm) :
    rhoR_190 prm x w
      = ∑ j ∈ (evL_190 prm x).support, (evL_190 prm x j) • rhoR_190 prm (wordOf190 prm j) w := by
  conv_lhs => rw [← sigma190_evL_190 x]
  have hsig : sigma190 prm (evL_190 prm x)
      = ∑ j ∈ (evL_190 prm x).support, ιR_190 prm (evL_190 prm x j) * wordOf190 prm j := rfl
  rw [hsig, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, mul_apply_eq_comp, rhoR_190_ιR, scalOp190_apply]

theorem rhoR_coeff_190 (x : (R_190 prm)) (w : W190 prm) (ω : Idx190 prm) :
    (rhoR_190 prm x w) ω
      = ∑ j ∈ (evL_190 prm x).support, (evL_190 prm x j) * ((rhoR_190 prm (wordOf190 prm j) w) ω) := by
  rw [rhoR_apply_eq_sum_190, Finsupp.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [Finsupp.smul_apply, smul_eq_mul]




/-! ### The operators on a single normal-form monomial

`ℚ`-scalars on `W190` are written as `•` (that instance *is* the module one), but `ℚ`-scalars on
`RatFunc ℚ` are always written as multiplication by `algebraMap`. -/

theorem single_algebraMap_190 (ι : Idx190 prm) (q : ℚ) :
    Finsupp.single ι (algebraMap ℚ (RatFunc ℚ) q) = q • Finsupp.single ι (1 : RatFunc ℚ) := by
  rw [Finsupp.smul_single]
  congr 1
  rw [Algebra.smul_def, mul_one]

theorem single_algMul_190 (ι : Idx190 prm) (q : ℚ) (c : RatFunc ℚ) :
    Finsupp.single ι (algebraMap ℚ (RatFunc ℚ) q * c) = q • Finsupp.single ι c := by
  rw [Finsupp.smul_single, Algebra.smul_def]

theorem alphaOp_false_190 (m : GL190) (d : Bool) (t : SIdx190 prm) (c : RatFunc ℚ) :
    alphaOp190 prm (Finsupp.single (some (false, m, d, t)) c)
      = Finsupp.single (some (true, m, d, t)) (algebraMap ℚ (RatFunc ℚ) (mu1_190 prm c)) := by
  rw [alphaOp190_single]
  simp only [alphaTgt190, mu1Of190_apply]
  rw [single_algebraMap_190]

theorem alphaOp_true_190 (m : GL190) (d : Bool) (t : SIdx190 prm) (c : RatFunc ℚ) :
    alphaOp190 prm (Finsupp.single (some (true, m, d, t)) c) = 0 := by
  rw [alphaOp190_single]
  simp [alphaTgt190]

theorem betaOp_false_190 (m : GL190) (d : Bool) (t : SIdx190 prm) (c : RatFunc ℚ) :
    betaOp190 prm (Finsupp.single (some (false, m, d, t)) c) = 0 := by
  rw [betaOp190_single]
  simp [betaTgt190]

theorem betaOp_true_190 (m : GL190) (d : Bool) (t : SIdx190 prm) (c : RatFunc ℚ) :
    betaOp190 prm (Finsupp.single (some (true, m, d, t)) c)
      = lsumOf190 (fun t' => (blockIdx190 t').elim 0 fun j => consW190 j m d t) c := by
  rw [betaOp190_single]
  rfl

theorem consW190_of_bad (prm : R_190.Param) {j : ℕ} {m : GL190} {d : Bool} {t : SIdx190 prm}
    (h : ¬ ((∀ i ∈ j :: m.val, 0 < i) ∧ ¬ BadL190 (j :: m.val))) : consW190 j m d t = 0 := by
  classical
  rw [consW190, dite_eq_right h]

theorem blockOp_false_190 {j : ℕ} (hj : 0 < j) (m : GL190) (d : Bool) (t : SIdx190 prm)
    (c : RatFunc ℚ) :
    blockOp190 prm j (Finsupp.single (some (false, m, d, t)) c)
      = mu1_190 prm c • consW190 j m d t := by
  rw [blockOp190_apply, alphaOp_false_190, Finsupp.smul_single, smul_eq_mul, mul_comm,
    single_algMul_190, map_smul, betaOp190_single_true_xinv m d t hj]

theorem blockOp_false_ok_190 {j : ℕ} (hj : 0 < j) (m : GL190) (d : Bool) (t : SIdx190 prm)
    (c : RatFunc ℚ) (hg : (∀ i ∈ j :: m.val, 0 < i) ∧ ¬ BadL190 (j :: m.val)) :
    blockOp190 prm j (Finsupp.single (some (false, m, d, t)) c)
      = Finsupp.single (some (false, (⟨j :: m.val, hg⟩ : GL190), d, t))
          (algebraMap ℚ (RatFunc ℚ) (mu1_190 prm c)) := by
  rw [blockOp_false_190 hj, consW190_of_ok prm hg, single_algebraMap_190]

theorem blockOp_true_190 {j : ℕ} (m : GL190) (d : Bool) (t : SIdx190 prm) (c : RatFunc ℚ) :
    blockOp190 prm j (Finsupp.single (some (true, m, d, t)) c) = 0 := by
  rw [blockOp190_apply, alphaOp_true_190, smul_zero, map_zero]

/-! ### Block products acting on a monomial -/

theorem rhoR_coreProd_eq_prod_190 (prm : R_190.Param) (l : List ℕ) :
    rhoR_190 prm (coreProd_190 prm l) = (l.map (blockOp190 prm)).prod := by
  rw [coreProd_190, map_list_prod, List.map_map]
  rfl

theorem pfxSet190_empty_of_bad (prm : R_190.Param) {js : List ℕ} (h : BadL190 js) : PfxSet190 prm js = ∅ := by
  ext i
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨l, d, s, rfl, hpre⟩
  exact l.property.2 (h.mono hpre.isInfix)

/-- A block product whose concatenated block list carries one of Rowen's long relators kills
every monomial. -/
theorem coreProdAct_bad_190 (prm : R_190.Param) {l : List ℕ} (hpos : ∀ j ∈ l, 0 < j) {m : GL190} {d : Bool}
    {t : SIdx190 prm} (c : RatFunc ℚ) (hb : BadL190 (l ++ m.val)) :
    rhoR_190 prm (coreProd_190 prm l) (Finsupp.single (some (false, m, d, t)) c) = 0 := by
  obtain ⟨l', k, rfl⟩ : ∃ (l' : List ℕ) (k : ℕ), l = l' ++ [k] := by
    rcases List.eq_nil_or_concat l with rfl | ⟨l', k, rfl⟩
    · exact absurd (by simpa using hb) m.property.2
    · exact ⟨l', k, by rw [List.concat_eq_append]⟩
  have hk : 0 < k := hpos k (by simp)
  have hmem : blockOp190 prm k (Finsupp.single (some (false, m, d, t)) c)
      ∈ RS190 (PfxSet190 prm (k :: m.val)) := by
    rw [blockOp_false_190 hk]
    exact Submodule.smul_mem _ _
      (consW190_mem_RS190 (fun hb2 => ⟨⟨k :: m.val, hb2⟩, d, t, rfl, List.prefix_rfl⟩))
  have h2 := blockProd190_pfx prm l' (fun i hi => hpos i (by simp [hi])) (k :: m.val) _ hmem
  rw [pfxSet190_empty_of_bad prm (by simpa using hb), RS190_empty, Submodule.mem_bot] at h2
  rw [rhoR_coreProd_eq_prod_190, List.map_append, List.prod_append, mul_apply_eq_comp]
  simpa using h2

/-- A block product prepends its block list to a monomial, eating the left coefficient into the
single junction coordinate `μ₁`. -/
theorem coreProdAct_c_190 {l : List ℕ} (hpos : ∀ j ∈ l, 0 < j) (hne : l ≠ []) (m : GL190)
    (d : Bool) (t : SIdx190 prm) (c : RatFunc ℚ)
    (hg : (∀ i ∈ l ++ m.val, 0 < i) ∧ ¬ BadL190 (l ++ m.val)) :
    rhoR_190 prm (coreProd_190 prm l) (Finsupp.single (some (false, m, d, t)) c)
      = Finsupp.single (some (false, (⟨l ++ m.val, hg⟩ : GL190), d, t))
          (algebraMap ℚ (RatFunc ℚ) (mu1_190 prm c)) := by
  obtain ⟨l', k, rfl⟩ : ∃ (l' : List ℕ) (k : ℕ), l = l' ++ [k] := by
    rcases List.eq_nil_or_concat l with rfl | ⟨l', k, rfl⟩
    · exact absurd rfl hne
    · exact ⟨l', k, by rw [List.concat_eq_append]⟩
  have hk : 0 < k := hpos k (by simp)
  have hgk : (∀ i ∈ k :: m.val, 0 < i) ∧ ¬ BadL190 (k :: m.val) := by
    refine ⟨fun i hi => hg.1 i (by simp at hi ⊢; tauto), fun hbad => hg.2 ?_⟩
    refine hbad.mono ⟨l', [], ?_⟩
    simp
  have hg' : (∀ i ∈ l' ++ (k :: m.val), 0 < i) ∧ ¬ BadL190 (l' ++ (k :: m.val)) := by
    have hass : l' ++ (k :: m.val) = (l' ++ [k]) ++ m.val := by simp
    rw [hass]; exact hg
  have hstep : rhoR_190 prm (coreProd_190 prm (l' ++ [k]))
      (Finsupp.single (some (false, m, d, t)) c)
      = rhoR_190 prm (coreProd_190 prm l') (blockOp190 prm k (Finsupp.single (some (false, m, d, t)) c)) := by
    rw [coreProd_190_append, map_mul, mul_apply_eq_comp]
    congr 1
    rw [show coreProd_190 prm [k] = beta_190 prm k from by simp [coreProd_190_cons], rhoR_beta_190]
  rw [hstep, blockOp_false_ok_190 hk m d t c hgk, single_algebraMap_190, map_smul,
    coreProdAct190 prm l' (fun i hi => hpos i (by simp [hi])) ⟨k :: m.val, hgk⟩ d t hg',
    ← single_algebraMap_190]
  congr 2
  exact congrArg (fun z : GL190 => (false, z, d, t)) (Subtype.ext (by simp))



/-! ### A normal-form monomial acting on a monomial -/

theorem wordOf190_eq_core_190 (prm : R_190.Param) : ∀ (ε : Bool) (l : GL190) (δ : Bool) (s : SIdx190 prm),
    (ε = true ∨ δ = true ∨ l.val ≠ []) →
    wordOf190 prm (some (ε, l, δ, s))
      = core_190 prm (cond ε 1 0) l.val (cond δ 1 0) * ιR_190 prm (s : RatFunc ℚ) := by
  rintro ε ⟨lv, hlv⟩ δ s h
  cases ε
  · cases δ
    · cases lv with
      | nil => simp at h
      | cons j m => exact wordOf190_false_false_cons j m hlv s
    · exact wordOf190_false_true ⟨lv, hlv⟩ s
  · exact wordOf190_true ⟨lv, hlv⟩ δ s

theorem rhoR_word_apply_190 (ε : Bool) (l : GL190) (δ : Bool) (s : SIdx190 prm) (w : W190 prm)
    (hne : ε = true ∨ δ = true ∨ l.val ≠ []) :
    rhoR_190 prm (wordOf190 prm (some (ε, l, δ, s))) w
      = rhoR_190 prm (a_R190 prm ^ (cond ε 1 0 : ℕ)) (rhoR_190 prm (coreProd_190 prm l.val)
          (rhoR_190 prm (b_R190 prm ^ (cond δ 1 0 : ℕ)) ((s : RatFunc ℚ) • w))) := by
  rw [wordOf190_eq_core_190 prm ε l δ s hne, core_190, map_mul, map_mul, map_mul]
  change rhoR_190 prm (a_R190 prm ^ (cond ε 1 0 : ℕ)) (rhoR_190 prm (coreProd_190 prm l.val)
      (rhoR_190 prm (b_R190 prm ^ (cond δ 1 0 : ℕ)) (rhoR_190 prm (ιR_190 prm (s : RatFunc ℚ)) w))) = _
  rw [rhoR_190_ιR, scalOp190_apply]

theorem coreProdAct_on_true_190 {l : List ℕ} (hne : l ≠ []) (m : GL190) (d : Bool)
    (t : SIdx190 prm) (c : RatFunc ℚ) :
    rhoR_190 prm (coreProd_190 prm l) (Finsupp.single (some (true, m, d, t)) c) = 0 := by
  obtain ⟨l', k, rfl⟩ : ∃ (l' : List ℕ) (k : ℕ), l = l' ++ [k] := by
    rcases List.eq_nil_or_concat l with rfl | ⟨l', k, rfl⟩
    · exact absurd rfl hne
    · exact ⟨l', k, by rw [List.concat_eq_append]⟩
  rw [coreProd_190_append, map_mul, mul_apply_eq_comp,
    show rhoR_190 prm (coreProd_190 prm [k]) = blockOp190 prm k from by
      rw [show coreProd_190 prm [k] = beta_190 prm k from by simp [coreProd_190_cons], rhoR_beta_190],
    blockOp_true_190, map_zero]

/-- **(I)** A monomial whose word ends in `a` (`δ = false`), acting on a monomial whose word
starts with `b`: the block lists concatenate and the `a`/`b` junction contributes `μ₁`. -/
theorem wordAct_false_190 (prm : R_190.Param) {ε : Bool} {l : GL190} {s : SIdx190 prm} {m : GL190} {d : Bool}
    {t : SIdx190 prm} (hne : ε = true ∨ l.val ≠ []) (c : RatFunc ℚ)
    (hg : (∀ i ∈ l.val ++ m.val, 0 < i) ∧ ¬ BadL190 (l.val ++ m.val)) :
    rhoR_190 prm (wordOf190 prm (some (ε, l, false, s))) (Finsupp.single (some (false, m, d, t)) c)
      = Finsupp.single (some (ε, (⟨l.val ++ m.val, hg⟩ : GL190), d, t))
          (algebraMap ℚ (RatFunc ℚ) (mu1_190 prm ((s : RatFunc ℚ) * c))) := by
  rw [rhoR_word_apply_190 ε l false s _ (by tauto)]
  simp only [Bool.cond_false, pow_zero, map_one, one_apply_eq_self]
  rw [Finsupp.smul_single, smul_eq_mul]
  by_cases hl : l.val = []
  · have hεt : ε = true := by
      rcases hne with h | h
      · exact h
      · exact absurd hl h
    subst hεt
    have hm : (⟨l.val ++ m.val, hg⟩ : GL190) = m :=
      Subtype.ext (show l.val ++ m.val = m.val by rw [hl, List.nil_append])
    rw [congrArg (fun z : GL190 => (Finsupp.single (some (true, z, d, t))
      (algebraMap ℚ (RatFunc ℚ) (mu1_190 prm ((s : RatFunc ℚ) * c))) : W190 prm)) hm]
    rw [hl, show coreProd_190 prm [] = 1 from rfl, map_one, one_apply_eq_self]
    simp only [Bool.cond_true, pow_one, rhoR_190_a]
    exact alphaOp_false_190 m d t _
  · rw [coreProdAct_c_190 l.property.1 hl m d t _ hg]
    cases ε
    · simp only [Bool.cond_false, pow_zero, map_one, one_apply_eq_self]
    · simp only [Bool.cond_true, pow_one, rhoR_190_a]
      rw [alphaOp_false_190, mu1_190_algebraMap]

/-- **(II)** A monomial whose word ends in `b` kills every monomial whose word starts with `b`. -/
theorem wordAct_bb_190 (prm : R_190.Param) {ε : Bool} {l : GL190} {s : SIdx190 prm} {m : GL190} {d : Bool}
    {t : SIdx190 prm} (c : RatFunc ℚ) :
    rhoR_190 prm (wordOf190 prm (some (ε, l, true, s))) (Finsupp.single (some (false, m, d, t)) c)
      = 0 := by
  rw [rhoR_word_apply_190 ε l true s _ (by tauto)]
  simp only [Bool.cond_true, pow_one, rhoR_190_b]
  rw [Finsupp.smul_single, smul_eq_mul, betaOp_false_190, map_zero, map_zero]

/-- **(IV)** A monomial whose word ends in `a` kills every monomial whose word starts with `a`. -/
theorem wordAct_aa_190 (prm : R_190.Param) {ε : Bool} {l : GL190} {s : SIdx190 prm} {m : GL190} {d : Bool}
    {t : SIdx190 prm} (hne : ε = true ∨ l.val ≠ []) (c : RatFunc ℚ) :
    rhoR_190 prm (wordOf190 prm (some (ε, l, false, s))) (Finsupp.single (some (true, m, d, t)) c)
      = 0 := by
  rw [rhoR_word_apply_190 ε l false s _ (by tauto)]
  simp only [Bool.cond_false, pow_zero, map_one, one_apply_eq_self]
  rw [Finsupp.smul_single, smul_eq_mul]
  by_cases hl : l.val = []
  · have hεt : ε = true := by
      rcases hne with h | h
      · exact h
      · exact absurd hl h
    subst hεt
    rw [hl, show coreProd_190 prm [] = 1 from rfl, map_one, one_apply_eq_self]
    simp only [Bool.cond_true, pow_one, rhoR_190_a]
    exact alphaOp_true_190 m d t _
  · rw [coreProdAct_on_true_190 hl m d t _, map_zero]

/-- **(III)** A monomial whose word ends in `b`, acting on a monomial whose word starts with
`a`: the `b`/`a` junction spreads over all blocks `β_j`, one for each negative power of `X`
occurring in the junction scalar. -/
theorem wordAct_ba_190 (prm : R_190.Param) {ε : Bool} {l : GL190} {s : SIdx190 prm} {m : GL190} {d : Bool}
    {t : SIdx190 prm} (c : RatFunc ℚ) :
    rhoR_190 prm (wordOf190 prm (some (ε, l, true, s))) (Finsupp.single (some (true, m, d, t)) c)
      = lsumOf190 (fun t' => rhoR_190 prm (a_R190 prm ^ (cond ε 1 0 : ℕ))
          (rhoR_190 prm (coreProd_190 prm l.val) ((blockIdx190 t').elim 0 fun j => consW190 j m d t)))
          ((s : RatFunc ℚ) * c) := by
  rw [rhoR_word_apply_190 ε l true s _ (by tauto)]
  simp only [Bool.cond_true, pow_one, rhoR_190_b]
  rw [Finsupp.smul_single, smul_eq_mul, betaOp_true_190,
    map_lsumOf190 (rhoR_190 prm (coreProd_190 prm l.val)),
    map_lsumOf190 (rhoR_190 prm (a_R190 prm ^ (cond ε 1 0 : ℕ)))]



/-! ### Which indices can occur in a normal form -/

theorem augQ_190_beta (prm : R_190.Param) (j : ℕ) : augQ_190 prm (beta_190 prm j) = 0 := by
  rw [beta_190, augQ_190_π, aug_190_bxa]

theorem augQ_190_coreProd (prm : R_190.Param) {l : List ℕ} (hne : l ≠ []) : augQ_190 prm (coreProd_190 prm l) = 0 := by
  obtain ⟨j, l', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [coreProd_190_cons, map_mul, augQ_190_beta, zero_mul]

theorem augQ_190_wordOf {i : Idx190 prm} (hi : i ≠ none) : augQ_190 prm (wordOf190 prm i) = 0 := by
  match i with
  | none => exact absurd rfl hi
  | some (ε, ⟨lv, hlv⟩, δ, s) =>
      by_cases hred : ε = false ∧ δ = false ∧ lv = []
      · obtain ⟨rfl, rfl, rfl⟩ := hred
        rw [wordOf190_false_false_nil, map_zero]
      · rw [wordOf190_eq_core_190 prm ε ⟨lv, hlv⟩ δ s (by
          rcases ε with _ | _
          · rcases δ with _ | _
            · exact Or.inr (Or.inr (by
                intro hnil; exact hred ⟨rfl, rfl, hnil⟩))
            · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl), core_190]
        simp only [map_mul]
        rcases ε with _ | _
        · rcases δ with _ | _
          · have hne : lv ≠ [] := fun hnil => hred ⟨rfl, rfl, hnil⟩
            rw [augQ_190_coreProd prm hne]
            simp
          · simp [augQ_190_b]
        · simp [augQ_190_a]

theorem augQ_sigma190 (y : W190 prm) : augQ_190 prm (sigma190 prm y) = y none := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]; simp
  | single i e =>
      rw [sigma190_single, map_mul, augQ_190_ιR]
      match i with
      | none => rw [wordOf190_none, map_one, mul_one, Finsupp.single_eq_same]
      | some z =>
          rw [augQ_190_wordOf (by simp), mul_zero,
            single_apply_ne_190 (by simp) e]

theorem proj190_none_190 (y : W190 prm) : proj190 prm y none = y none := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hf, hg]
  | single i e =>
      rw [proj190_single]
      match i with
      | none => rfl
      | some (true, l, d, s) => rfl
      | some (false, l, true, s) => rfl
      | some (false, ⟨[], h⟩, false, s) =>
          rw [projTgt190]
          rw [single_apply_ne_190 (by simp) e]
          rfl
      | some (false, ⟨j :: m, h⟩, false, s) => rfl

theorem proj190_nil_false_190 (y : W190 prm) {l : GL190} (hl : l.val = []) (s : SIdx190 prm) :
    proj190 prm y (some (false, l, false, s)) = 0 := by
  have hlm : l = (⟨[], by simp, not_badL190_nil⟩ : GL190) := Subtype.ext hl
  subst hlm
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, add_zero]
  | single i e =>
      rw [proj190_single]
      match i with
      | none => exact single_apply_ne_190 (by simp) e
      | some (true, l', d', s') => exact single_apply_ne_190 (by simp) e
      | some (false, l', true, s') =>
          refine single_apply_ne_190 ?_ e
          simp
      | some (false, ⟨[], h⟩, false, s') =>
          rw [projTgt190]
          rfl
      | some (false, ⟨j :: m, h⟩, false, s') =>
          refine single_apply_ne_190 ?_ e
          simp

/-- The degree-zero coordinate of a normal form is the augmentation. -/
theorem evL_190_none (x : (R_190 prm)) : evL_190 prm x none = augQ_190 prm x := by
  conv_rhs => rw [← sigma190_evL_190 x]
  obtain ⟨y, hy⟩ : ∃ y, evL_190 prm x = proj190 prm y :=
    ⟨evL_190 prm x, by rw [← evL_sigma190, sigma190_evL_190]⟩
  rw [augQ_sigma190, hy, proj190_none_190]

/-- The redundant index family never occurs in a normal form. -/
theorem evL_190_nil_false (x : (R_190 prm)) {l : GL190} (hl : l.val = []) (s : SIdx190 prm) :
    evL_190 prm x (some (false, l, false, s)) = 0 := by
  obtain ⟨y, hy⟩ : ∃ y, evL_190 prm x = proj190 prm y :=
    ⟨evL_190 prm x, by rw [← evL_sigma190, sigma190_evL_190]⟩
  rw [hy, proj190_nil_false_190 y hl s]



/-! ### Choosing the bridge block

The bridge block `β_N` inserted between the two factors has to be (i) large enough that the
concatenated block list carries none of Rowen's long relators, and (ii) larger than every block
exponent occurring in either factor, so that the concatenation can be split again at `N`. -/

/-- A crude bound on an index: it dominates both the length and every entry of its block list. -/
def idxBound190 (prm : R_190.Param) : Idx190 prm → ℕ
  | none => 0
  | some (_, l, _, _) => l.val.length + l.val.sum

/-- A crude bound on all indices occurring in a normal form. -/
noncomputable def wBound190 (w : W190 prm) : ℕ := w.support.sup (idxBound190 prm)

theorem length_le_wBound190 {w : W190 prm} {ε : Bool} {l : GL190} {δ : Bool} {s : SIdx190 prm}
    (h : some (ε, l, δ, s) ∈ w.support) : l.val.length ≤ wBound190 w := by
  rw [wBound190]
  have := Finset.le_sup (f := idxBound190 prm) h
  simp only [idxBound190] at this
  omega

theorem entry_le_wBound190 {w : W190 prm} {ε : Bool} {l : GL190} {δ : Bool} {s : SIdx190 prm}
    (h : some (ε, l, δ, s) ∈ w.support) {j : ℕ} (hj : j ∈ l.val) : j ≤ wBound190 w := by
  rw [wBound190]
  have h1 := Finset.le_sup (f := idxBound190 prm) h
  simp only [idxBound190] at h1
  have h2 : j ≤ l.val.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) j hj
  omega

theorem two_pow_bound_190 (K : ℕ) : K + K + 1 < 2 ^ (K + 1) + 2 := by
  have h : K < 2 ^ K := Nat.lt_two_pow_self
  have h2 : (2 : ℕ) ^ (K + 1) = 2 * 2 ^ K := by ring
  omega

/-- Goodness of a bridged concatenation, for any two block lists bounded by `K`. -/
theorem bridge_good_190 {K : ℕ} (l m : GL190) (hl : l.val.length ≤ K) (hm : m.val.length ≤ K) :
    (∀ i ∈ l.val ++ (K + 1) :: m.val, 0 < i) ∧ ¬ BadL190 (l.val ++ (K + 1) :: m.val) := by
  refine ⟨fun i hi => ?_, not_badL190_bridge l.property.2 m.property.2 ?_⟩
  · rcases List.mem_append.mp hi with h | h
    · exact l.property.1 i h
    · rcases List.mem_cons.mp h with rfl | h
      · omega
      · exact m.property.1 i h
  · have := two_pow_bound_190 K
    omega




/-! ### The `b`/`a` junction, coordinate by coordinate -/

theorem blockIdx190_eq_some_190 {t' : SIdx190 prm} {j : ℕ} (h : blockIdx190 t' = some j) :
    t' = xinv_S190 prm j := by
  classical
  rw [blockIdx190] at h
  split at h
  · rename_i hex
    have hj : hex.choose = j := Option.some_inj.mp h
    exact Subtype.ext (by rw [hex.choose_spec.2, hj]; rfl)
  · simp at h

theorem lsumOf190_coeff_190 {g : SIdx190 prm → W190 prm} (e : RatFunc ℚ) (ω : Idx190 prm) (t₁ : SIdx190 prm)
    (h : ∀ t', t' ≠ t₁ → (g t') ω = 0) :
    (lsumOf190 g e) ω = algebraMap ℚ (RatFunc ℚ) (muS_190 t₁ e) * ((g t₁) ω) := by
  classical
  rw [lsumOf190_apply, Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  by_cases ht : t₁ ∈ ((basis_190 prm).repr e).support
  · rw [Finset.sum_eq_single_of_mem t₁ ht ?_]
    · rw [Finsupp.smul_apply, Algebra.smul_def]
      rfl
    · intro b _ hne
      rw [Finsupp.smul_apply, h b hne, smul_zero]
  · have h0 : muS_190 t₁ e = 0 := by
      rw [muS_190_apply]
      simpa using ht
    rw [h0, map_zero, zero_mul]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbne : b ≠ t₁ := fun hh => ht (hh ▸ hb)
    rw [Finsupp.smul_apply, h b hbne, smul_zero]

theorem consW190_coeff_eq_190 (prm : R_190.Param) {N : ℕ} {m : GL190} {d : Bool} {t : SIdx190 prm}
    (hgN : (∀ j ∈ N :: m.val, 0 < j) ∧ ¬ BadL190 (N :: m.val)) :
    (consW190 N m d t) (some (false, (⟨N :: m.val, hgN⟩ : GL190), d, t)) = 1 := by
  rw [consW190_of_ok prm hgN, Finsupp.single_eq_same]

theorem consW190_coeff_ne_190 {N j : ℕ} {m m' : GL190} {d d' : Bool} {t t' : SIdx190 prm}
    (hgN : (∀ i ∈ N :: m.val, 0 < i) ∧ ¬ BadL190 (N :: m.val))
    (hne : ¬ (N :: m.val = j :: m'.val ∧ d = d' ∧ t = t')) :
    (consW190 j m' d' t') (some (false, (⟨N :: m.val, hgN⟩ : GL190), d, t)) = 0 := by
  classical
  by_cases hok : (∀ i ∈ j :: m'.val, 0 < i) ∧ ¬ BadL190 (j :: m'.val)
  · rw [consW190_of_ok prm hok]
    refine single_apply_ne_190 ?_ _
    intro hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    exact hne ⟨congrArg Subtype.val hc.2.1, hc.2.2.1, hc.2.2.2⟩
  · rw [consW190_of_bad prm hok]
    rfl

theorem betaOp_coeff_190 (prm : R_190.Param) {N : ℕ} (hN : 0 < N) {m m' : GL190} {d d' : Bool} {t t' : SIdx190 prm}
    (c : RatFunc ℚ) (hgN : (∀ i ∈ N :: m.val, 0 < i) ∧ ¬ BadL190 (N :: m.val)) :
    (betaOp190 prm (Finsupp.single (some (true, m', d', t')) c))
        (some (false, (⟨N :: m.val, hgN⟩ : GL190), d, t))
      = algebraMap ℚ (RatFunc ℚ) (muS_190 (xinv_S190 prm N) c) *
        ((consW190 N m' d' t') (some (false, (⟨N :: m.val, hgN⟩ : GL190), d, t))) := by
  classical
  rw [betaOp_true_190]
  rw [lsumOf190_coeff_190 (g := fun t'' => (blockIdx190 t'').elim 0 fun j => consW190 j m' d' t')
    c _ (xinv_S190 prm N) ?_]
  · congr 1
    rw [blockIdx190_xinv prm hN]
    rfl
  · intro t'' ht''
    cases hbi : blockIdx190 t'' with
    | none => rfl
    | some j =>
        have hjN : j ≠ N := fun hh => ht'' (by rw [← hh]; exact blockIdx190_eq_some_190 hbi)
        exact consW190_coeff_ne_190 hgN (fun hc => hjN (by
          have := hc.1
          simp only [List.cons.injEq] at this
          exact this.1.symm))


/-! ### The `xRy` criterion on the top layer -/

/-- The right `ℚ(X)`-basis coefficient of an index. -/
noncomputable def sIdxOf190 (prm : R_190.Param) : Idx190 prm → SIdx190 prm
  | none => one_S190 prm
  | some (_, _, _, s) => s

theorem prime_term_aa_190 (jw : Idx190 prm) (N : ℕ) (f : RatFunc ℚ)
    (m : GL190) (d : Bool) (t : SIdx190 prm) (c : RatFunc ℚ) :
    rhoR_190 prm (wordOf190 prm jw) (f • blockOp190 prm N (Finsupp.single (some (true, m, d, t)) c)) = 0 := by
  rw [blockOp_true_190, smul_zero, map_zero]

theorem prime_term_bb_190 (prm : R_190.Param) {N : ℕ} (hN : 0 < N) (f : RatFunc ℚ)
    {ε : Bool} {l : GL190} {s : SIdx190 prm} {m : GL190} {d : Bool} {t : SIdx190 prm} (c : RatFunc ℚ)
    (hgN : (∀ i ∈ N :: m.val, 0 < i) ∧ ¬ BadL190 (N :: m.val)) :
    rhoR_190 prm (wordOf190 prm (some (ε, l, true, s)))
        (f • blockOp190 prm N (Finsupp.single (some (false, m, d, t)) c)) = 0 := by
  rw [blockOp_false_ok_190 hN m d t c hgN, Finsupp.smul_single, smul_eq_mul, wordAct_bb_190]

/-- The one surviving shape: a monomial ending in `a`, the bridge block `β_N`, and a monomial
starting with `b`, concatenate into the single monomial with block list `l ++ N :: m`. -/
theorem prime_term_main_190 (prm : R_190.Param) {N : ℕ} (hN : 0 < N) (f : RatFunc ℚ)
    {ε : Bool} {l : GL190} {s : SIdx190 prm} (hne : ε = true ∨ l.val ≠ [])
    {m : GL190} {d : Bool} {t : SIdx190 prm} (c : RatFunc ℚ)
    (hgN : (∀ i ∈ N :: m.val, 0 < i) ∧ ¬ BadL190 (N :: m.val))
    (hg : (∀ i ∈ l.val ++ N :: m.val, 0 < i) ∧ ¬ BadL190 (l.val ++ N :: m.val)) :
    rhoR_190 prm (wordOf190 prm (some (ε, l, false, s)))
        (f • blockOp190 prm N (Finsupp.single (some (false, m, d, t)) c))
      = Finsupp.single (some (ε, (⟨l.val ++ N :: m.val, hg⟩ : GL190), d, t))
          (algebraMap ℚ (RatFunc ℚ)
            (mu1_190 prm ((s : RatFunc ℚ) * (f * algebraMap ℚ (RatFunc ℚ) (mu1_190 prm c))))) := by
  rw [blockOp_false_ok_190 hN m d t c hgN, Finsupp.smul_single, smul_eq_mul,
    wordAct_false_190 prm (m := ⟨N :: m.val, hgN⟩) hne _ hg]



@[simp] theorem sIdxOf190_some (ε : Bool) (l : GL190) (δ : Bool) (s : SIdx190 prm) :
    sIdxOf190 prm (some (ε, l, δ, s)) = s := rfl

/-- The bridged index determines both factors: the bridge block `N` occurs exactly once, so the
concatenated block list can be split back at it. -/
theorem bridge_index_inj_190 {N : ℕ} {ε ε' : Bool} {l l' m m' : GL190} {d d' : Bool}
    {t t' : SIdx190 prm}
    (hl : ∀ i ∈ l.val, i ≠ N) (hl' : ∀ i ∈ l'.val, i ≠ N)
    {h1 : (∀ i ∈ l.val ++ N :: m.val, 0 < i) ∧ ¬ BadL190 (l.val ++ N :: m.val)}
    {h2 : (∀ i ∈ l'.val ++ N :: m'.val, 0 < i) ∧ ¬ BadL190 (l'.val ++ N :: m'.val)}
    (heq : (some (ε, (⟨l.val ++ N :: m.val, h1⟩ : GL190), d, t) : Idx190 prm)
         = some (ε', (⟨l'.val ++ N :: m'.val, h2⟩ : GL190), d', t')) :
    ε = ε' ∧ l = l' ∧ m = m' ∧ d = d' ∧ t = t' := by
  simp only [Option.some.injEq, Prod.mk.injEq] at heq
  obtain ⟨hε, hgl, hd, ht⟩ := heq
  have hlist : l.val ++ N :: m.val = l'.val ++ N :: m'.val := congrArg Subtype.val hgl
  obtain ⟨ha, hb⟩ := split_first_190 l.val l'.val m.val m'.val hl hl' hlist
  exact ⟨hε, Subtype.ext ha, Subtype.ext hb, hd, ht⟩

/-- `prime_step_190` with the bridge `N > K₀` and the surviving coordinate made explicit. -/
theorem prime_step_coord_190 {x y : (R_190 prm)} (hx : augQ_190 prm x = 0) (hy : augQ_190 prm y = 0) (K₀ : ℕ)
    {ε₀ : Bool} {l₀ : GL190} {s₀ : SIdx190 prm}
    (hj₀ : evL_190 prm x (some (ε₀, l₀, false, s₀)) ≠ 0)
    {m₀ : GL190} {d₀ : Bool} {t₀ : SIdx190 prm}
    (hi₀ : evL_190 prm y (some (false, m₀, d₀, t₀)) ≠ 0) :
    ∃ (r : (R_190 prm)) (N : ℕ), K₀ < N ∧ ∃ hg : (∀ i ∈ l₀.val ++ N :: m₀.val, 0 < i) ∧
      ¬ BadL190 (l₀.val ++ N :: m₀.val),
      evL_190 prm (x * r * y) (some (ε₀, (⟨l₀.val ++ N :: m₀.val, hg⟩ : GL190), d₀, t₀)) ≠ 0 := by
  classical
  obtain ⟨K, hKu, hKv, hK₀⟩ : ∃ K, wBound190 (evL_190 prm x) ≤ K ∧ wBound190 (evL_190 prm y) ≤ K ∧
      K₀ ≤ K :=
    ⟨max (max _ _) K₀, le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
      le_max_right _ _⟩
  have hNpos : 0 < K + 1 := Nat.succ_pos K
  have hjmem : some (ε₀, l₀, false, s₀) ∈ (evL_190 prm x).support := Finsupp.mem_support_iff.mpr hj₀
  have himem : some (false, m₀, d₀, t₀) ∈ (evL_190 prm y).support := Finsupp.mem_support_iff.mpr hi₀
  have hlu : ∀ {ε : Bool} {l : GL190} {δ : Bool} {s : SIdx190 prm},
      some (ε, l, δ, s) ∈ (evL_190 prm x).support → l.val.length ≤ K :=
    fun h => le_trans (length_le_wBound190 h) hKu
  have hlv : ∀ {ε : Bool} {l : GL190} {δ : Bool} {s : SIdx190 prm},
      some (ε, l, δ, s) ∈ (evL_190 prm y).support → l.val.length ≤ K :=
    fun h => le_trans (length_le_wBound190 h) hKv
  have heu : ∀ {ε : Bool} {l : GL190} {δ : Bool} {s : SIdx190 prm},
      some (ε, l, δ, s) ∈ (evL_190 prm x).support → ∀ i ∈ l.val, i ≠ K + 1 := by
    intro ε l δ s h i hi
    have := le_trans (entry_le_wBound190 h hi) hKu
    omega
  have hev : ∀ {ε : Bool} {l : GL190} {δ : Bool} {s : SIdx190 prm},
      some (ε, l, δ, s) ∈ (evL_190 prm y).support → ∀ i ∈ l.val, i ≠ K + 1 := by
    intro ε l δ s h i hi
    have := le_trans (entry_le_wBound190 h hi) hKv
    omega
  have hgood₀ := bridge_good_190 (K := K) l₀ m₀ (hlu hjmem) (hlv himem)
  set ω₀ : Idx190 prm :=
    some (ε₀, (⟨l₀.val ++ (K + 1) :: m₀.val, hgood₀⟩ : GL190), d₀, t₀) with hω₀
  obtain ⟨eCoef, heCoef⟩ : ∃ e : Idx190 prm → RatFunc ℚ,
      ∀ j, e j = if j = some (ε₀, l₀, false, sIdxOf190 prm j) then evL_190 prm x j else 0 :=
    ⟨_, fun _ => rfl⟩
  have hE0 : eCoef (some (ε₀, l₀, false, s₀)) ≠ 0 := by
    rw [heCoef]
    simp only [sIdxOf190_some, ite_eq_left]
    exact hj₀
  have hEinj : ∀ j ∈ (evL_190 prm x).support, eCoef j ≠ 0 →
      sIdxOf190 prm j = sIdxOf190 prm (some (ε₀, l₀, false, s₀)) → j = some (ε₀, l₀, false, s₀) := by
    intro j _ hne hs
    rw [heCoef] at hne
    by_cases hc : j = some (ε₀, l₀, false, sIdxOf190 prm j)
    · rw [hc]
      rw [show sIdxOf190 prm j = s₀ from by simpa using hs]
    · rw [ite_eq_right hc] at hne; exact absurd rfl hne
  obtain ⟨f, hf⟩ := exists_sum_muS_ne_zero_190 (evL_190 prm x).support (sIdxOf190 prm) eCoef (one_S190 prm)
    hjmem hE0 hEinj
  set g : RatFunc ℚ := (evL_190 prm y (some (false, m₀, d₀, t₀)))⁻¹ with hgdef
  have hg1 : g * evL_190 prm y (some (false, m₀, d₀, t₀)) = 1 := inv_mul_cancel₀ hi₀
  refine ⟨ιR_190 prm f * beta_190 prm (K + 1) * ιR_190 prm g, K + 1, by omega, hgood₀, fun hzero => hf ?_⟩
  have hw : evL_190 prm ((ιR_190 prm f * beta_190 prm (K + 1) * ιR_190 prm g) * y)
      = ∑ i ∈ (evL_190 prm y).support,
          f • blockOp190 prm (K + 1) (Finsupp.single i (g * evL_190 prm y i)) := by
    rw [evL_mul_190, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      rhoR_190_ιR, rhoR_190_ιR, scalOp190_apply, scalOp190_apply, rhoR_beta_190]
    conv_lhs => rw [← Finsupp.sum_single (evL_190 prm y)]
    rw [Finsupp.sum, Finset.smul_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul]
  have hmain : evL_190 prm (x * (ιR_190 prm f * beta_190 prm (K + 1) * ιR_190 prm g) * y) ω₀
      = ∑ j ∈ (evL_190 prm x).support,
          algebraMap ℚ (RatFunc ℚ)
            (muS_190 (one_S190 prm) ((sIdxOf190 prm j : RatFunc ℚ) * f)) * eCoef j := by
    rw [mul_assoc, evL_mul_190, rhoR_coeff_190]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hw, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    match j, hj with
    | none, hj =>
        exact absurd (by rw [evL_190_none, hx]) (Finsupp.mem_support_iff.mp hj)
    | some (ε, l, true, s), hj =>
        have hzero' : ∀ i ∈ (evL_190 prm y).support,
            ((rhoR_190 prm (wordOf190 prm (some (ε, l, true, s))))
              (f • blockOp190 prm (K + 1) (Finsupp.single i (g * evL_190 prm y i)))) ω₀ = 0 := by
          intro i hi
          match i, hi with
          | none, hi => exact absurd (by rw [evL_190_none, hy]) (Finsupp.mem_support_iff.mp hi)
          | some (true, m, d, t), hi => rw [prime_term_aa_190]; rfl
          | some (false, m, d, t), hi =>
              rw [prime_term_bb_190 prm hNpos f _
                (bridge_good_190 (K := K) nilGL190 m (by simp [nilGL190]) (hlv hi))]
              rfl
        rw [Finset.sum_eq_zero hzero', mul_zero, heCoef, ite_eq_right (by simp), mul_zero]
    | some (ε, l, false, s), hj =>
        have hred : ε = true ∨ l.val ≠ [] := by
          by_cases hε : ε = true
          · exact Or.inl hε
          · refine Or.inr fun hl => ?_
            have hεf : ε = false := by simpa using hε
            subst hεf
            exact (Finsupp.mem_support_iff.mp hj) (evL_190_nil_false x hl s)
        rw [Finset.sum_eq_single_of_mem (some (false, m₀, d₀, t₀)) himem ?_]
        · rw [prime_term_main_190 prm hNpos f hred _
            (bridge_good_190 (K := K) nilGL190 m₀ (by simp [nilGL190]) (hlv himem))
            (bridge_good_190 (K := K) l m₀ (hlu hj) (hlv himem)), hg1, mu1_190_one, map_one,
            mul_one]
          by_cases hmatch : ε = ε₀ ∧ l = l₀
          · obtain ⟨rfl, rfl⟩ := hmatch
            rw [hω₀, Finsupp.single_eq_same, heCoef]
            simp only [sIdxOf190_some, ite_eq_left]
            rw [muS_190_one_eq, mul_comm]
          · rw [single_apply_ne_190 ?_ _, mul_zero, heCoef, ite_eq_right ?_, mul_zero]
            · simp only [sIdxOf190_some]
              intro hc
              simp only [Option.some.injEq, Prod.mk.injEq] at hc
              exact hmatch ⟨hc.1, hc.2.1⟩
            · intro hc
              rw [hω₀] at hc
              obtain ⟨hε, hll, -, -, -⟩ := bridge_index_inj_190 (heu hjmem) (heu hj) hc
              exact hmatch ⟨hε.symm, hll.symm⟩
        · intro i hi hine
          match i, hi with
          | none, hi => exact absurd (by rw [evL_190_none, hy]) (Finsupp.mem_support_iff.mp hi)
          | some (true, m, d, t), hi => rw [prime_term_aa_190]; rfl
          | some (false, m, d, t), hi =>
              rw [prime_term_main_190 prm hNpos f hred _
                (bridge_good_190 (K := K) nilGL190 m (by simp [nilGL190]) (hlv hi))
                (bridge_good_190 (K := K) l m (hlu hj) (hlv hi))]
              refine single_apply_ne_190 ?_ _
              intro hc
              apply hine
              rw [hω₀] at hc
              obtain ⟨-, -, hmm, hdd, htt⟩ := bridge_index_inj_190 (heu hjmem) (heu hj) hc
              rw [hmm, hdd, htt]
  rw [hzero] at hmain
  exact hmain.symm

/-- **The main step of the `xRy` criterion.**  If the normal form of `x` has a monomial whose
word ends in the letter `a` (`δ = false`), and the normal form of `y` has a monomial whose word
starts with the letter `b` (`ε = false`), then `x R y ≠ 0`: bridge the two by
`r = ι(f) · β_N · ι(g)` with `N` larger than every block exponent occurring in either factor.
The bridge makes the concatenated block list good and lets it be split back at its unique
occurrence of `N`, so no two pairs of monomials land on the same index, and the surviving
coefficient is the junction sum made nonzero by `exists_sum_muS_ne_zero_190`. -/
theorem prime_step_190 {x y : (R_190 prm)} (hx : augQ_190 prm x = 0) (hy : augQ_190 prm y = 0)
    {ε₀ : Bool} {l₀ : GL190} {s₀ : SIdx190 prm}
    (hj₀ : evL_190 prm x (some (ε₀, l₀, false, s₀)) ≠ 0)
    {m₀ : GL190} {d₀ : Bool} {t₀ : SIdx190 prm}
    (hi₀ : evL_190 prm y (some (false, m₀, d₀, t₀)) ≠ 0) :
    ∃ r : (R_190 prm), x * r * y ≠ 0 := by
  obtain ⟨r, _, _, _, hne⟩ := prime_step_coord_190 hx hy 0 hj₀ hi₀
  exact ⟨r, fun h0 => hne (by rw [h0, map_zero]; rfl)⟩



/-- **Normalising the right factor.**  Every nonzero `y ∈ ker aug` has a left multiple `z * y`
that is again in `ker aug` and whose normal form has a monomial whose word *starts* with the
letter `b`.  If `y` has no such monomial then every monomial of `y` starts with `a`, and left
multiplication by `b · ι(g)` turns each of them into a block `β_j`; choosing `g` to make the
`X⁻ᴺ`-coordinate of the junction equal to `1` keeps one of them alive. -/
theorem prime_reduce_left_190 {y : (R_190 prm)} (hy : augQ_190 prm y = 0) (hy0 : y ≠ 0) :
    ∃ z : (R_190 prm), augQ_190 prm (z * y) = 0 ∧ ∃ (m : GL190) (d : Bool) (t : SIdx190 prm),
      evL_190 prm (z * y) (some (false, m, d, t)) ≠ 0 := by
  classical
  have hv : evL_190 prm y ≠ 0 := fun h => hy0 (evL_190_injective prm (by rw [h, map_zero]))
  obtain ⟨i₀, hi₀mem⟩ := Finsupp.support_nonempty_iff.mpr hv
  have hi₀ : evL_190 prm y i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀mem
  match i₀, hi₀, hi₀mem with
  | none, hi₀, _ => exact absurd (by rw [evL_190_none, hy]) hi₀
  | some (false, m, d, t), hi₀, _ =>
      exact ⟨1, by rw [one_mul]; exact hy, m, d, t, by rwa [one_mul]⟩
  | some (true, m, d, t), hi₀, hi₀mem =>
      obtain ⟨K, hKv⟩ : ∃ K, wBound190 (evL_190 prm y) ≤ K := ⟨_, le_refl _⟩
      have hNpos : 0 < K + 1 := Nat.succ_pos K
      have hlv : ∀ {ε : Bool} {l : GL190} {δ : Bool} {s : SIdx190 prm},
          some (ε, l, δ, s) ∈ (evL_190 prm y).support → l.val.length ≤ K :=
        fun h => le_trans (length_le_wBound190 h) hKv
      have hgN : (∀ i ∈ (K + 1) :: m.val, 0 < i) ∧ ¬ BadL190 ((K + 1) :: m.val) :=
        bridge_good_190 (K := K) nilGL190 m (by simp [nilGL190]) (hlv hi₀mem)
      set g : RatFunc ℚ :=
        (evL_190 prm y (some (true, m, d, t)))⁻¹ * ((xinv_S190 prm (K + 1) : SIdx190 prm) : RatFunc ℚ)
        with hgdef
      have hgv : g * evL_190 prm y (some (true, m, d, t))
          = ((xinv_S190 prm (K + 1) : SIdx190 prm) : RatFunc ℚ) := by
        rw [hgdef, mul_comm _ ((xinv_S190 prm (K + 1) : SIdx190 prm) : RatFunc ℚ), mul_assoc,
          inv_mul_cancel₀ hi₀, mul_one]
      have hw : evL_190 prm ((b_R190 prm * ιR_190 prm g) * y)
          = ∑ i ∈ (evL_190 prm y).support, betaOp190 prm (Finsupp.single i (g * evL_190 prm y i)) := by
        rw [evL_mul_190, map_mul, mul_apply_eq_comp, rhoR_190_b, rhoR_190_ιR, scalOp190_apply]
        conv_lhs => rw [← Finsupp.sum_single (evL_190 prm y)]
        rw [Finsupp.sum, Finset.smul_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finsupp.smul_single, smul_eq_mul]
      have hother : ∀ i ∈ (evL_190 prm y).support, i ≠ some (true, m, d, t) →
          (betaOp190 prm (Finsupp.single i (g * evL_190 prm y i)))
            (some (false, (⟨(K + 1) :: m.val, hgN⟩ : GL190), d, t)) = 0 := by
        intro i hi hine
        match i, hi, hine with
        | none, hi, _ => exact absurd (by rw [evL_190_none, hy]) (Finsupp.mem_support_iff.mp hi)
        | some (false, m', d', t'), _, _ => rw [betaOp_false_190]; rfl
        | some (true, m', d', t'), _, hine =>
            rw [betaOp_coeff_190 prm hNpos _ hgN, consW190_coeff_ne_190 hgN ?_, mul_zero]
            rintro ⟨hl, rfl, rfl⟩
            apply hine
            simp only [List.cons.injEq] at hl
            rw [show m' = m from (Subtype.ext hl.2).symm]
      refine ⟨b_R190 prm * ιR_190 prm g, by rw [map_mul, map_mul, augQ_190_b, zero_mul, zero_mul],
        ⟨(K + 1) :: m.val, hgN⟩, d, t, ?_⟩
      rw [hw, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finset.sum_eq_single_of_mem (some (true, m, d, t)) hi₀mem hother,
        betaOp_coeff_190 prm hNpos _ hgN, hgv, muS_190_basis_self, map_one, one_mul,
        consW190_coeff_eq_190]
      exact one_ne_zero



/-! ### Normalising the left factor -/

theorem evL_190_a (prm : R_190.Param) : evL_190 prm (a_R190 prm) = Finsupp.single (some (true, nilGL190, false, one_S190 prm)) 1 := by
  have ha : a_R190 prm
      = core_190 prm 1 nilGL190.val (cond false 1 0) * ιR_190 prm ((one_S190 prm : SIdx190 prm) : RatFunc ℚ) := by
    rw [show ((one_S190 prm : SIdx190 prm) : RatFunc ℚ) = 1 from rfl, map_one, mul_one, a_eq_core_190,
      map_one, one_mul, mul_one]
    rfl
  rw [ha, evL_word_true_190]

theorem singleton_good_190 {j : ℕ} (hj : 0 < j) :
    (∀ i ∈ j :: nilGL190.val, 0 < i) ∧ ¬ BadL190 (j :: nilGL190.val) := by
  constructor
  · intro i hi
    simp only [nilGL190, List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  · simpa [nilGL190] using not_badL190_singleton j

theorem wordPsi_190 (prm : R_190.Param) (ε : Bool) (l : GL190) {j : ℕ} (hj : 0 < j)
    (hg : (∀ i ∈ l.val ++ [j], 0 < i) ∧ ¬ BadL190 (l.val ++ [j])) :
    rhoR_190 prm (a_R190 prm ^ (cond ε 1 0 : ℕ))
        (rhoR_190 prm (coreProd_190 prm l.val) (consW190 j nilGL190 false (one_S190 prm)))
      = Finsupp.single (some (ε, (⟨l.val ++ [j], hg⟩ : GL190), false, one_S190 prm)) 1 := by
  have hsing := singleton_good_190 hj
  have hbase : rhoR_190 prm (coreProd_190 prm l.val)
      (Finsupp.single (some (false, (⟨j :: nilGL190.val, hsing⟩ : GL190), false, one_S190 prm)) 1)
      = Finsupp.single (some (false, (⟨l.val ++ [j], hg⟩ : GL190), false, one_S190 prm)) 1 := by
    by_cases hl : l.val = []
    · have hc1 : coreProd_190 prm l.val = 1 := by rw [hl]; rfl
      rw [hc1, map_one, one_apply_eq_self]
      exact congrArg
        (fun z : GL190 => (Finsupp.single (some (false, z, false, one_S190 prm)) (1 : RatFunc ℚ) : W190 prm))
        (Subtype.ext (show j :: nilGL190.val = l.val ++ [j] by rw [hl]; rfl))
    · rw [coreProdAct_c_190 l.property.1 hl ⟨j :: nilGL190.val, hsing⟩ false (one_S190 prm) 1 hg,
        mu1_190_one, map_one]
      rfl
  rw [consW190_of_ok prm hsing, hbase]
  cases ε
  · simp only [Bool.cond_false, pow_zero, map_one, one_apply_eq_self]
  · simp only [Bool.cond_true, pow_one, rhoR_190_a]
    rw [alphaOp_false_190, mu1_190_one, map_one]

theorem wordPsi_bad_190 (prm : R_190.Param) (ε : Bool) (l : GL190) {j : ℕ} (hj : 0 < j)
    (hb : BadL190 (l.val ++ [j])) :
    rhoR_190 prm (a_R190 prm ^ (cond ε 1 0 : ℕ))
        (rhoR_190 prm (coreProd_190 prm l.val) (consW190 j nilGL190 false (one_S190 prm))) = 0 := by
  have hsing := singleton_good_190 hj
  rw [consW190_of_ok prm hsing,
    coreProdAct_bad_190 prm l.property.1 (m := ⟨j :: nilGL190.val, hsing⟩) (d := false) (t := one_S190 prm) 1 hb,
    map_zero]

theorem append_index_inj_190 {j j' : ℕ} {ε ε' : Bool} {l l' : GL190} {s s' : SIdx190 prm}
    {h1 : (∀ i ∈ l.val ++ [j], 0 < i) ∧ ¬ BadL190 (l.val ++ [j])}
    {h2 : (∀ i ∈ l'.val ++ [j'], 0 < i) ∧ ¬ BadL190 (l'.val ++ [j'])}
    (heq : (some (ε, (⟨l.val ++ [j], h1⟩ : GL190), false, s) : Idx190 prm)
         = some (ε', (⟨l'.val ++ [j'], h2⟩ : GL190), false, s')) :
    ε = ε' ∧ l = l' ∧ j = j' ∧ s = s' := by
  simp only [Option.some.injEq, Prod.mk.injEq] at heq
  obtain ⟨hε, hgl, -, hs⟩ := heq
  have hlist : l.val ++ [j] = l'.val ++ [j'] := congrArg Subtype.val hgl
  obtain ⟨ha, hb⟩ := List.append_inj' hlist rfl
  exact ⟨hε, Subtype.ext ha, by simpa using hb, hs⟩

/-- The `b`/`a` junction of a word ending in `a` against the block `X⁻⁽ᴷ⁺¹⁾`: every coefficient
except the one at `X⁻⁽ᴷ⁺¹⁾` itself vanishes at `ω₀`. -/
theorem wordAct_true_zero_190 {K : ℕ} {l : GL190} {ε : Bool} {ω₀ : Idx190 prm}
    {ε₀ : Bool} {l₀ : GL190}
    {hg₀ : (∀ i ∈ l₀.val ++ [K + 1], 0 < i) ∧ ¬ BadL190 (l₀.val ++ [K + 1])}
    (hω₀ : ω₀ = some (ε₀, (⟨l₀.val ++ [K + 1], hg₀⟩ : GL190), false, one_S190 prm)) :
    ∀ t' : SIdx190 prm, t' ≠ xinv_S190 prm (K + 1) →
      (rhoR_190 prm (a_R190 prm ^ (cond ε 1 0 : ℕ))
        (rhoR_190 prm (coreProd_190 prm l.val)
          ((blockIdx190 t').elim 0 fun j' =>
            consW190 j' nilGL190 false (one_S190 prm)))) ω₀ = 0 := by
  intro t' ht'
  cases hbi : blockIdx190 t' with
  | none => simp
  | some j' =>
      have hj'pos : 0 < j' := blockIdx190_pos hbi
      have hj'ne : j' ≠ K + 1 :=
        fun hh => ht' (by rw [← hh]; exact blockIdx190_eq_some_190 hbi)
      simp only [Option.elim]
      by_cases hgj : (∀ i ∈ l.val ++ [j'], 0 < i) ∧ ¬ BadL190 (l.val ++ [j'])
      · rw [wordPsi_190 prm ε l hj'pos hgj]
        refine single_apply_ne_190 ?_ _
        intro hc
        rw [hω₀] at hc
        obtain ⟨-, -, hjj, -⟩ := append_index_inj_190 hc
        exact hj'ne hjj.symm
      · rw [wordPsi_bad_190 prm ε l hj'pos (by
          by_contra hbb
          exact hgj ⟨fun i hi => by
            rcases List.mem_append.mp hi with h | h
            · exact l.property.1 i h
            · simp only [List.mem_singleton] at h
              omega, hbb⟩)]
        rfl

/-- **Normalising the left factor.**  Every nonzero `x ∈ ker aug` has a right multiple `x * z`
that is again in `ker aug` and whose normal form has a monomial whose word *ends* in the letter
`a`.  If `x` has no such monomial then every monomial of `x` ends in `b`, and right
multiplication by `ι(f) · a` turns each of them into a block `β_j`; `f` is chosen by
`exists_sum_muS_ne_zero_190` so that the `X⁻ᴺ`-part of the junction does not cancel. -/
theorem prime_reduce_right_190 {x : (R_190 prm)} (hx : augQ_190 prm x = 0) (hx0 : x ≠ 0) :
    ∃ z : (R_190 prm), augQ_190 prm (x * z) = 0 ∧ ∃ (ε : Bool) (l : GL190) (s : SIdx190 prm),
      evL_190 prm (x * z) (some (ε, l, false, s)) ≠ 0 := by
  classical
  have hu : evL_190 prm x ≠ 0 := fun h => hx0 (evL_190_injective prm (by rw [h, map_zero]))
  by_cases hcase : ∃ (ε : Bool) (l : GL190) (s : SIdx190 prm), evL_190 prm x (some (ε, l, false, s)) ≠ 0
  · obtain ⟨ε, l, s, hs⟩ := hcase
    exact ⟨1, by rw [mul_one]; exact hx, ε, l, s, by rwa [mul_one]⟩
  · push Not at hcase
    obtain ⟨i₀, hi₀mem⟩ := Finsupp.support_nonempty_iff.mpr hu
    have hi₀ : evL_190 prm x i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀mem
    match i₀, hi₀, hi₀mem with
    | none, hi₀, _ => exact absurd (by rw [evL_190_none, hx]) hi₀
    | some (ε₀, l₀, false, s₀), hi₀, _ => exact absurd (hcase ε₀ l₀ s₀) hi₀
    | some (ε₀, l₀, true, s₀), hi₀, hi₀mem =>
        obtain ⟨K, hKu⟩ : ∃ K, wBound190 (evL_190 prm x) ≤ K := ⟨_, le_refl _⟩
        have hNpos : 0 < K + 1 := Nat.succ_pos K
        have hlu : ∀ {ε : Bool} {l : GL190} {δ : Bool} {s : SIdx190 prm},
            some (ε, l, δ, s) ∈ (evL_190 prm x).support → l.val.length ≤ K :=
          fun h => le_trans (length_le_wBound190 h) hKu
        have hgood₀ : (∀ i ∈ l₀.val ++ [K + 1], 0 < i) ∧ ¬ BadL190 (l₀.val ++ [K + 1]) :=
          bridge_good_190 (K := K) l₀ nilGL190 (hlu hi₀mem) (by simp [nilGL190])
        set ω₀ : Idx190 prm :=
          some (ε₀, (⟨l₀.val ++ [K + 1], hgood₀⟩ : GL190), false, one_S190 prm) with hω₀
        obtain ⟨eCoef, heCoef⟩ : ∃ e : Idx190 prm → RatFunc ℚ,
            ∀ j, e j = if j = some (ε₀, l₀, true, sIdxOf190 prm j) then evL_190 prm x j else 0 :=
          ⟨_, fun _ => rfl⟩
        have hE0 : eCoef (some (ε₀, l₀, true, s₀)) ≠ 0 := by
          rw [heCoef]
          simp only [sIdxOf190_some, ite_eq_left]
          exact hi₀
        have hEinj : ∀ j ∈ (evL_190 prm x).support, eCoef j ≠ 0 →
            sIdxOf190 prm j = sIdxOf190 prm (some (ε₀, l₀, true, s₀)) → j = some (ε₀, l₀, true, s₀) := by
          intro j _ hne hs
          rw [heCoef] at hne
          by_cases hc : j = some (ε₀, l₀, true, sIdxOf190 prm j)
          · rw [hc]
            rw [show sIdxOf190 prm j = s₀ from by simpa using hs]
          · rw [ite_eq_right hc] at hne; exact absurd rfl hne
        obtain ⟨f, hf⟩ := exists_sum_muS_ne_zero_190 (evL_190 prm x).support (sIdxOf190 prm) eCoef
          (xinv_S190 prm (K + 1)) hi₀mem hE0 hEinj
        refine ⟨ιR_190 prm f * a_R190 prm, by rw [map_mul, map_mul, augQ_190_a, mul_zero, mul_zero],
          ε₀, ⟨l₀.val ++ [K + 1], hgood₀⟩, one_S190 prm, fun hzero => hf ?_⟩
        have hz : evL_190 prm (ιR_190 prm f * a_R190 prm)
            = Finsupp.single (some (true, nilGL190, false, one_S190 prm)) f := by
          rw [evL_mul_ιR_190, evL_190_a, Finsupp.smul_single, smul_eq_mul, mul_one]
        have hmain : evL_190 prm (x * (ιR_190 prm f * a_R190 prm)) ω₀
            = ∑ j ∈ (evL_190 prm x).support,
                algebraMap ℚ (RatFunc ℚ)
                  (muS_190 (xinv_S190 prm (K + 1)) ((sIdxOf190 prm j : RatFunc ℚ) * f)) * eCoef j := by
          rw [evL_mul_190, hz, rhoR_coeff_190]
          refine Finset.sum_congr rfl fun j hj => ?_
          match j, hj with
          | none, hj =>
              exact absurd (by rw [evL_190_none, hx]) (Finsupp.mem_support_iff.mp hj)
          | some (ε, l, false, s), hj =>
              exact absurd (hcase ε l s) (Finsupp.mem_support_iff.mp hj)
          | some (ε, l, true, s), hj =>
              have hgl : (∀ i ∈ l.val ++ [K + 1], 0 < i) ∧ ¬ BadL190 (l.val ++ [K + 1]) :=
                bridge_good_190 (K := K) l nilGL190 (hlu hj) (by simp [nilGL190])
              have hzero' := wordAct_true_zero_190 (prm := prm) (K := K) (l := l) (ε := ε)
                (ω₀ := ω₀) (hω₀ := hω₀)
              rw [wordAct_ba_190, lsumOf190_coeff_190 _ ω₀ (xinv_S190 prm (K + 1)) hzero',
                blockIdx190_xinv prm hNpos]
              simp only [Option.elim]
              rw [wordPsi_190 prm ε l hNpos hgl]
              by_cases hmatch : ε = ε₀ ∧ l = l₀
              · obtain ⟨rfl, rfl⟩ := hmatch
                rw [hω₀, Finsupp.single_eq_same, heCoef]
                simp only [sIdxOf190_some, ite_eq_left]
                rw [mul_one, mul_comm]
              · have hne1 : ω₀ ≠ some (ε, (⟨l.val ++ [K + 1], hgl⟩ : GL190), false, one_S190 prm) := by
                  intro hc
                  rw [hω₀] at hc
                  obtain ⟨hε, hll, -, -⟩ := append_index_inj_190 hc
                  exact hmatch ⟨hε.symm, hll.symm⟩
                have hne2 : ¬ (some (ε, l, true, s)
                    = some (ε₀, l₀, true, sIdxOf190 prm (some (ε, l, true, s)))) := by
                  simp only [sIdxOf190_some]
                  intro hc
                  simp only [Option.some.injEq, Prod.mk.injEq] at hc
                  exact hmatch ⟨hc.1, hc.2.1⟩
                rw [single_apply_ne_190 hne1 _, heCoef, ite_eq_right hne2]
                simp
        rw [hzero] at hmain
        exact hmain.symm


/-- **`PROP_000009` (prime) holds for `RING_000190`** (DART `has_on_left = true`, symmetric).

DART's reason is *"Using the `xRy` criterion, and the grading mentioned in the article"*.  That is
exactly the proof given here.  An element outside `ker aug` is a unit (`Nil.lean`), so we may
assume `a, b ∈ ker aug`; their normal forms are then supported on genuine words.  Normalising on
the right (`prime_reduce_right_190`) and on the left (`prime_reduce_left_190`) produces multiples
`a' = a z₁` and `b' = z₂ b`, still nonzero, such that `a'` has a monomial whose word ends in `a`
and `b'` one whose word starts with `b`.  Bridging them by `β_N` for a block exponent `N` larger
than everything occurring in either factor (`prime_step_190`) gives a product whose normal form
has a nonzero coefficient: the letter-length grading makes the bridged monomial reconstructible
(the concatenated block list has a *unique* occurrence of `N`, so the two factors can be read back
off it), so distinct pairs of monomials land on distinct basis vectors and cannot cancel. -/
@[dart_ring_property]
theorem P_9_R_190 (prm : R_190.Param) : P_9 (R_190 prm) := by
  intro a b hab
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  have haug : augQ_190 prm a = 0 := by
    by_contra h
    obtain ⟨u, rfl⟩ := isUnit_of_augQ_ne_zero_190 h
    have h1 := hab ((u⁻¹ : (R_190 prm)ˣ) : (R_190 prm))
    rw [Units.mul_inv, one_mul] at h1
    exact hb h1
  have hbaug : augQ_190 prm b = 0 := by
    by_contra h
    obtain ⟨u, rfl⟩ := isUnit_of_augQ_ne_zero_190 h
    have h1 := hab ((u⁻¹ : (R_190 prm)ˣ) : (R_190 prm))
    rw [mul_assoc, Units.inv_mul, mul_one] at h1
    exact ha h1
  obtain ⟨z₁, hz₁aug, ε, l, s, hz₁⟩ := prime_reduce_right_190 haug ha
  obtain ⟨z₂, hz₂aug, m, d, t, hz₂⟩ := prime_reduce_left_190 hbaug hb
  obtain ⟨r, hr⟩ := prime_step_190 hz₁aug hz₂aug hz₁ hz₂
  refine hr ?_
  have h1 := hab (z₁ * r * z₂)
  calc a * z₁ * r * (z₂ * b) = a * (z₁ * r * z₂) * b := by simp only [mul_assoc]
    _ = 0 := h1

end DartLean
