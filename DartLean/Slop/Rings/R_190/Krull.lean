module

public import DartLean.Slop.Rings.R_190.P_9
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.Rings.R_190.P_85

@[expose] public section

namespace DartLean

variable {prm : R_190.Param}

/-! # Classical Krull dimension of `RING_000190`: `∞`

For `K : ℕ` let `I_K ⊆ R_190` be the `ℚ(X)`-span of the normal-form monomials
`e · aᵋ β_{i₁} ⋯ β_{i_m} b^δ · s` whose block list `i₁, …, i_m` contains an entry `≤ K`
(`R_190.I`).  Then:

* `I_K` is a two-sided ideal: left multiplication by `a`, `b`, `ℚ(X)` only *prepends* to block
  lists, and a word whose block list already contains a small entry maps everything into
  monomials whose block list *starts* with that list (`blockProd190_pfx`);
* `I_K` is prime: the `xRy` argument of `P_9.lean` (`P_9_R_190`) runs verbatim on the monomials of
  `x, y` with only large entries, bridging with a block `β_N`, `N > K`, so the surviving monomial
  of `x r y` again has only large entries (`R_190.reduce_right`, `reduce_left`, `prime_step_coord_190`);
* `β_{K+1} ∈ I_{K+1} \ I_K`.

So `0 = I_0 ⊊ I_1 ⊊ I_2 ⊊ ⋯` is an infinite chain of primes and
`ringClassicalKrullDim R_190 = ⊤` (`R_190_krullDim_eq`). -/

namespace R_190

/-- Indices whose block list has an entry `≤ K`. -/
def Small (prm : R_190.Param) (K : ℕ) : Set (Idx190 prm) :=
  {i | ∃ ε l δ s, i = some (ε, l, δ, s) ∧ ∃ j ∈ l.val, j ≤ K}

/-- Normal forms supported on `Small K`. -/
noncomputable def VS (prm : R_190.Param) (K : ℕ) : Submodule ℚ (W190 prm) := Finsupp.supported (RatFunc ℚ) ℚ (Small prm K)

theorem mem_VS (prm : R_190.Param) {K : ℕ} {w : W190 prm} : w ∈ VS prm K ↔ ∀ i, i ∉ Small prm K → w i = 0 :=
  Finsupp.mem_supported' _ _

theorem smul_mem_VS {K : ℕ} (e : RatFunc ℚ) {w : W190 prm} (hw : w ∈ VS prm K) : e • w ∈ VS prm K :=
  (mem_VS prm).mpr fun i hi => by rw [Finsupp.smul_apply, (mem_VS prm).mp hw i hi, smul_zero]

theorem single_mem_VS {K : ℕ} {i : Idx190 prm} (hi : i ∈ Small prm K) (c : RatFunc ℚ) :
    Finsupp.single i c ∈ VS prm K :=
  Finsupp.single_mem_supported ℚ c hi

theorem map_mem_VS {K : ℕ} (φ : W190 prm →ₗ[ℚ] (W190 prm))
    (h : ∀ i ∈ Small prm K, ∀ c, φ (Finsupp.single i c) ∈ VS prm K) {w : W190 prm} (hw : w ∈ VS prm K) :
    φ w ∈ VS prm K := by
  rw [← Finsupp.sum_single w, Finsupp.sum, map_sum]
  exact Submodule.sum_mem _ fun i hi => h i ((Finsupp.mem_supported _ _).mp hw hi) _

theorem RS190_le_VS {K : ℕ} {T : Set (Idx190 prm)} (hT : T ⊆ Small prm K) : RS190 T ≤ VS prm K :=
  RS190_le fun _ hi => single_mem_VS (hT hi) 1

theorem pfx_subset_small (prm : R_190.Param) {K : ℕ} {js : List ℕ} (h : ∃ j ∈ js, j ≤ K) :
    PfxSet190 prm js ⊆ Small prm K := by
  rintro i ⟨l, d, s, rfl, hpre⟩
  obtain ⟨j, hj, hjK⟩ := h
  exact ⟨false, l, d, s, rfl, j, hpre.subset hj, hjK⟩

theorem alphaOp190_VS {K : ℕ} {w : W190 prm} (hw : w ∈ VS prm K) : alphaOp190 prm w ∈ VS prm K := by
  refine map_mem_VS _ (fun i hi c => ?_) hw
  obtain ⟨ε, l, δ, s, rfl, hsm⟩ := hi
  rw [alphaOp190_single]
  cases ε
  · exact smul_mem_VS _ (single_mem_VS ⟨true, l, δ, s, rfl, hsm⟩ 1)
  · simp [alphaTgt190]

theorem betaOp190_VS {K : ℕ} {w : W190 prm} (hw : w ∈ VS prm K) : betaOp190 prm w ∈ VS prm K := by
  refine map_mem_VS _ (fun i hi c => ?_) hw
  obtain ⟨ε, l, δ, s, rfl, j₀, hj₀, hj₀K⟩ := hi
  rw [betaOp190_single]
  cases ε
  · simp [betaTgt190]
  · refine RS190_le_VS (T := Small prm K) subset_rfl (lsumOf190_mem_RS190 (fun t => ?_) c)
    cases hbi : blockIdx190 t with
    | none => exact Submodule.zero_mem _
    | some j =>
        exact consW190_mem_RS190 fun hb =>
          ⟨false, _, δ, s, rfl, j₀, List.mem_cons_of_mem _ hj₀, hj₀K⟩

/-- Left multiplication preserves `VS K`. -/
theorem rhoR_VS {K : ℕ} (r : (R_190 prm)) : ∀ w ∈ VS prm K, rhoR_190 prm r w ∈ VS prm K := by
  have hr : r ∈ Subring.closure (Set.range (ιR_190 prm) ∪ {a_R190 prm, b_R190 prm}) := by
    rw [R_190_gen]; trivial
  induction hr using Subring.closure_induction with
  | mem x hx =>
      intro w hw
      rcases hx with ⟨e, rfl⟩ | hx
      · rw [rhoR_190_ιR, scalOp190_apply]; exact smul_mem_VS e hw
      · rcases hx with rfl | rfl
        · rw [rhoR_190_a]; exact alphaOp190_VS hw
        · rw [rhoR_190_b]; exact betaOp190_VS hw
  | zero => intro w _; simp
  | one => intro w hw; simpa using hw
  | add x y _ _ hx hy =>
      intro w hw; rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ (hx w hw) (hy w hw)
  | neg x _ hx => intro w hw; rw [map_neg, LinearMap.neg_apply]; exact Submodule.neg_mem _ (hx w hw)
  | mul x y _ _ hx hy => intro w hw; rw [map_mul, mul_apply_eq_comp]; exact hx _ (hy w hw)

/-- The block product `β_l` maps everything into monomials whose block list starts with `l`. -/
theorem coreProd_pfx {l : List ℕ} (hpos : ∀ j ∈ l, 0 < j) (hne : l ≠ []) (v : W190 prm) :
    rhoR_190 prm (coreProd_190 prm l) v ∈ RS190 (PfxSet190 prm l) := by
  obtain ⟨l', k, rfl⟩ : ∃ (l' : List ℕ) (k : ℕ), l = l' ++ [k] := by
    rcases List.eq_nil_or_concat l with rfl | ⟨l', k, rfl⟩
    · exact absurd rfl hne
    · exact ⟨l', k, by rw [List.concat_eq_append]⟩
  have hk : 0 < k := hpos k (by simp)
  rw [coreProd_190_append, map_mul, mul_apply_eq_comp,
    show rhoR_190 prm (coreProd_190 prm [k]) = blockOp190 prm k from by
      rw [show coreProd_190 prm [k] = beta_190 prm k from by simp [coreProd_190_cons], rhoR_beta_190]]
  have hrho : rhoR_190 prm (coreProd_190 prm l') = (l'.map (blockOp190 prm)).prod := by
    rw [coreProd_190, map_list_prod, List.map_map]
    rfl
  rw [hrho]
  exact blockProd190_pfx prm l' (fun j hj => hpos j (by simp [hj])) [k] _
    (blockOp190_pfx_base hk v)

/-- A word whose block list has a small entry maps everything into `VS K`. -/
theorem rhoR_word_VS {K : ℕ} {i : Idx190 prm} (hi : i ∈ Small prm K) (v : W190 prm) :
    rhoR_190 prm (wordOf190 prm i) v ∈ VS prm K := by
  obtain ⟨ε, l, δ, s, rfl, j₀, hj₀, hj₀K⟩ := hi
  have hne : l.val ≠ [] := List.ne_nil_of_mem hj₀
  rw [rhoR_word_apply_190 ε l δ s v (Or.inr (Or.inr hne))]
  exact rhoR_VS _ _ (RS190_le_VS (pfx_subset_small prm ⟨j₀, hj₀, hj₀K⟩)
    (coreProd_pfx l.property.1 hne _))

/-- The ideal `I_K`. -/
noncomputable def I (prm : R_190.Param) (K : ℕ) : TwoSidedIdeal (R_190 prm) :=
  TwoSidedIdeal.mk' {x | evL_190 prm x ∈ VS prm K}
    (by simp)
    (fun hx hy => by simp only [Set.mem_ofPred_eq, map_add] at *; exact Submodule.add_mem _ hx hy)
    (fun hx => by simp only [Set.mem_ofPred_eq, map_neg] at *; exact Submodule.neg_mem _ hx)
    (fun {x y} hy => by
      simp only [Set.mem_ofPred_eq] at *
      rw [evL_mul_190]; exact rhoR_VS x _ hy)
    (fun {x y} hx => by
      simp only [Set.mem_ofPred_eq] at *
      rw [evL_mul_190, rhoR_apply_eq_sum_190]
      exact Submodule.sum_mem _ fun j hj =>
        smul_mem_VS _ (rhoR_word_VS ((Finsupp.mem_supported _ _).mp hx hj) _))

theorem mem_I (prm : R_190.Param) {K : ℕ} {x : (R_190 prm)} : x ∈ I prm K ↔ ∀ i, i ∉ Small prm K → evL_190 prm x i = 0 := by
  rw [I, TwoSidedIdeal.mem_mk']
  exact mem_VS prm

theorem I_mono (prm : R_190.Param) {K L : ℕ} (h : K ≤ L) : I prm K ≤ I prm L := fun _ hx =>
  (mem_I prm).mpr fun i hi => (mem_I prm).mp hx i fun ⟨ε, l, δ, s, he, j, hj, hjK⟩ =>
    hi ⟨ε, l, δ, s, he, j, hj, hjK.trans h⟩

theorem I_lt_succ (prm : R_190.Param) (K : ℕ) : I prm K < I prm (K + 1) := by
  refine lt_of_le_of_ne (I_mono prm (Nat.le_succ K)) fun h => ?_
  have hmem : beta_190 prm (K + 1) ∈ I prm (K + 1) := by
    rw [mem_I, DartLean.evL_beta_190 prm (j := K + 1) (Nat.succ_pos K)]
    intro i hi
    refine single_apply_ne_190 (fun hh => hi ?_) _
    exact ⟨false, singGL190 (Nat.succ_pos K), false, one_S190 prm, hh, K + 1, by simp [singGL190],
      le_rfl⟩
  rw [← h, mem_I, DartLean.evL_beta_190 prm (j := K + 1) (Nat.succ_pos K)] at hmem
  have := hmem (some (false, singGL190 (Nat.succ_pos K), false, one_S190 prm)) ?_
  · simp at this
  · rintro ⟨ε, l, δ, s, he, j, hj, hjK⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨-, rfl, -, -⟩ := he
    simp [singGL190] at hj
    omega


/-! ### The `xRy` argument of `P_9.lean`, keeping track of large block entries -/

/-- `prime_reduce_right_190`, with the produced monomial's block entries all `> K₀`. -/
theorem reduce_right {x : (R_190 prm)} (hx : augQ_190 prm x = 0) (K₀ : ℕ) {ε₀ : Bool} {l₀ : GL190}
    {δ₀ : Bool} {s₀ : SIdx190 prm} (hl₀ : ∀ j ∈ l₀.val, K₀ < j)
    (hi₀ : evL_190 prm x (some (ε₀, l₀, δ₀, s₀)) ≠ 0) :
    ∃ z : (R_190 prm), augQ_190 prm (x * z) = 0 ∧ ∃ (ε : Bool) (l : GL190) (s : SIdx190 prm),
      (∀ j ∈ l.val, K₀ < j) ∧ evL_190 prm (x * z) (some (ε, l, false, s)) ≠ 0 := by
  classical
  have hi₀mem : some (ε₀, l₀, δ₀, s₀) ∈ (evL_190 prm x).support := Finsupp.mem_support_iff.mpr hi₀
  cases δ₀ with
  | false => exact ⟨1, by rw [mul_one]; exact hx, ε₀, l₀, s₀, hl₀, by rwa [mul_one]⟩
  | true =>
        obtain ⟨K, hKu, hK₀⟩ : ∃ K, wBound190 (evL_190 prm x) ≤ K ∧ K₀ ≤ K :=
          ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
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
          ε₀, ⟨l₀.val ++ [K + 1], hgood₀⟩, one_S190 prm, fun j hj => ?_, fun hzero => hf ?_⟩
        · rcases List.mem_append.mp hj with hj | hj
          · exact hl₀ j hj
          · simp only [List.mem_singleton] at hj
            omega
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
              rw [heCoef, ite_eq_right (by simp), mul_zero]
              by_cases hne : ε = true ∨ l.val ≠ []
              · rw [wordAct_aa_190 prm hne]
                simp
              · have hεf : ε = false := by
                  cases ε
                  · rfl
                  · exact absurd (Or.inl rfl) hne
                have hl : l.val = [] := by
                  by_contra h
                  exact hne (Or.inr h)
                subst hεf
                rw [evL_190_nil_false x hl s, zero_mul]
          | some (ε, l, true, s), hj =>
              have hgl : (∀ i ∈ l.val ++ [K + 1], 0 < i) ∧ ¬ BadL190 (l.val ++ [K + 1]) :=
                bridge_good_190 (K := K) l nilGL190 (hlu hj) (by simp [nilGL190])
              have hzero' : ∀ t' : SIdx190 prm, t' ≠ xinv_S190 prm (K + 1) →
                  (rhoR_190 prm (a_R190 prm ^ (cond ε 1 0 : ℕ)) (rhoR_190 prm (coreProd_190 prm l.val)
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

/-- `prime_reduce_left_190`, with the produced monomial's block entries all `> K₀`. -/
theorem reduce_left {y : (R_190 prm)} (hy : augQ_190 prm y = 0) (K₀ : ℕ) {ε₀ : Bool} {m : GL190}
    {d : Bool} {t : SIdx190 prm} (hm : ∀ j ∈ m.val, K₀ < j)
    (hi₀ : evL_190 prm y (some (ε₀, m, d, t)) ≠ 0) :
    ∃ z : (R_190 prm), augQ_190 prm (z * y) = 0 ∧ ∃ (m' : GL190) (d' : Bool) (t' : SIdx190 prm),
      (∀ j ∈ m'.val, K₀ < j) ∧ evL_190 prm (z * y) (some (false, m', d', t')) ≠ 0 := by
  classical
  have hi₀mem : some (ε₀, m, d, t) ∈ (evL_190 prm y).support := Finsupp.mem_support_iff.mpr hi₀
  cases ε₀ with
  | false => exact ⟨1, by rw [one_mul]; exact hy, m, d, t, hm, by rwa [one_mul]⟩
  | true =>
      obtain ⟨K, hKv, hK₀⟩ : ∃ K, wBound190 (evL_190 prm y) ≤ K ∧ K₀ ≤ K :=
        ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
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
        ⟨(K + 1) :: m.val, hgN⟩, d, t, fun j hj => ?_, ?_⟩
      · rcases List.mem_cons.mp hj with rfl | hj
        · omega
        · exact hm j hj
      rw [hw, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finset.sum_eq_single_of_mem (some (true, m, d, t)) hi₀mem hother,
        betaOp_coeff_190 prm hNpos _ hgN, hgv, muS_190_basis_self, map_one, one_mul,
        consW190_coeff_eq_190]
      exact one_ne_zero

/-- **`I_K` is prime.** -/
theorem isPrimeIdeal_I (prm : R_190.Param) (K : ℕ) : IsPrimeIdeal (I prm K) := by
  refine ⟨fun htop => ?_, fun x y hxy => ?_⟩
  · have h1 := (TwoSidedIdeal.one_mem_iff (I prm K)).mpr htop
    rw [mem_I] at h1
    have := h1 none (fun ⟨_, _, _, _, he, _⟩ => by simp at he)
    rw [evL_190_none, map_one] at this
    exact one_ne_zero this
  by_contra hcon
  push Not at hcon
  obtain ⟨hx, hy⟩ := hcon
  have haug : augQ_190 prm x = 0 := by
    by_contra h
    obtain ⟨u, rfl⟩ := isUnit_of_augQ_ne_zero_190 h
    have h1 := hxy ((u⁻¹ : (R_190 prm)ˣ) : (R_190 prm))
    rw [Units.mul_inv, one_mul] at h1
    exact hy h1
  have hbaug : augQ_190 prm y = 0 := by
    by_contra h
    obtain ⟨u, rfl⟩ := isUnit_of_augQ_ne_zero_190 h
    have h1 := hxy ((u⁻¹ : (R_190 prm)ˣ) : (R_190 prm))
    rw [mul_assoc, Units.inv_mul, mul_one] at h1
    exact hx h1
  have hlarge : ∀ z : (R_190 prm), augQ_190 prm z = 0 → z ∉ I prm K → ∃ ε l δ s,
      (∀ j ∈ (l : GL190).val, K < j) ∧ evL_190 prm z (some (ε, l, δ, s)) ≠ 0 := by
    intro z hz hzI
    rw [mem_I] at hzI
    push Not at hzI
    obtain ⟨i, hi, hne⟩ := hzI
    match i, hi, hne with
    | none, _, hne => exact absurd (by rw [evL_190_none, hz]) hne
    | some (ε, l, δ, s), hi, hne =>
        exact ⟨ε, l, δ, s, fun j hj => by
          by_contra h
          exact hi ⟨ε, l, δ, s, rfl, j, hj, by omega⟩, hne⟩
  obtain ⟨ε, l, δ, s, hl, hxne⟩ := hlarge x haug hx
  obtain ⟨z₁, hz₁aug, ε', l', s', hl', hz₁⟩ := reduce_right haug K hl hxne
  obtain ⟨ε₂, m, d, t, hm, hyne⟩ := hlarge y hbaug hy
  obtain ⟨z₂, hz₂aug, m', d', t', hm', hz₂⟩ := reduce_left hbaug K hm hyne
  obtain ⟨r, N, hN, hg, hne⟩ := prime_step_coord_190 hz₁aug hz₂aug K hz₁ hz₂
  have hmem := hxy (z₁ * r * z₂)
  rw [mem_I] at hmem
  apply hne
  rw [show x * z₁ * r * (z₂ * y) = x * (z₁ * r * z₂) * y by simp only [mul_assoc]]
  refine hmem _ ?_
  rintro ⟨ε'', l'', δ'', s'', he, j, hj, hjK⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨-, rfl, -, -⟩ := he
  simp only [List.mem_append, List.mem_cons] at hj
  rcases hj with hj | rfl | hj
  · exact absurd hjK (not_le.mpr (hl' j hj))
  · omega
  · exact absurd hjK (not_le.mpr (hm' j hj))

end R_190

end DartLean
