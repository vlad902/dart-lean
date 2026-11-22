module

public import DartLean.Slop.Rings.R_189.CombModule
public import DartLean.Slop.Rings.R_189.Properties
public import DartLean.Slop.RingProperties.P_148.Def

@[expose] public section

namespace DartLean

/-! # `RING_000189` is neither a left nor a right max ring (`PROP_000148`)

The comb module `M` (`CombModule.lean`) of functions on infinite paths of `E_{F(Y)}` (`Y = ℕ ⊆ ℝ`) with finitely many `n`-th edges in the
support at every depth has no maximal submodule.

* If `K ⊊ M` and `F ∉ K`, splitting `F` along the finitely many first edges of its support and
  repeating gives an infinite path `z` with every cone restriction `(z|ₖ)(z|ₖ)* F ∉ K`
  (`exists_chain`).
* Branching off `z` at depth `n` through a fresh vertex `yₙ = Zₙ ∪ {bₙ}` gives disjoint cones
  `μₙ` and elements `mₙ = W_n (z|ₙ₊₂)* F ∉ K` supported in them; every *comb sum* `Σ_{n∈c} mₙ`
  (`c ⊆ ℕ`) is again in `M`, and `μₙμₙ*` picks out its `n`-th tooth.  So `c ↦ [Σ_{n∈c} mₙ]` is
  an injection `Set ℕ ↪ M ⧸ K`.
* If `K` were maximal, `M ⧸ K` would be cyclic, hence an image of the countable ring `ρ(R_189)`.

The right-hand statement follows through the involution `R_189 ≅ R_189ᵐᵒᵖ` (`R_189.starRing`).
-/

namespace R_189

open CohnPath R_189

/-- The comb module as a left `R_189`-module. -/
@[instance_reducible]
noncomputable def combModule : Module R_189 M := Module.compHom M ρ.toRingHom

attribute [local instance] combModule

theorem smul_eq (r : R_189) (F : M) : r • F = ρ r F := rfl

/-- The cone restriction `p p*`. -/
noncomputable abbrev Rs (v : Vert189) (l : List Edge189) : R_189 :=
  S189.pth v l * S189.pths v l

theorem take_succ_eq_iff {π : Str} {l : List Edge189} {e : Edge189} :
    π.take (l.length + 1) = l ++ [e] ↔ π.take l.length = l ∧ π.get l.length = e := by
  rw [Stream'.take_succ']
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [Stream'.length_take])
    exact ⟨h1, List.singleton_inj.1 h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-! ### Splitting along the support -/

theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → M) (π : Str) :
    (↑(∑ i ∈ s, f i) : Str → ℚ) π = ∑ i ∈ s, (f i).val π := by
  rw [Submodule.coe_sum, Finset.sum_apply]

theorem decomp_zero (F : M) :
    ∃ T : Finset Vert189, F = ∑ v ∈ T, ρ (Rs v []) F := by
  classical
  refine ⟨(F.property.2 0).toFinset.image src189, M_ext fun π hπ => ?_⟩
  rw [coe_sum]
  have hterm : ∀ v, (ρ (Rs v []) F).val π = if start π = v then F.val π else 0 := by
    intro v
    rw [ρ_pth_mul_pths (isPath_nil _ _ v) F hπ]
    simp
  simp_rw [hterm]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · by_contra hne
    exact h (Finset.mem_image.2 ⟨π.get 0, (Set.Finite.mem_toFinset _).2 ⟨π, hne, rfl⟩, rfl⟩)

theorem decomp_step (F : M) {v : Vert189} {l : List Edge189} (hl : IsPath src189 rng189 v l) :
    ∃ E : Finset Edge189, (∀ e ∈ E, IsPath src189 rng189 v (l ++ [e])) ∧
      ρ (Rs v l) F = ∑ e ∈ E, ρ (Rs v (l ++ [e])) F := by
  classical
  refine ⟨(F.property.2 l.length).toFinset.filter (fun e => src189 e = endp rng189 v l),
    fun e he => hl.append (m := [e]) ⟨(Finset.mem_filter.1 he).2, trivial⟩, M_ext fun π hπ => ?_⟩
  rw [coe_sum, ρ_pth_mul_pths hl F hπ]
  have hterm : ∀ e ∈ (F.property.2 l.length).toFinset.filter (fun e => src189 e = endp rng189 v l),
      (ρ (Rs v (l ++ [e])) F).val π =
        if start π = v ∧ π.take l.length = l ∧ π.get l.length = e then F.val π else 0 := by
    intro e he
    rw [ρ_pth_mul_pths (hl.append (m := [e]) ⟨(Finset.mem_filter.1 he).2, trivial⟩) F hπ,
      List.length_append, List.length_singleton]
    simp only [take_succ_eq_iff]
  rw [Finset.sum_congr rfl hterm]
  by_cases hc : start π = v ∧ π.take l.length = l
  · rw [ite_eq_left hc]
    simp only [hc, true_and]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra hne
      refine h (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨π, hne, rfl⟩, ?_⟩)
      rw [← endp_take hπ, hc.1, hc.2]
  · rw [ite_eq_right hc]
    refine (Finset.sum_eq_zero fun e _ => ite_eq_right fun h => hc ⟨h.1, h.2.1⟩).symm

/-! ### A nonzero element -/

/-- The vertex `{0, …, i} ⊆ ℕ ⊆ ℝ`. -/
noncomputable def V0 (i : ℕ) : Vert189 :=
  ⟨(Finset.range (i + 1)).image ((↑) : ℕ → ℝ), by simp⟩

/-- The edge `{0, …, i} → {0, …, i+1}`. -/
noncomputable def E0 (i : ℕ) : Edge189 :=
  ⟨(V0 i, V0 (i + 1)), by
    refine (Finset.ssubset_iff_of_subset ?_).2 ⟨((i + 1 : ℕ) : ℝ), ?_, ?_⟩
    · exact Finset.image_subset_image (Finset.range_subset_range.2 (by omega))
    · exact Finset.mem_image.2 ⟨i + 1, by simp, rfl⟩
    · simp only [V0, Finset.mem_image, Finset.mem_range, not_exists, not_and]
      intro x hx h
      have : x = i + 1 := by exact_mod_cast h
      omega⟩

instance : Nonempty Edge189 := ⟨E0 0⟩

/-- An infinite path `z` from `v` all of whose cone restrictions of `F` avoid `K`. -/
theorem exists_chain (K : Submodule R_189 M) {F : M} (hF : F ∉ K) :
    ∃ (v : Vert189) (z : Str), ∀ k, IsPath src189 rng189 v (z.take k) ∧
      ρ (Rs v (z.take k)) F ∉ K := by
  classical
  have hmem : ∀ (r : R_189) (G : M), G ∈ K → ρ r G ∈ K := fun r G hG => K.smul_mem r hG
  obtain ⟨T, hT⟩ := decomp_zero F
  obtain ⟨v, hv⟩ : ∃ v, ρ (Rs v []) F ∉ K := by
    by_contra hall
    push Not at hall
    exact hF (hT ▸ K.sum_mem fun v _ => hall v)
  have hstep : ∀ l : List Edge189, (IsPath src189 rng189 v l ∧ ρ (Rs v l) F ∉ K) →
      ∃ e, IsPath src189 rng189 v (l ++ [e]) ∧ ρ (Rs v (l ++ [e])) F ∉ K := by
    rintro l ⟨hl, hlK⟩
    obtain ⟨E, hE, hsum⟩ := decomp_step F hl
    by_contra hall
    push Not at hall
    exact hlK (hsum ▸ K.sum_mem fun e he => hall e (hE e he))
  choose! nxt hnxt using hstep
  let seq : ℕ → List Edge189 := fun k => Nat.rec [] (fun _ l => l ++ [nxt l]) k
  have hseq : ∀ k, IsPath src189 rng189 v (seq k) ∧ ρ (Rs v (seq k)) F ∉ K := by
    intro k
    induction k with
    | zero => exact ⟨trivial, hv⟩
    | succ k ih => exact hnxt _ ih
  let z : Str := fun k => nxt (seq k)
  have htake : ∀ k, z.take k = seq k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Stream'.take_succ', ih]; rfl
  exact ⟨v, z, fun k => htake k ▸ hseq k⟩

/-! ### Branching off the chain -/

section Branch

variable {v : Vert189} {z : Str} (hz : ∀ k, IsPath src189 rng189 v (z.take k))

include hz in
theorem endp_take_z (k : ℕ) : endp rng189 v (z.take k) = src189 (z.get k) := by
  have h := hz (k + 1)
  rw [Stream'.take_succ'] at h
  exact h.of_append_right.1.symm

include hz in
theorem conn_z (k : ℕ) : rng189 (z.get k) = src189 (z.get (k + 1)) := by
  have h := endp_take_z hz (k + 1)
  rw [Stream'.take_succ', endp_append, endp_take_z hz k] at h
  simpa using h

theorem exists_bb (z : Str) (n : ℕ) :
    ∃ b ∈ (rng189 (z.get (n + 1))).val, b ∉ (src189 (z.get (n + 1))).val :=
  Finset.exists_of_ssubset (z.get (n + 1)).property

/-- The fresh point `bₙ ∈ Z_{n+2} \ Z_{n+1}`. -/
noncomputable def bb (z : Str) (n : ℕ) : ℝ := (exists_bb z n).choose

theorem bb_mem (z : Str) (n : ℕ) : bb z n ∈ (rng189 (z.get (n + 1))).val :=
  (exists_bb z n).choose_spec.1

theorem bb_notMem (z : Str) (n : ℕ) : bb z n ∉ (src189 (z.get (n + 1))).val :=
  (exists_bb z n).choose_spec.2

/-- The branch vertex `yₙ = Zₙ ∪ {bₙ}`. -/
noncomputable def yy (z : Str) (n : ℕ) : Vert189 :=
  ⟨insert (bb z n) (src189 (z.get n)).val, Finset.insert_nonempty _ _⟩

include hz in
theorem src_sub_next (n : ℕ) : (src189 (z.get n)).val ⊆ (src189 (z.get (n + 1))).val := by
  rw [← conn_z hz n]; exact (z.get n).property.subset

include hz in
theorem bb_notMem_src (n : ℕ) : bb z n ∉ (src189 (z.get n)).val :=
  fun h => bb_notMem z n (src_sub_next hz n h)

/-- The branching edge `gₙ : Zₙ → yₙ`. -/
noncomputable def gg (n : ℕ) : Edge189 :=
  ⟨(src189 (z.get n), yy z n), Finset.ssubset_insert (bb_notMem_src hz n)⟩

/-- The return edge `hₙ : yₙ → Z_{n+2}`. -/
noncomputable def hh (n : ℕ) : Edge189 :=
  ⟨(yy z n, rng189 (z.get (n + 1))), by
    have hsub : insert (bb z n) (src189 (z.get n)).val ⊆ (rng189 (z.get (n + 1))).val :=
      Finset.insert_subset (bb_mem z n) ((src_sub_next hz n).trans (z.get (n + 1)).property.subset)
    obtain ⟨a, ha, ha'⟩ := Finset.exists_of_ssubset (z.get n).property
    have ha2 : a ∈ (src189 (z.get (n + 1))).val := by rw [← conn_z hz n]; exact ha
    refine (Finset.ssubset_iff_of_subset hsub).2 ⟨a, (z.get (n + 1)).property.subset ha2, ?_⟩
    intro hmem
    rcases Finset.mem_insert.1 hmem with h | h
    · exact bb_notMem z n (h ▸ ha2)
    · exact ha' h⟩

theorem gg_ne (n : ℕ) : gg hz n ≠ z.get n := by
  intro h
  have h1 : bb z n ∈ (rng189 (z.get n)).val := by
    rw [← h]; exact Finset.mem_insert_self _ _
  exact bb_notMem z n (conn_z hz n ▸ h1)

/-- The branch path `μₙ = z|ₙ gₙ`. -/
noncomputable def μ (n : ℕ) : List Edge189 := z.take n ++ [gg hz n]

/-- The detour `Wₙ = μₙ hₙ`, a path from `v` to `Z_{n+2}`. -/
noncomputable def W (n : ℕ) : List Edge189 := μ hz n ++ [hh hz n]

theorem isPath_μ (n : ℕ) : IsPath src189 rng189 v (μ hz n) :=
  (hz n).append ⟨(endp_take_z hz n).symm, trivial⟩

theorem endp_μ (n : ℕ) : endp rng189 v (μ hz n) = yy z n := by
  rw [μ, endp_append]; rfl

theorem isPath_W (n : ℕ) : IsPath src189 rng189 v (W hz n) :=
  (isPath_μ hz n).append ⟨(endp_μ hz n).symm, trivial⟩

theorem endp_W (n : ℕ) : endp rng189 v (W hz n) = endp rng189 v (z.take (n + 2)) := by
  rw [W, endp_append, endp_μ, endp_take_z hz (n + 2), ← conn_z hz (n + 1)]; rfl

theorem length_μ (n : ℕ) : (μ hz n).length = n + 1 := by
  simp [μ, Stream'.length_take]

/-- `rₙ = Wₙ (z|ₙ₊₂)*`: transplants the cone at `z|ₙ₊₂` into the cone at `Wₙ`. -/
noncomputable def rr (n : ℕ) : R_189 := S189.pth v (W hz n) * S189.pths v (z.take (n + 2))

theorem back_mul_rr (n : ℕ) :
    S189.pth v (z.take (n + 2)) * S189.pths v (W hz n) * rr hz n = Rs v (z.take (n + 2)) := by
  have h1 : S189.pths v (W hz n) * S189.pth v (W hz n) = S189.pv (endp rng189 v (W hz n)) := by
    simpa using S189.pths_mul_pth_append (isPath_W hz n) []
  calc S189.pth v (z.take (n + 2)) * S189.pths v (W hz n) * rr hz n
      = S189.pth v (z.take (n + 2)) * (S189.pths v (W hz n) * S189.pth v (W hz n)) *
          S189.pths v (z.take (n + 2)) := by simp only [rr, mul_assoc]
    _ = Rs v (z.take (n + 2)) := by rw [h1, endp_W, S189.pth_mul_pv_endp]

theorem Rs_μ_mul_rr (n : ℕ) : Rs v (μ hz n) * rr hz n = rr hz n := by
  calc Rs v (μ hz n) * rr hz n
      = S189.pth v (μ hz n) * (S189.pths v (μ hz n) * S189.pth v (μ hz n ++ [hh hz n])) *
          S189.pths v (z.take (n + 2)) := by simp only [Rs, rr, W, mul_assoc]
    _ = rr hz n := by
        rw [S189.pths_mul_pth_append (isPath_μ hz n), S189.pth_mul_pth]; rfl

theorem get_of_cone {π : Str} {n : ℕ} (h : π.take (n + 1) = μ hz n) :
    π.get n = gg hz n ∧ ∀ j < n, π.get j = z.get j := by
  have key : ∀ i < n + 1, (μ hz n)[i]? = some (π.get i) := fun i hi => by
    rw [← h, Stream'.getElem?_take hi]
  constructor
  · have h1 := key n (by omega)
    rw [μ, List.getElem?_append_right (by simp [Stream'.length_take])] at h1
    simpa [Stream'.length_take] using h1.symm
  · intro j hj
    have h1 := key j (by omega)
    rw [μ, List.getElem?_append_left (by simp [Stream'.length_take]; omega),
      Stream'.getElem?_take hj] at h1
    simpa using h1.symm

theorem cone_unique {π : Str} {n n' : ℕ} (h : π.take (n + 1) = μ hz n)
    (h' : π.take (n' + 1) = μ hz n') : n = n' := by
  rcases lt_trichotomy n n' with hlt | heq | hgt
  · exact absurd (((get_of_cone hz h).1).symm.trans ((get_of_cone hz h').2 n hlt)) (gg_ne hz n)
  · exact heq
  · exact absurd (((get_of_cone hz h').1).symm.trans ((get_of_cone hz h).2 n' hgt)) (gg_ne hz n')

/-! ### The teeth and the comb sums -/

variable (F : M)

/-- The `n`-th tooth `mₙ = rₙ F`. -/
noncomputable def mm (n : ℕ) : M := ρ (rr hz n) F

theorem mm_fix (n : ℕ) : ρ (Rs v (μ hz n)) (mm hz F n) = mm hz F n := by
  rw [mm, ← mul_apply_eq_comp, ← map_mul, Rs_μ_mul_rr]

theorem mm_supp {n : ℕ} {π : Str} (h : (mm hz F n).val π ≠ 0) :
    start π = v ∧ π.take (n + 1) = μ hz n := by
  have hπ := (mm hz F n).property.1 π h
  rw [← mm_fix, ρ_pth_mul_pths (isPath_μ hz n) _ hπ, length_μ] at h
  by_contra hc
  exact h (ite_eq_right hc)

theorem mm_uniq {n n' : ℕ} {π : Str} (h : (mm hz F n).val π ≠ 0) (h' : (mm hz F n').val π ≠ 0) :
    n = n' :=
  cone_unique hz (mm_supp hz F h).2 (mm_supp hz F h').2

open Classical in
/-- The comb sum `Σ_{n ∈ c} mₙ`, pointwise (the teeth have disjoint supports). -/
noncomputable def fc (c : Set ℕ) (π : Str) : ℚ :=
  if h : ∃ n, n ∈ c ∧ (mm hz F n).val π ≠ 0 then (mm hz F h.choose).val π else 0

open Classical in
theorem fc_of (c : Set ℕ) {n : ℕ} {π : Str} (h : (mm hz F n).val π ≠ 0) :
    fc hz F c π = if n ∈ c then (mm hz F n).val π else 0 := by
  classical
  unfold fc
  by_cases hn : n ∈ c
  · have hex : ∃ n, n ∈ c ∧ (mm hz F n).val π ≠ 0 := ⟨n, hn, h⟩
    rw [dite_eq_left hex, ite_eq_left hn, mm_uniq hz F hex.choose_spec.2 h]
  · rw [ite_eq_right hn, dite_eq_right]
    rintro ⟨n', hn', h'⟩
    exact hn (mm_uniq hz F h' h ▸ hn')

theorem fc_ne_zero {c : Set ℕ} {π : Str} (h : fc hz F c π ≠ 0) :
    ∃ n, (mm hz F n).val π ≠ 0 := by
  classical
  unfold fc at h
  by_cases hex : ∃ n, n ∈ c ∧ (mm hz F n).val π ≠ 0
  · exact ⟨_, hex.choose_spec.2⟩
  · exact absurd (dite_eq_right hex) h

theorem fc_mem (c : Set ℕ) : fc hz F c ∈ Mset := by
  refine ⟨fun π h => ?_, fun j => ?_⟩
  · obtain ⟨n, hn⟩ := fc_ne_zero hz F h
    exact (mm hz F n).property.1 π hn
  · refine (((Set.finite_singleton (gg hz j)).insert (z.get j)).union
      ((Finset.range j).finite_toSet.biUnion fun n _ => (mm hz F n).property.2 j)).subset ?_
    rintro _ ⟨π, hπ, rfl⟩
    obtain ⟨n, hn⟩ := fc_ne_zero hz F hπ
    have hcone := (mm_supp hz F hn).2
    rcases lt_trichotomy j n with hlt | heq | hgt
    · exact Or.inl (Or.inl ((get_of_cone hz hcone).2 j hlt))
    · subst heq
      exact Or.inl (Or.inr (get_of_cone hz hcone).1)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hgt)) ⟨π, hn, rfl⟩)

/-- The comb sum, as an element of `M`. -/
noncomputable def mc (c : Set ℕ) : M := ⟨fc hz F c, fc_mem hz F c⟩

open Classical in
theorem Rs_μ_mc (c : Set ℕ) (n : ℕ) :
    ρ (Rs v (μ hz n)) (mc hz F c) = if n ∈ c then mm hz F n else 0 := by
  classical
  refine M_ext fun π hπ => ?_
  rw [ρ_pth_mul_pths (isPath_μ hz n) _ hπ, length_μ]
  have hrhs : ((if n ∈ c then mm hz F n else 0 : M) : Str → ℚ) π =
      if n ∈ c then (mm hz F n).val π else 0 := by
    split_ifs <;> rfl
  rw [hrhs]
  by_cases hm0 : (mm hz F n).val π = 0
  · rw [hm0, ite_self]
    by_cases hc : start π = v ∧ π.take (n + 1) = μ hz n
    · rw [ite_eq_left hc]
      change fc hz F c π = 0
      by_contra hne
      obtain ⟨n', hn'⟩ := fc_ne_zero hz F hne
      have := cone_unique hz hc.2 (mm_supp hz F hn').2
      subst this
      exact hn' hm0
    · rw [ite_eq_right hc]
  · rw [ite_eq_left (mm_supp hz F hm0)]
    exact fc_of hz F c hm0

end Branch

/-! ### No maximal submodule -/

/-- For any `F ∉ K`, the quotient `M ⧸ K` receives an injection from `Set ℕ`. -/
theorem exists_injective_set (K : Submodule R_189 M) {F : M} (hF : F ∉ K) :
    ∃ f : Set ℕ → M ⧸ K, Function.Injective f := by
  obtain ⟨v, z, hzk⟩ := exists_chain K hF
  have hz : ∀ k, IsPath src189 rng189 v (z.take k) := fun k => (hzk k).1
  have hmm : ∀ n, mm hz F n ∉ K := by
    intro n hmem
    have h := K.smul_mem (S189.pth v (z.take (n + 2)) * S189.pths v (W hz n)) hmem
    rw [smul_eq, mm, ← mul_apply_eq_comp, ← map_mul, back_mul_rr] at h
    exact (hzk (n + 2)).2 h
  refine ⟨fun c => Submodule.Quotient.mk (mc hz F c), fun c c' hcc => ?_⟩
  have hK : mc hz F c - mc hz F c' ∈ K := (Submodule.Quotient.eq K).1 hcc
  by_contra hne
  obtain ⟨n, hn⟩ : ∃ n, ¬ (n ∈ c ↔ n ∈ c') := by
    by_contra h
    push Not at h
    exact hne (Set.ext h)
  have h2 := K.smul_mem (Rs v (μ hz n)) hK
  rw [smul_eq, map_sub, Rs_μ_mc, Rs_μ_mc] at h2
  by_cases h1 : n ∈ c
  · have h1' : n ∉ c' := fun h => hn ⟨fun _ => h, fun _ => h1⟩
    rw [ite_eq_left h1, ite_eq_right h1', sub_zero] at h2
    exact hmm n h2
  · have h1' : n ∈ c' := by
      by_contra h
      exact hn ⟨fun h' => absurd h' h1, fun h' => absurd h' h⟩
    rw [ite_eq_right h1, ite_eq_left h1', zero_sub, neg_mem_iff] at h2
    exact hmm n h2

/-- A maximal submodule would make `M ⧸ K` cyclic, hence countable. -/
theorem countable_quot_of_isCoatom {K : Submodule R_189 M} (hK : IsCoatom K) {F : M}
    (hF : F ∉ K) : Countable (M ⧸ K) := by
  have := countable_range_ρ
  have hsup : K ⊔ Submodule.span R_189 {F} = ⊤ :=
    hK.2 _ (lt_of_le_of_ne le_sup_left fun h =>
      hF (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self F)))
  refine Function.Surjective.countable
    (f := fun φ : ρ.range => Submodule.Quotient.mk (p := K) ((φ : Module.End ℚ M) F)) ?_
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K x
  have hx : x ∈ K ⊔ Submodule.span R_189 {F} := hsup ▸ Submodule.mem_top
  obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
  refine ⟨⟨ρ a, a, rfl⟩, (Submodule.Quotient.eq K).2 ?_⟩
  change ρ a F - (y + a • F) ∈ K
  rw [smul_eq, sub_add_eq_sub_sub, sub_sub_cancel_left, neg_mem_iff]
  exact hy

theorem no_coatom (K : Submodule R_189 M) (hK : IsCoatom K) : False := by
  obtain ⟨F, hF⟩ : ∃ F, F ∉ K := by
    by_contra h
    push Not at h
    exact hK.1 (eq_top_iff.2 fun x _ => h x)
  have := countable_quot_of_isCoatom hK hF
  obtain ⟨f, hf⟩ := exists_injective_set K hF
  have : Countable (Set ℕ) := hf.countable
  have h1 := Cardinal.mk_le_aleph0 (α := Set ℕ)
  rw [Cardinal.mk_set, Cardinal.mk_nat] at h1
  exact absurd h1 (not_le.2 (Cardinal.cantor _))

theorem valid_E0 : Valid E0 :=
  ⟨fun _ => rfl, fun i x hx => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨k, rfl⟩⟩

open Classical in
/-- The indicator of the path `E0`. -/
noncomputable def δ0 : Str → ℚ := fun π => if π = E0 then 1 else 0

theorem δ0_mem : δ0 ∈ Mset := by
  classical
  refine ⟨fun π h => ?_, fun n => (Set.finite_singleton (E0 n)).subset ?_⟩
  · by_cases hπ : π = E0
    · exact hπ ▸ valid_E0
    · exact absurd (by simp [δ0, hπ]) h
  · rintro _ ⟨π, hπ, rfl⟩
    by_cases h : π = E0
    · rw [h]; rfl
    · exact absurd (by simp [δ0, h]) hπ

instance : Nontrivial M :=
  ⟨⟨⟨δ0, δ0_mem⟩, 0, fun h => by
    have h1 := congrArg (fun F : M => F.val E0) h
    change δ0 E0 = 0 at h1
    have h2 : δ0 E0 = 1 := by unfold δ0; exact ite_eq_left rfl
    exact one_ne_zero (h2.symm.trans h1)⟩⟩

end R_189

open R_189 in
/-- **`RING_000189` is not a left max ring**: the comb module has no maximal submodule. -/
@[dart_ring_property]
theorem not_P_148_left_R_189 : ¬ P_148.left R_189 := fun h => by
  let _ : Module R_189 M := combModule
  obtain ⟨K, hK⟩ := h M inferInstance
  exact no_coatom K hK

/-- **`RING_000189` is not a right max ring** (`PROP_000148`, DART side 3), via the involution
`R_189 ≅ R_189ᵐᵒᵖ`. -/
@[dart_ring_property]
theorem not_P_148_right_R_189 : ¬ P_148.right R_189 := fun h => by
  let _ : StarRing R_189 := R_189.starRing
  exact not_P_148_left_R_189 (P_148.well_defined (starRingEquiv (R := R_189)).symm h)

end DartLean
