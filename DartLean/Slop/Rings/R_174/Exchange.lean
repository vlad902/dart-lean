module

public import DartLean.Slop.Rings.R_174.Splitting

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # `RCFM_ω(ℚ)` is an exchange ring — the geometry

This is the Lean transcription of K. C. O'Meara, *The exchange property for row and column-finite
matrix rings*, J. Algebra **268** (2003), 744–749, **Theorem 1** (`B(R)` is an exchange ring for
every von Neumann regular `R`), specialised to `R = ℚ`.  Over a field every module is free, so
O'Meara's Lemma 2 (intersections of finitely generated submodules of a projective module are
finitely generated, via regularity) and his uses of `[VNRR, 1.11 and 2.2]` collapse to
"a subspace of a finite-dimensional space is finite-dimensional", which is what makes the
transcription feasible.

The pieces, with O'Meara's numbering:

* `R_174.exists_factor` — **Lemma 3** (the direction used): if the columns of `x` factor through
  `y` with the witnesses drifting into ever deeper tails, then `x = y * z` with `z ∈ RCFM`.
* `R_174.Ssub` — his `S_k = a(V_k) + (1-a)(V_k)`, and `R_174.exists_Ssub_le_tail` is **Lemma 1**.
* `R_174.EStage` / `R_174.EStage.step` — the staircase `S_{kᵢ} = Cᵢ ⊕ Dᵢ ⊕ S_{kᵢ₊₁}` with
  `Cᵢ ⊆ a(V_{kᵢ})`, `Dᵢ ⊆ (1-a)(V_{kᵢ})`, arranged so that the blocks exhaust `V`.
* `R_174.exists_exchange_idempotent` — the conclusion: for every `a ∈ RCFM` there is an idempotent
  `e` with `e ∈ a·RCFM` and `1 - e ∈ (1-a)·RCFM`.

`R_174/Properties.lean` turns that into DART's `PROP_000047` cell.
-/

namespace R_174

/-! ### Lemma 3: factoring a matrix through another -/

/-- **O'Meara's Lemma 3**, the direction we need.  If every column of `x` is `y` applied to
something, and the witnesses for the columns beyond level `m` can be taken inside `tail k` (with
`m` depending on `k`), then `x = y * z` for a row-and-column-finite `z`. -/
theorem exists_factor (x y : Module.End ℚ VV)
    (h0 : ∀ i : ℕ, ∃ w : VV, x (Finsupp.single i 1) = y w)
    (h : ∀ k : ℕ, ∃ m : ℕ, ∀ i, m ≤ i → ∃ w ∈ tail k, x (Finsupp.single i 1) = y w) :
    ∃ z : Module.End ℚ VV, z ∈ R_174Sub ∧ x = y * z := by
  classical
  set Q : ℕ → ℕ → Prop :=
    fun k m => ∀ i, m ≤ i → ∃ w ∈ tail k, x (Finsupp.single i 1) = y w with hQ
  have hQex : ∀ k, ∃ m, Q k m := h
  have hQ0 : Q 0 0 := by
    intro i _
    obtain ⟨w, hw⟩ := h0 i
    exact ⟨w, by rw [tail_zero]; trivial, hw⟩
  set M : ℕ → ℕ := fun k => Nat.find (hQex k) with hM
  have hMspec : ∀ k, Q k (M k) := fun k => Nat.find_spec (hQex k)
  have hM0 : M 0 = 0 := Nat.le_zero.mp (Nat.find_le hQ0)
  set MM : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup M with hMM
  have hMle : ∀ k, M k ≤ MM k := fun k => Finset.le_sup (Finset.self_mem_range_succ k)
  have hMMmono : Monotone MM := fun p q hpq =>
    Finset.sup_mono (fun _ hx => Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hx; omega))
  have hMM0 : MM 0 = 0 := by
    have hr : MM 0 = M 0 := by simp [hMM, Finset.range_one]
    rw [hr, hM0]
  set lev : ℕ → ℕ := fun i => Nat.findGreatest (fun k => MM k ≤ i) i with hlev
  have hlevspec : ∀ i, MM (lev i) ≤ i := by
    intro i
    have hP0 : MM 0 ≤ i := by rw [hMM0]; exact Nat.zero_le i
    exact Nat.findGreatest_spec (P := fun k => MM k ≤ i) (Nat.zero_le i) hP0
  have hlevge : ∀ k i, MM k ≤ i → k ≤ i → k ≤ lev i := fun k i h1 h2 =>
    Nat.le_findGreatest h2 h1
  have hwex : ∀ i, ∃ w ∈ tail (lev i), x (Finsupp.single i 1) = y w := fun i =>
    hMspec (lev i) i (le_trans (hMle _) (hlevspec i))
  set w : ℕ → VV := fun i => (hwex i).choose with hw
  have hwmem : ∀ i, w i ∈ tail (lev i) := fun i => (hwex i).choose_spec.1
  have hweq : ∀ i, x (Finsupp.single i 1) = y (w i) := fun i => (hwex i).choose_spec.2
  refine ⟨Finsupp.lsum ℚ fun i => LinearMap.toSpanSingleton ℚ VV (w i), ?_, ?_⟩
  · refine mem_R_174Sub_of_tail fun k => ?_
    refine ⟨max (MM k) k, fun v hv => ?_⟩
    have hz : (Finsupp.lsum ℚ fun i => LinearMap.toSpanSingleton ℚ VV (w i)) v
        = v.sum fun i c => c • w i := rfl
    rw [hz, Finsupp.sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    refine Submodule.smul_mem _ _ ?_
    have him : max (MM k) k ≤ i := by
      by_contra hlt
      exact Finsupp.mem_support_iff.mp hi (mem_tail.mp hv i (not_le.mp hlt))
    exact tail_anti (hlevge k i (le_trans (le_max_left _ _) him)
      (le_trans (le_max_right _ _) him)) (hwmem i)
  · refine ext_of_single fun j => ?_
    have hz : (Finsupp.lsum ℚ fun i => LinearMap.toSpanSingleton ℚ VV (w i))
        (Finsupp.single j (1 : ℚ)) = w j := by
      simp [Finsupp.lsum_single, LinearMap.toSpanSingleton]
    rw [mul_apply_eq_comp, hz, ← hweq j]

/-! ### Lemma 1: the chain `S_k` -/

variable (a : Module.End ℚ VV)

/-- `S_k = a(tail k) + (1 - a)(tail k)`. -/
noncomputable def Ssub (k : ℕ) : Submodule ℚ VV :=
  Submodule.map a (tail k) ⊔ Submodule.map (1 - a) (tail k)

theorem Ssub_anti {k l : ℕ} (h : k ≤ l) : Ssub a l ≤ Ssub a k :=
  sup_le_sup (Submodule.map_mono (tail_anti h)) (Submodule.map_mono (tail_anti h))

theorem tail_le_Ssub (k : ℕ) : tail k ≤ Ssub a k := by
  intro v hv
  have hrw : v = a v + (1 - a) v := by
    rw [LinearMap.sub_apply, one_apply_eq_self]; abel
  rw [hrw]
  exact Submodule.add_mem_sup ⟨v, hv, rfl⟩ ⟨v, hv, rfl⟩

theorem Ssub_zero_eq_top : Ssub a 0 = ⊤ :=
  eq_top_iff.mpr (le_trans (by rw [tail_zero]) (tail_le_Ssub a 0))

/-- **O'Meara's Lemma 1**: `S_m` eventually sits inside any prescribed tail.  This is where
membership in `R_174` (rather than in the full column-finite ring) is used. -/
theorem exists_Ssub_le_tail (ha : a ∈ R_174Sub) (k : ℕ) : ∃ m : ℕ, Ssub a m ≤ tail k := by
  obtain ⟨m₁, hm₁⟩ := exists_tail_map ha k
  obtain ⟨m₂, hm₂⟩ := exists_tail_map (R_174Sub.sub_mem (R_174Sub.one_mem) ha) k
  refine ⟨max m₁ m₂, sup_le ?_ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hm₁ v (tail_anti (le_max_left _ _) hv)
  · rintro _ ⟨v, hv, rfl⟩
    exact hm₂ v (tail_anti (le_max_right _ _) hv)

/-! ### The staircase -/

theorem Ssub_eq (a : Module.End ℚ VV) (k : ℕ) :
    Ssub a k = Submodule.map a (tail k) ⊔ Submodule.map (1 - a) (tail k) := rfl

/-- A stage of O'Meara's staircase for the element `a`: a block `C ⊕ D` complementing `S_k`. -/
structure EStage (a : Module.End ℚ VV) where
  /-- current level -/
  k : ℕ
  /-- the part built inside the images of `a` -/
  C : Submodule ℚ VV
  /-- the part built inside the images of `1 - a` -/
  D : Submodule ℚ VV
  disj : Disjoint C D
  compl : IsCompl (C ⊔ D) (Ssub a k)

/-- The trivial stage. -/
noncomputable def einitStage (a : Module.End ℚ VV) : EStage a where
  k := 0
  C := ⊥
  D := ⊥
  disj := disjoint_bot_left
  compl := by rw [sup_idem, Ssub_zero_eq_top]; exact isCompl_bot_top

/-- **The inductive step** (O'Meara, proof of Theorem 1). -/
theorem EStage.step (a : Module.End ℚ VV) (ha : a ∈ R_174Sub) (st : EStage a) (x : VV) :
    ∃ st' : EStage a, st.k < st'.k ∧ st.C ≤ st'.C ∧ st.D ≤ st'.D ∧
      st'.C ≤ st.C ⊔ Submodule.map a (tail st.k) ∧
      st'.D ≤ st.D ⊔ Submodule.map (1 - a) (tail st.k) ∧
      x ∈ st'.C ⊔ st'.D := by
  classical
  -- decompose `x` against the current block
  have hxtop : x ∈ (st.C ⊔ st.D) ⊔ Ssub a st.k := by rw [st.compl.codisjoint.eq_top]; trivial
  obtain ⟨hvec, hhmem, p, hp, hxp⟩ := Submodule.mem_sup.mp hxtop
  rw [Ssub_eq] at hp
  obtain ⟨u, hu, w, hw, hpw⟩ := Submodule.mem_sup.mp hp
  -- replace `span w` by a piece disjoint from `span u`
  obtain ⟨Z2, hZ2W, hZ2disj, hWZ2⟩ :=
    exists_disjoint_sub (Submodule.span ℚ ({u} : Set VV)) (Submodule.span ℚ ({w} : Set VV))
  set Z : Submodule ℚ VV := Submodule.span ℚ ({u} : Set VV) ⊔ Z2 with hZdef
  -- `Z` is finite-dimensional, so it misses a deep enough `S m`
  obtain ⟨N, hN⟩ := exists_le_head (M := Submodule.span ℚ ({u, w} : Set VV))
    (Submodule.fg_span (Set.toFinite _))
  have hspanu : Submodule.span ℚ ({u} : Set VV) ≤ head N :=
    le_trans (Submodule.span_mono (by simp)) hN
  have hspanw : Submodule.span ℚ ({w} : Set VV) ≤ head N :=
    le_trans (Submodule.span_mono (by simp)) hN
  have hZN : Z ≤ head N := sup_le hspanu (le_trans hZ2W hspanw)
  obtain ⟨m₀, hm₀⟩ := exists_Ssub_le_tail a ha N
  set m : ℕ := max m₀ (st.k + 1) with hmdef
  have hmk : st.k < m := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hZSm : Disjoint Z (Ssub a m) := by
    rw [disjoint_iff_inf_le]
    rintro z ⟨hz1, hz2⟩
    exact (disjoint_head_tail N).le_bot
      ⟨hZN hz1, hm₀ (Ssub_anti a (le_max_left _ _) hz2)⟩
  set X : Submodule ℚ VV := Z ⊔ Ssub a m with hXdef
  have hZX : Z ≤ X := le_sup_left
  have hSmX : Ssub a m ≤ X := le_sup_right
  -- the `a`-side finite block
  set Aspan : Submodule ℚ VV := Submodule.map a (tail st.k ⊓ head m) with hAspan
  obtain ⟨A', -, hA'le, hA'disj, hA'sup⟩ :=
    exists_relative_compl (M := Aspan) (W := Aspan ⊓ X) (Y := ⊥) inf_le_left bot_le
      disjoint_bot_left
  have hA'X : Disjoint A' X := by
    rw [disjoint_iff_inf_le]
    rintro z ⟨hz1, hz2⟩
    exact hA'disj.le_bot ⟨hz1, hA'le hz1, hz2⟩
  have hAspanX : Aspan ⊔ X = A' ⊔ X := by
    refine le_antisymm ?_ (sup_le_sup_right hA'le X)
    rw [← hA'sup]
    exact sup_le (sup_le le_sup_left (le_sup_of_le_right inf_le_right)) le_sup_right
  have hAspanU : Aspan ≤ Submodule.map a (tail st.k) := Submodule.map_mono inf_le_left
  have hUimle : Submodule.map a (tail st.k) ≤ Aspan ⊔ X := by
    refine le_trans (Submodule.map_mono (tail_le_band_sup_tail (le_of_lt hmk))) ?_
    rw [Submodule.map_sup]
    exact sup_le le_sup_left
      (le_sup_of_le_right (le_trans (le_trans le_sup_left (le_of_eq (Ssub_eq a m).symm)) hSmX))
  -- the `(1-a)`-side finite block
  set Bspan : Submodule ℚ VV := Submodule.map (1 - a) (tail st.k ⊓ head m) with hBspan
  obtain ⟨B', -, hB'le, hB'disj, hB'sup⟩ :=
    exists_relative_compl (M := Bspan) (W := Bspan ⊓ (A' ⊔ X)) (Y := ⊥) inf_le_left bot_le
      disjoint_bot_left
  have hB'AX : Disjoint B' (A' ⊔ X) := by
    rw [disjoint_iff_inf_le]
    rintro z ⟨hz1, hz2⟩
    exact hB'disj.le_bot ⟨hz1, hB'le hz1, hz2⟩
  have hBspanAX : Bspan ⊔ (A' ⊔ X) = B' ⊔ (A' ⊔ X) := by
    refine le_antisymm ?_ (sup_le_sup_right hB'le _)
    rw [← hB'sup]
    exact sup_le (sup_le le_sup_left (le_sup_of_le_right inf_le_right)) le_sup_right
  have hBspanW : Bspan ≤ Submodule.map (1 - a) (tail st.k) := Submodule.map_mono inf_le_left
  have hWimle : Submodule.map (1 - a) (tail st.k) ≤ Bspan ⊔ X := by
    refine le_trans (Submodule.map_mono (tail_le_band_sup_tail (le_of_lt hmk))) ?_
    rw [Submodule.map_sup]
    exact sup_le le_sup_left
      (le_sup_of_le_right (le_trans (le_trans le_sup_right (le_of_eq (Ssub_eq a m).symm)) hSmX))
  -- the two new blocks
  set Cnew : Submodule ℚ VV := A' ⊔ Submodule.span ℚ ({u} : Set VV) with hCnew
  set Dnew : Submodule ℚ VV := B' ⊔ Z2 with hDnew
  have hCnewU : Cnew ≤ Submodule.map a (tail st.k) :=
    sup_le (le_trans hA'le hAspanU) (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hu)
  have hDnewW : Dnew ≤ Submodule.map (1 - a) (tail st.k) :=
    sup_le (le_trans hB'le hBspanW)
      (le_trans hZ2W (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hw))
  have hCnewS : Cnew ≤ Ssub a st.k := le_trans hCnewU (by rw [Ssub_eq]; exact le_sup_left)
  have hDnewS : Dnew ≤ Ssub a st.k := le_trans hDnewW (by rw [Ssub_eq]; exact le_sup_right)
  have hXS : X ≤ Ssub a st.k := by
    refine sup_le (sup_le ?_ ?_) (Ssub_anti a (le_of_lt hmk))
    · rw [Submodule.span_le, Set.singleton_subset_iff, Ssub_eq]
      exact Submodule.mem_sup_left hu
    · refine le_trans hZ2W ?_
      rw [Submodule.span_le, Set.singleton_subset_iff, Ssub_eq]
      exact Submodule.mem_sup_right hw
  -- `S_r` is exactly `A' ⊕ X ⊕ B'`
  have hSr : Ssub a st.k = (A' ⊔ X) ⊔ B' := by
    refine le_antisymm ?_ ?_
    · rw [Ssub_eq]
      refine sup_le ?_ ?_
      · exact le_trans (le_trans hUimle (le_of_eq hAspanX)) le_sup_left
      · refine le_trans hWimle ?_
        have h1 : Bspan ⊔ X ≤ Bspan ⊔ (A' ⊔ X) := sup_le_sup_left le_sup_right _
        refine le_trans h1 ?_
        rw [hBspanAX]
        exact sup_le le_sup_right le_sup_left
    · refine sup_le (sup_le ?_ hXS) ?_
      · exact le_trans (le_trans hA'le hAspanU) (by rw [Ssub_eq]; exact le_sup_left)
      · exact le_trans (le_trans hB'le hBspanW) (by rw [Ssub_eq]; exact le_sup_right)
  have hSr2 : Ssub a st.k = (Cnew ⊔ Dnew) ⊔ Ssub a m := by
    refine le_antisymm ?_ (sup_le (sup_le hCnewS hDnewS) (Ssub_anti a (le_of_lt hmk)))
    rw [hSr, hXdef, hZdef]
    refine sup_le (sup_le ?_ (sup_le (sup_le ?_ ?_) le_sup_right)) ?_
    · exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)
    · exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
    · exact le_sup_of_le_left (le_sup_of_le_right le_sup_right)
    · exact le_sup_of_le_left (le_sup_of_le_right le_sup_left)
  -- directness of the new blocks
  have hCDSm : Disjoint (Cnew ⊔ Dnew) (Ssub a m) := by
    rw [disjoint_iff_inf_le]
    rintro z ⟨hz1, hz2⟩
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp hz1
    obtain ⟨α, hα, su, hsu, rfl⟩ := Submodule.mem_sup.mp hc
    obtain ⟨β, hβ, sw, hsw, rfl⟩ := Submodule.mem_sup.mp hd
    have hsuX : su ∈ X := hZX (Submodule.mem_sup_left hsu)
    have hswX : sw ∈ X := hZX (Submodule.mem_sup_right hsw)
    have hzX : α + su + (β + sw) ∈ X := hSmX hz2
    have hβ0 : β = 0 := by
      have hrw : β = α + su + (β + sw) - α - su - sw := by abel
      have hmem : β ∈ A' ⊔ X := by
        rw [hrw]
        exact sub_mem (sub_mem (sub_mem (Submodule.mem_sup_right hzX)
          (Submodule.mem_sup_left hα)) (Submodule.mem_sup_right hsuX))
          (Submodule.mem_sup_right hswX)
      simpa using hB'AX.le_bot ⟨hβ, hmem⟩
    have hα0 : α = 0 := by
      have hrw : α = α + su + (β + sw) - su - sw - β := by abel
      have hmem : α ∈ X := by
        rw [hrw]
        exact sub_mem (sub_mem (sub_mem hzX hsuX) hswX)
          (by rw [hβ0]; exact Submodule.zero_mem _)
      simpa using hA'X.le_bot ⟨hα, hmem⟩
    have hfin : α + su + (β + sw) ∈ Z ⊓ Ssub a m := by
      refine ⟨?_, hz2⟩
      rw [hα0, hβ0]
      have hrw : (0 : VV) + su + (0 + sw) = su + sw := by abel
      rw [hrw]
      exact Submodule.add_mem_sup hsu hsw
    simpa using hZSm.le_bot hfin
  have hCDdisj : Disjoint Cnew Dnew := by
    rw [disjoint_iff_inf_le]
    rintro z ⟨hz1, hz2⟩
    obtain ⟨α, hα, su, hsu, hzc⟩ := Submodule.mem_sup.mp hz1
    obtain ⟨β, hβ, sw, hsw, hzd⟩ := Submodule.mem_sup.mp hz2
    have hsuX : su ∈ X := hZX (Submodule.mem_sup_left hsu)
    have hswX : sw ∈ X := hZX (Submodule.mem_sup_right hsw)
    have hβ0 : β = 0 := by
      have hrw : β = α + su - sw := by
        have h1 : α + su = β + sw := by rw [hzc, hzd]
        rw [h1]; abel
      have hmem : β ∈ A' ⊔ X := by
        rw [hrw]
        exact sub_mem (Submodule.add_mem_sup hα hsuX) (Submodule.mem_sup_right hswX)
      simpa using hB'AX.le_bot ⟨hβ, hmem⟩
    have hzsw : z = sw := by rw [← hzd, hβ0, zero_add]
    have hα0 : α = 0 := by
      have hrw : α = sw - su := by rw [← hzc] at hzsw; rw [← hzsw]; abel
      have hmem : α ∈ X := by rw [hrw]; exact sub_mem hswX hsuX
      simpa using hA'X.le_bot ⟨hα, hmem⟩
    have hzsu : z = su := by rw [← hzc, hα0, zero_add]
    have : z ∈ Submodule.span ℚ ({u} : Set VV) ⊓ Z2 := ⟨hzsu ▸ hsu, hzsw ▸ hsw⟩
    simpa using hZ2disj.le_bot this
  -- assemble the new stage
  set C' : Submodule ℚ VV := st.C ⊔ Cnew with hC'def
  set D' : Submodule ℚ VV := st.D ⊔ Dnew with hD'def
  have hHsum : C' ⊔ D' = (st.C ⊔ st.D) ⊔ (Cnew ⊔ Dnew) := by rw [hC'def, hD'def]; ac_rfl
  have hcompl' : IsCompl (C' ⊔ D') (Ssub a m) := by
    rw [hHsum]
    constructor
    · rw [disjoint_iff_inf_le]
      rintro z ⟨hz1, hz2⟩
      obtain ⟨h1, hh1, t, ht, rfl⟩ := Submodule.mem_sup.mp hz1
      have h10 : h1 = 0 := by
        have hmem : h1 ∈ (st.C ⊔ st.D) ⊓ Ssub a st.k := by
          refine ⟨hh1, ?_⟩
          have hrw : h1 = h1 + t - t := by abel
          rw [hrw]
          exact sub_mem (Ssub_anti a (le_of_lt hmk) hz2)
            (le_trans (sup_le hCnewS hDnewS) le_rfl ht)
        simpa using st.compl.disjoint.le_bot hmem
      have hfin : h1 + t ∈ (Cnew ⊔ Dnew) ⊓ Ssub a m := ⟨by rw [h10, zero_add]; exact ht, hz2⟩
      simpa using hCDSm.le_bot hfin
    · rw [codisjoint_iff, sup_assoc, ← hSr2, ← codisjoint_iff]
      exact st.compl.codisjoint
  have hdisj' : Disjoint C' D' := by
    rw [disjoint_iff_inf_le]
    rintro z ⟨hz1, hz2⟩
    obtain ⟨c, hc, cn, hcn, hzc⟩ := Submodule.mem_sup.mp hz1
    obtain ⟨d, hd, dn, hdn, hzd⟩ := Submodule.mem_sup.mp hz2
    have hkey : c - d = dn - cn := by
      have h1 : c + cn = d + dn := by rw [hzc, hzd]
      rw [sub_eq_sub_iff_add_eq_add, h1]
      exact add_comm d dn
    have hcd : c - d = 0 := by
      have hmem : c - d ∈ (st.C ⊔ st.D) ⊓ Ssub a st.k := by
        refine ⟨sub_mem (Submodule.mem_sup_left hc) (Submodule.mem_sup_right hd), ?_⟩
        rw [hkey]
        exact sub_mem (hDnewS hdn) (hCnewS hcn)
      simpa using st.compl.disjoint.le_bot hmem
    have hcncn : dn - cn = 0 := by rw [← hkey, hcd]
    have hc0 : c = 0 := by
      have hmem : c ∈ st.C ⊓ st.D := ⟨hc, by rw [sub_eq_zero] at hcd; rw [hcd]; exact hd⟩
      simpa using st.disj.le_bot hmem
    have hcn0 : cn = 0 := by
      have hmem : cn ∈ Cnew ⊓ Dnew := ⟨hcn, by rw [sub_eq_zero] at hcncn; rw [← hcncn]; exact hdn⟩
      simpa using hCDdisj.le_bot hmem
    rw [← hzc, hc0, hcn0, add_zero]
    exact Submodule.zero_mem _
  refine ⟨⟨m, C', D', hdisj', hcompl'⟩, hmk, le_sup_left, le_sup_left, ?_, ?_, ?_⟩
  · exact sup_le_sup_left hCnewU _
  · exact sup_le_sup_left hDnewW _
  · change x ∈ C' ⊔ D'
    rw [← hxp, hHsum]
    refine Submodule.add_mem _ (Submodule.mem_sup_left hhmem) (Submodule.mem_sup_right ?_)
    rw [← hpw]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self u))
    · have hwZ : w ∈ Submodule.span ℚ ({u} : Set VV) ⊔ Z2 :=
        hWZ2 (Submodule.mem_span_singleton_self w)
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.mp hwZ
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_right hy1))
        (Submodule.mem_sup_right (Submodule.mem_sup_right hy2))

/-! ### Iterating the staircase -/

/-- The stage produced by one step. -/
noncomputable def eStageNext (a : Module.End ℚ VV) (ha : a ∈ R_174Sub) (st : EStage a) (x : VV) :
    EStage a :=
  (EStage.step a ha st x).choose

theorem eStageNext_spec (a : Module.End ℚ VV) (ha : a ∈ R_174Sub) (st : EStage a) (x : VV) :
    st.k < (eStageNext a ha st x).k ∧ st.C ≤ (eStageNext a ha st x).C ∧
      st.D ≤ (eStageNext a ha st x).D ∧
      (eStageNext a ha st x).C ≤ st.C ⊔ Submodule.map a (tail st.k) ∧
      (eStageNext a ha st x).D ≤ st.D ⊔ Submodule.map (1 - a) (tail st.k) ∧
      x ∈ (eStageNext a ha st x).C ⊔ (eStageNext a ha st x).D :=
  (EStage.step a ha st x).choose_spec

/-- The staircase for `a`. -/
noncomputable def eStageSeq (a : Module.End ℚ VV) (ha : a ∈ R_174Sub) : ℕ → EStage a
  | 0 => einitStage a
  | n + 1 => eStageNext a ha (eStageSeq a ha n) (Finsupp.single n 1)

/-- **The exchange idempotent, from an abstract staircase.** -/
theorem exists_exchange_idempotent_of_chain (a : Module.End ℚ VV) (ha : a ∈ R_174Sub)
    (st : ℕ → EStage a) (hk0 : (st 0).k = 0)
    (hk : ∀ n, (st n).k < (st (n + 1)).k)
    (hC : ∀ n, (st n).C ≤ (st (n + 1)).C)
    (hD : ∀ n, (st n).D ≤ (st (n + 1)).D)
    (hCt : ∀ n, (st (n + 1)).C ≤ (st n).C ⊔ Submodule.map a (tail (st n).k))
    (hDt : ∀ n, (st (n + 1)).D ≤ (st n).D ⊔ Submodule.map (1 - a) (tail (st n).k))
    (hx : ∀ n, (Finsupp.single n (1 : ℚ)) ∈ (st (n + 1)).C ⊔ (st (n + 1)).D) :
    ∃ e : Module.End ℚ VV, e ∈ R_174Sub ∧ e * e = e ∧
      (∃ r : Module.End ℚ VV, r ∈ R_174Sub ∧ e = a * r) ∧
      (∃ s : Module.End ℚ VV, s ∈ R_174Sub ∧ 1 - e = (1 - a) * s) := by
  classical
  set C : Submodule ℚ VV := ⨆ n, (st n).C with hCdef
  set D : Submodule ℚ VV := ⨆ n, (st n).D with hDdef
  have hCmono : Monotone fun n => (st n).C := monotone_nat_of_le_succ hC
  have hDmono : Monotone fun n => (st n).D := monotone_nat_of_le_succ hD
  have hkmono : Monotone fun n => (st n).k := monotone_nat_of_le_succ fun n => (hk n).le
  have hCle : ∀ n, (st n).C ≤ C := fun n => hCdef ▸ le_iSup (fun m => (st m).C) n
  have hDle : ∀ n, (st n).D ≤ D := fun n => hDdef ▸ le_iSup (fun m => (st m).D) n
  have hkge : ∀ n, n ≤ (st n).k := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ p ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hk p))
  have hCmem : ∀ z : VV, z ∈ C ↔ ∃ n, z ∈ (st n).C := fun z => by
    rw [hCdef]
    exact Submodule.mem_iSup_of_directed _ fun p q =>
      ⟨max p q, hCmono (le_max_left p q), hCmono (le_max_right p q)⟩
  have hDmem : ∀ z : VV, z ∈ D ↔ ∃ n, z ∈ (st n).D := fun z => by
    rw [hDdef]
    exact Submodule.mem_iSup_of_directed _ fun p q =>
      ⟨max p q, hDmono (le_max_left p q), hDmono (le_max_right p q)⟩
  have hdisj : Disjoint C D := by
    rw [disjoint_iff_inf_le]
    rintro z ⟨hz1, hz2⟩
    obtain ⟨p, hp⟩ := (hCmem z).mp hz1
    obtain ⟨q, hq⟩ := (hDmem z).mp hz2
    exact (st (max p q)).disj.le_bot
      ⟨hCmono (le_max_left p q) hp, hDmono (le_max_right p q) hq⟩
  have hcodisj : Codisjoint C D := by
    rw [codisjoint_iff, eq_top_iff]
    intro z _
    have hsingle : ∀ i : ℕ, Finsupp.single i (z i) ∈ C ⊔ D := by
      intro i
      rw [← Finsupp.smul_single_one i (z i)]
      exact Submodule.smul_mem _ _
        (sup_le (le_sup_of_le_left (hCle (i + 1))) (le_sup_of_le_right (hDle (i + 1))) (hx i))
    have hz : z = z.sum fun i c => Finsupp.single i c := (Finsupp.sum_single z).symm
    rw [hz, Finsupp.sum]
    exact Submodule.sum_mem _ fun i _ => hsingle i
  have hcompl : IsCompl C D := ⟨hdisj, hcodisj⟩
  set e : Module.End ℚ VV := Submodule.projection C D hcompl with hedef
  -- block locality
  have hCloc : ∀ n m, n ≤ m → (st m).C ≤ (st n).C ⊔ Submodule.map a (tail (st n).k) := by
    intro n m hnm
    induction m with
    | zero =>
      have hn : n = 0 := Nat.le_zero.mp hnm
      subst hn; exact le_sup_left
    | succ p ih =>
      rcases Nat.lt_or_ge n (p + 1) with h | h
      · have hnp : n ≤ p := Nat.lt_succ_iff.mp h
        exact le_trans (hCt p) (sup_le (ih hnp)
          (le_sup_of_le_right (Submodule.map_mono (tail_anti (hkmono hnp)))))
      · have hn : n = p + 1 := le_antisymm hnm h
        subst hn; exact le_sup_left
  have hDloc : ∀ n m, n ≤ m → (st m).D ≤ (st n).D ⊔ Submodule.map (1 - a) (tail (st n).k) := by
    intro n m hnm
    induction m with
    | zero =>
      have hn : n = 0 := Nat.le_zero.mp hnm
      subst hn; exact le_sup_left
    | succ p ih =>
      rcases Nat.lt_or_ge n (p + 1) with h | h
      · have hnp : n ≤ p := Nat.lt_succ_iff.mp h
        exact le_trans (hDt p) (sup_le (ih hnp)
          (le_sup_of_le_right (Submodule.map_mono (tail_anti (hkmono hnp)))))
      · have hn : n = p + 1 := le_antisymm hnm h
        subst hn; exact le_sup_left
  have hCsplit : ∀ n, C ≤ (st n).C ⊔ (C ⊓ Submodule.map a (tail (st n).k)) := by
    intro n
    rw [hCdef]
    refine iSup_le fun m => ?_
    rcases Nat.le_total m n with h | h
    · exact le_trans (hCmono h) le_sup_left
    · intro z hz
      obtain ⟨y, hy, t, ht, rfl⟩ := Submodule.mem_sup.mp (hCloc n m h hz)
      refine Submodule.add_mem_sup hy ⟨?_, ht⟩
      have hrw : t = y + t - y := by abel
      rw [hrw]
      exact sub_mem (hCle m hz) (hCle n hy)
  have hDsplit : ∀ n, D ≤ (st n).D ⊔ (D ⊓ Submodule.map (1 - a) (tail (st n).k)) := by
    intro n
    rw [hDdef]
    refine iSup_le fun m => ?_
    rcases Nat.le_total m n with h | h
    · exact le_trans (hDmono h) le_sup_left
    · intro z hz
      obtain ⟨y, hy, t, ht, rfl⟩ := Submodule.mem_sup.mp (hDloc n m h hz)
      refine Submodule.add_mem_sup hy ⟨?_, ht⟩
      have hrw : t = y + t - y := by abel
      rw [hrw]
      exact sub_mem (hDle m hz) (hDle n hy)
  -- the key claim
  have hkey : ∀ n, ∀ v ∈ tail (st n).k,
      e v ∈ Submodule.map a (tail (st n).k) ∧
        v - e v ∈ Submodule.map (1 - a) (tail (st n).k) := by
    intro n v hv
    have hvtop : v ∈ C ⊔ D := by rw [codisjoint_iff.mp hcodisj]; trivial
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp hvtop
    obtain ⟨cn, hcn, c2, hc2, rfl⟩ := Submodule.mem_sup.mp (hCsplit n hc)
    obtain ⟨dn, hdn, d2, hd2, rfl⟩ := Submodule.mem_sup.mp (hDsplit n hd)
    have hzero : cn + dn = 0 := by
      have hmem : cn + dn ∈ ((st n).C ⊔ (st n).D) ⊓ Ssub a (st n).k := by
        refine ⟨Submodule.add_mem_sup hcn hdn, ?_⟩
        have hrw : cn + dn = cn + c2 + (dn + d2) - c2 - d2 := by abel
        rw [hrw, Ssub_eq]
        exact sub_mem (sub_mem (tail_le_Ssub a (st n).k hv) (Submodule.mem_sup_left hc2.2))
          (Submodule.mem_sup_right hd2.2)
      simpa using (st n).compl.disjoint.le_bot hmem
    have hcn0 : cn = 0 := by
      have hmem : cn ∈ (st n).C ⊓ (st n).D := by
        refine ⟨hcn, ?_⟩
        have hrw : cn = -dn := by rw [eq_neg_iff_add_eq_zero]; exact hzero
        rw [hrw]
        exact neg_mem hdn
      simpa using (st n).disj.le_bot hmem
    have hdn0 : dn = 0 := by rw [hcn0, zero_add] at hzero; exact hzero
    have hev : e (cn + c2 + (dn + d2)) = c2 := by
      rw [hcn0, hdn0, zero_add, zero_add, hedef, map_add,
        Submodule.projection_apply_of_mem_left hcompl hc2.1,
        Submodule.projection_apply_of_mem_right hcompl hd2.1, add_zero]
    refine ⟨by rw [hev]; exact hc2.2, ?_⟩
    rw [hev, hcn0, hdn0, zero_add, zero_add]
    have hrw : c2 + d2 - c2 = d2 := by abel
    rw [hrw]
    exact hd2.2
  -- `e` is row-and-column finite
  have hemem : e ∈ R_174Sub := by
    refine mem_R_174Sub_of_tail fun k => ?_
    obtain ⟨m', hm'⟩ := exists_tail_map ha k
    refine ⟨(st m').k, fun v hv => ?_⟩
    obtain ⟨y, hy, hey⟩ := (hkey m' v hv).1
    rw [← hey]
    exact hm' y (tail_anti (hkge m') hy)
  refine ⟨e, hemem, Submodule.isIdempotentElem_projection hcompl, ?_, ?_⟩
  · -- `e = a * r`
    refine exists_factor e a ?_ ?_
    · intro i
      have h0 : (Finsupp.single i (1 : ℚ)) ∈ tail (st 0).k := by
        rw [hk0, tail_zero]; trivial
      obtain ⟨y, -, hy⟩ := (hkey 0 _ h0).1
      exact ⟨y, hy.symm⟩
    · intro k
      refine ⟨(st k).k, fun i hi => ?_⟩
      have hmem : (Finsupp.single i (1 : ℚ)) ∈ tail (st k).k :=
        mem_tail.mpr fun j hj => Finsupp.single_eq_of_ne (by omega)
      obtain ⟨y, hy, hey⟩ := (hkey k _ hmem).1
      exact ⟨y, tail_anti (hkge k) hy, hey.symm⟩
  · -- `1 - e = (1 - a) * s`
    refine exists_factor (1 - e) (1 - a) ?_ ?_
    · intro i
      have h0 : (Finsupp.single i (1 : ℚ)) ∈ tail (st 0).k := by
        rw [hk0, tail_zero]; trivial
      obtain ⟨y, -, hy⟩ := (hkey 0 _ h0).2
      exact ⟨y, by rw [LinearMap.sub_apply, one_apply_eq_self]; exact hy.symm⟩
    · intro k
      refine ⟨(st k).k, fun i hi => ?_⟩
      have hmem : (Finsupp.single i (1 : ℚ)) ∈ tail (st k).k :=
        mem_tail.mpr fun j hj => Finsupp.single_eq_of_ne (by omega)
      obtain ⟨y, hy, hey⟩ := (hkey k _ hmem).2
      exact ⟨y, tail_anti (hkge k) hy,
        by rw [LinearMap.sub_apply, one_apply_eq_self]; exact hey.symm⟩

/-- **O'Meara's Theorem 1 for `RCFM_ω(ℚ)`**: every `a` admits an idempotent `e ∈ a·RCFM` with
`1 - e ∈ (1-a)·RCFM`. -/
theorem exists_exchange_idempotent (a : Module.End ℚ VV) (ha : a ∈ R_174Sub) :
    ∃ e : Module.End ℚ VV, e ∈ R_174Sub ∧ e * e = e ∧
      (∃ r : Module.End ℚ VV, r ∈ R_174Sub ∧ e = a * r) ∧
      (∃ s : Module.End ℚ VV, s ∈ R_174Sub ∧ 1 - e = (1 - a) * s) := by
  refine exists_exchange_idempotent_of_chain a ha (eStageSeq a ha) rfl (fun n => ?_) (fun n => ?_)
    (fun n => ?_) (fun n => ?_) (fun n => ?_) (fun n => ?_)
  · exact (eStageNext_spec a ha (eStageSeq a ha n) (Finsupp.single n 1)).1
  · exact (eStageNext_spec a ha (eStageSeq a ha n) (Finsupp.single n 1)).2.1
  · exact (eStageNext_spec a ha (eStageSeq a ha n) (Finsupp.single n 1)).2.2.1
  · exact (eStageNext_spec a ha (eStageSeq a ha n) (Finsupp.single n 1)).2.2.2.1
  · exact (eStageNext_spec a ha (eStageSeq a ha n) (Finsupp.single n 1)).2.2.2.2.1
  · exact (eStageNext_spec a ha (eStageSeq a ha n) (Finsupp.single n 1)).2.2.2.2.2

end R_174

end DartLean
