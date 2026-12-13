module

public import DartLean.Slop.RingTheorems.T_102109.Cuts
public import DartLean.Slop.RingTheorems.T_102109.DenseCutAlgebra
public import DartLean.Slop.RingTheorems.T_102109.ScalarIndex

@[expose] public section

/-! # Dense valuation layers and the scalar-index bound

Uniform scalar division along a filter, the least idempotent ideal with small
positive values, and the initial valuation layers of a dense rank-one cut. The
bounded width of those layers forces the low same-value residue ratios to be
algebraic, and the scalar-index bound extends from a high cut to the whole
truncation.
-/

-- (merged from DartLean/Slop/RingTheorems/T_102109/SmallScalarDivision.lean)

section

/-! # Uniform scalar division along a filter

Let an ideal `P` generate a linearly compact module. Suppose the scalars
under consideration eventually avoid every ideal that fails to contain
`P`. Each finite set in the module then lies in the image of multiplication
by every sufficiently late scalar. The proof uses the omission-product
argument for radical AB5* modules, with eventual avoidance in place of
the finite-index criterion.
-/

namespace DartLean.CompactCatenary.SmallScalarDivision

open Filter

universe u v

variable {B : Type u} [CommRing B] {M : Type v} [AddCommGroup M] [Module B M]

private abbrev scalar (t : B) : M →ₗ[B] M := LinearMap.lsmul B M t

private def good (F : Filter B) : Submodule B M where
  carrier := {x | ∀ᶠ t in F, x ∈ (scalar t).range}
  zero_mem' := Eventually.of_forall fun _ => zero_mem _
  add_mem' hx hy := (hx.and hy).mono fun _ ht => add_mem ht.1 ht.2
  smul_mem' r _ hx := hx.mono fun _ ht => Submodule.smul_mem _ r ht

private def Active (D : Submodule B M) (r : B) : Prop :=
  ¬ (scalar r).range ≤ D

private theorem eventually_active (P : Ideal B)
    (hPM : P • (⊤ : Submodule B M) = ⊤)
    (F : Filter B) (hF : ∀ I : Ideal B, ¬ P ≤ I → ∀ᶠ t in F, t ∉ I)
    {D : Submodule B M} {r : B} (hr : Active D r) :
    ∀ᶠ t in F, Active D (t * r) := by
  let f := D.mkQ.comp (scalar (M := M) r)
  have htop : (⊤ : Submodule B M).map f.rangeRestrict = ⊤ :=
    (Submodule.map_top _).trans (LinearMap.range_eq_top.mpr f.surjective_rangeRestrict)
  have hgen : P • (⊤ : Submodule B f.range) = ⊤ := by
    rw [← htop, ← Submodule.map_smul'', hPM]
  have hAnn : ¬ P ≤ Module.annihilator B f.range := by
    intro h
    have hz : P • (⊤ : Submodule B f.range) = ⊥ :=
      Submodule.le_annihilator_iff.mp
        (by simpa only [Submodule.annihilator_top] using h)
    apply hr
    rintro _ ⟨x, rfl⟩
    have hmem : f.rangeRestrict x ∈ (⊥ : Submodule B f.range) :=
      hgen.symm.trans hz ▸ Submodule.mem_top
    have he := congrArg Subtype.val ((Submodule.mem_bot B).mp hmem)
    exact (Submodule.Quotient.mk_eq_zero D).mp he
  refine (hF _ hAnn).mono fun t ht h => ht ?_
  rw [Module.mem_annihilator]
  rintro ⟨y, x, rfl⟩
  apply Subtype.ext
  change t • f x = 0
  rw [← map_smul]
  change D.mkQ (r • t • x) = 0
  rw [smul_smul, mul_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact h ⟨x, rfl⟩

private theorem exists_maximal_avoiding (K : Submodule B M) {x : M} (hx : x ∉ K) :
    ∃ W : Submodule B M, K ≤ W ∧ x ∉ W ∧
      ∀ V : Submodule B M, W < V → x ∈ V := by
  obtain ⟨W, _, hW⟩ := zorn_le_nonempty₀ {W : Submodule B M | K ≤ W ∧ x ∉ W}
    (fun c hcS hc y hy => by
      refine ⟨sSup c, ⟨(hcS hy).1.trans (le_sSup hy), fun hm => ?_⟩, fun z hz => le_sSup hz⟩
      obtain ⟨w, hw, hxw⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hc.directedOn).mp hm
      exact (hcS hw).2 hxw) K ⟨le_rfl, hx⟩
  exact ⟨W, hW.1.1, hW.1.2, fun V hWV => by
    by_contra hxV
    exact hWV.not_ge (hW.2 ⟨hW.1.1.trans hWV.le, hxV⟩ hWV.le)⟩

private structure Stage (G : Submodule B M) (n : ℕ) where
  x : ℕ → M
  W : ℕ → Submodule B M
  q : B
  sep : ℕ → B
  productive : Active G q
  kills_old : ∀ i < n, (scalar q).range ≤ W i
  detects : ∀ i < n, Active (W i) (sep i)
  separates : ∀ i < n, ∀ j < n, i ≠ j → (scalar (sep i)).range ≤ W j
  excludes : ∀ i < n, x i ∉ W i
  maximal : ∀ i < n, ∀ V, W i < V → x i ∈ V

private theorem scalar_range_le (t r : B) : (scalar (M := M) (t * r)).range ≤ (scalar r).range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨t • x, by change r • t • x = (t * r) • x; rw [smul_smul, mul_comm]⟩

private theorem next_stage (F : Filter B) (P : Ideal B)
    (hPM : P • (⊤ : Submodule B M) = ⊤)
    (hF : ∀ I : Ideal B, ¬ P ≤ I → ∀ᶠ t in F, t ∉ I)
    {n : ℕ} (X : Stage (good (M := M) F) n) :
    ∃ Y : Stage (good (M := M) F) (n + 1), ∀ i < n, Y.x i = X.x i ∧ Y.W i = X.W i := by
  classical
  obtain ⟨x, hxq, hxB⟩ := not_le_iff_exists_mem_notMem.mp X.productive
  have hsep : ∀ᶠ t in F, ∀ i : Fin n, Active (X.W i) (t * X.sep i) :=
    eventually_all.mpr fun i => eventually_active P hPM F hF (X.detects i i.isLt)
  have hboth := (eventually_active P hPM F hF X.productive).and hsep
  have hxB' : ¬ ∀ᶠ t in F, x ∈ (scalar t).range := hxB
  obtain ⟨t, ⟨htq, htsep⟩, hxt⟩ : ∃ t,
      (Active (good (M := M) F) (t * X.q) ∧ ∀ i : Fin n, Active (X.W i) (t * X.sep i)) ∧
      x ∉ (scalar t).range := by
    by_contra! h
    exact hxB' (hboth.mono h)
  obtain ⟨W, hW, hxW, hmax⟩ := exists_maximal_avoiding ((scalar t).range) hxt
  let Y : Stage (good (M := M) F) (n + 1) :=
    { x := Function.update X.x n x
      W := Function.update X.W n W
      q := t * X.q
      sep := fun i => if i = n then X.q else t * X.sep i
      productive := htq
      kills_old := fun i hi => by
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hi'
        · rw [Function.update_self, mul_comm]
          exact (scalar_range_le _ _).trans hW
        · rw [Function.update_of_ne (Nat.ne_of_lt hi')]
          exact (scalar_range_le _ _).trans (X.kills_old i hi')
      detects := fun i hi => by
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hi'
        · simpa using show Active W X.q from fun h => hxW (h hxq)
        · simpa [Nat.ne_of_lt hi'] using htsep ⟨i, hi'⟩
      separates := fun i hi j hj hij => by
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with he | hi'
        · subst i
          have hj' : j < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hij.symm
          simpa [Nat.ne_of_lt hj'] using X.kills_old j hj'
        · simp only [Nat.ne_of_lt hi', ite_false]
          rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | hj'
          · rw [Function.update_self, mul_comm]
            exact (scalar_range_le _ _).trans hW
          · rw [Function.update_of_ne (Nat.ne_of_lt hj')]
            exact (scalar_range_le _ _).trans (X.separates i hi' j hj' hij)
      excludes := fun i hi => by
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hi'
        · simpa using hxW
        · simpa [Nat.ne_of_lt hi'] using X.excludes i hi'
      maximal := fun i hi => by
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hi'
        · simpa using hmax
        · simpa [Nat.ne_of_lt hi'] using X.maximal i hi' }
  exact ⟨Y, fun i hi => ⟨Function.update_of_ne (Nat.ne_of_lt hi) _ _,
    Function.update_of_ne (Nat.ne_of_lt hi) _ _⟩⟩

private theorem not_exists_separating_family [IsLocalRing B] (h : IsLinearlyCompact B M)
    (W : ℕ → Submodule B M) (u : ℕ → M) (hu : ∀ i, u i ∉ W i)
    (hs : ∀ i j, i ≠ j → u i ∈ W j) : False := by
  let K := ⨅ i, W i
  let N (i : ℕ) : Submodule B (M ⧸ K) := B ∙ K.mkQ (u i)
  have hm : {m : Ideal B | m.IsMaximal}.Finite := by
    suffices {m : Ideal B | m.IsMaximal} = {IsLocalRing.maximalIdeal B} from
      this.symm ▸ Set.finite_singleton _
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨IsLocalRing.eq_maximalIdeal, fun he => he ▸ IsLocalRing.maximalIdeal.isMaximal B⟩
  apply AB5Ring.not_iSupIndep
    (h.of_surjective K.mkQ K.mkQ_surjective).isAB5Star hm N
  · intro i he
    apply hu i
    exact (iInf_le W i) ((Submodule.Quotient.mk_eq_zero K).mp
      (Submodule.span_singleton_eq_bot.mp he))
  · intro i
    rw [Submodule.disjoint_def]
    intro z hzi hzne
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hzi
    change r • K.mkQ (u i) = 0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    apply (Submodule.mem_iInf _).mpr
    intro j
    by_cases hij : i = j
    · subst j
      have hle : (⨆ j, ⨆ (_ : j ≠ i), N j) ≤ (W i).map K.mkQ :=
        iSup₂_le fun j hj => (Submodule.span_singleton_le_iff_mem _ _).mpr
          (Submodule.mem_map_of_mem (hs _ _ hj))
      have h := hle hzne
      rw [← map_smul, Submodule.mem_map] at h
      obtain ⟨w, hw, he⟩ := h
      have hsub : r • u i - w ∈ K := (Submodule.Quotient.mk_eq_zero K).mp (by
        change K.mkQ (r • u i - w) = 0
        rw [map_sub, he, sub_self])
      simpa using (W i).add_mem (iInf_le W i hsub) hw
    · exact (W j).smul_mem _ (hs _ _ hij)

private theorem good_eq_top [IsLocalRing B] (h : IsLinearlyCompact B M)
    (F : Filter B) (P : Ideal B) (hPM : P • (⊤ : Submodule B M) = ⊤)
    (hF : ∀ I : Ideal B, ¬ P ≤ I → ∀ᶠ t in F, t ∉ I) : good (M := M) F = ⊤ := by
  classical
  by_contra hbad
  let nxt {n : ℕ} (X : Stage (good (M := M) F) n) := (next_stage F P hPM hF X).choose
  let X (n : ℕ) : Stage (good (M := M) F) n := Nat.rec
    ⟨fun _ => 0, fun _ => ⊥, 1, 0, fun ht => hbad (top_le_iff.mp (fun y _ =>
      ht ⟨y, show (1 : B) • y = y from one_smul _ _⟩)), fun i hi => (Nat.not_lt_zero i hi).elim,
      fun i hi => (Nat.not_lt_zero i hi).elim, fun i hi => (Nat.not_lt_zero i hi).elim,
      fun i hi => (Nat.not_lt_zero i hi).elim, fun i hi => (Nat.not_lt_zero i hi).elim⟩
    (fun _ x => nxt x) n
  let x (i : ℕ) := (X (i + 1)).x i
  let W (i : ℕ) := (X (i + 1)).W i
  have stable (i n : ℕ) (hi : i < n) : (X n).x i = x i ∧ (X n).W i = W i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_iff.mpr hi)
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have hlt : i < i + 1 + k := by omega
      obtain ⟨hx, hW⟩ := (next_stage F P hPM hF (X (i + 1 + k))).choose_spec i hlt
      exact ⟨hx.trans (ih hlt).1, hW.trans (ih hlt).2⟩
  have hloc (i : ℕ) (S : Finset ℕ) (hiS : i ∉ S) : x i ∈ W i ⊔ ⨅ j ∈ S, W j := by
    let n := max (i + 1) (S.sup id + 1)
    have hi : i < n := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hne := (X n).detects i hi
    have hs : (scalar ((X n).sep i)).range ≤ ⨅ j ∈ S, W j := by
      refine le_iInf₂ fun j hj => ?_
      have hj' : j < n := lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
        (le_max_right _ _)
      rw [← (stable j n hj').2]
      exact (X n).separates i hi j hj' (ne_of_mem_of_not_mem hj hiS).symm
    rw [← (stable i n hi).1, ← (stable i n hi).2]
    exact (X n).maximal i hi _ (lt_of_le_of_ne le_sup_left (fun he => hne (hs.trans (he ▸ le_sup_right))))
  have hu (i : ℕ) : ∃ u : M, (∀ j, i ≠ j → u ∈ W j) ∧ x i - u ∈ W i := by
    let c (j : ℕ) := if j = i then x i else 0
    have hfin (S : Finset ℕ) : ∃ z, ∀ j ∈ S, z - c j ∈ W j := by
      obtain ⟨v, hv, u, hu, he⟩ := Submodule.mem_sup.mp (hloc i (S.erase i) (by simp))
      refine ⟨u, fun j hj => ?_⟩
      by_cases hj' : j = i
      · subst j
        simpa [c, ← he] using (W i).neg_mem hv
      · have hle : (⨅ j ∈ S.erase i, W j) ≤ W j := iInf₂_le j (Finset.mem_erase.mpr ⟨hj', hj⟩)
        have : u ∈ W j := hle hu
        simpa [c, hj'] using this
    obtain ⟨u, hu⟩ := h.system W c hfin
    exact ⟨u, fun j hj => by simpa [c, hj.symm] using hu j, by
      simpa [c, neg_sub] using (W i).neg_mem (hu i)⟩
  choose u huj hux using hu
  refine not_exists_separating_family h W u (fun i hui => ?_) huj
  apply (X (i + 1)).excludes i (Nat.lt_succ_self i)
  simpa [x, W] using (W i).add_mem (hux i) hui

/-- Each finite family is divisible by every sufficiently late scalar of a
filter that eventually avoids the annihilators of nonzero images. -/
theorem eventually_dvd_finset [IsLocalRing B] (h : IsLinearlyCompact B M)
    (F : Filter B) (P : Ideal B) (hPM : P • (⊤ : Submodule B M) = ⊤)
    (hF : ∀ I : Ideal B, ¬ P ≤ I → ∀ᶠ t in F, t ∉ I) (S : Finset M) :
    ∀ᶠ t in F, ∀ x ∈ S, ∃ y : M, t • y = x := by
  have hG := good_eq_top h F P hPM hF
  have he (x : M) : ∀ᶠ t in F, ∃ y : M, t • y = x :=
    show x ∈ good F from hG ▸ Submodule.mem_top
  exact (eventually_all.mpr (fun x : S => he x.val)).mono fun _ ht x hx => ht ⟨x, hx⟩

end DartLean.CompactCatenary.SmallScalarDivision

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/DenseCutIdeal.lean)

section

/-! # The least ideal with small positive values

A positive truncation is zero-dimensional because powers of every nonunit
eventually reach the cutoff. The smallest idempotent ideal whose positive
values approach zero exists by stabilization of downward-directed
idempotent ideals. Powers and products preserve the small-value condition.
-/

namespace DartLean.CompactCatenary.ValuationCuts.RealValuation

open IsLocalRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] (w : RealValuation R)

theorem isLocalRing_truncation {s : ℝ} (hs : 0 < s) : IsLocalRing (R ⧸ w.cut s) :=
  (J2LC.isLocalRing_quotient (w.cut_le_maximalIdeal hs)).1

theorem dimensionLEZero_truncation {s : ℝ} (hs : 0 < s) [IsLocalRing (R ⧸ w.cut s)] :
    Ring.KrullDimLE 0 (R ⧸ w.cut s) := by
  refine (Ring.krullDimLE_zero_iff).mpr fun Q hQ => ?_
  have hle : maximalIdeal (R ⧸ w.cut s) ≤ Q := by
    intro x hx
    by_cases h0 : x = 0
    · simp [h0]
    have hp := (w.truncValue_pos_iff_mem_maximal hs h0).mpr hx
    obtain ⟨n, hn⟩ := exists_nat_ge (s / w.truncValue s x)
    apply hQ.mem_of_pow_mem n
    suffices x ^ n = 0 by rw [this]; exact Q.zero_mem
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha0 : a ≠ 0 := fun h => h0 (by simp [h])
    rw [w.truncValue_mk h0] at hp hn
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem_cut, w.value_pow ha0]
    exact Or.inr ((div_le_iff₀ hp).mp hn)
  have he : Q = maximalIdeal (R ⧸ w.cut s) :=
    (IsLocalRing.le_maximalIdeal hQ.ne_top).antisymm hle
  exact he.symm ▸ maximalIdeal.isMaximal _

theorem hasSmallValues_maximal {s : ℝ} (hs : 0 < s) [IsLocalRing (R ⧸ w.cut s)]
    (hDense : w.Dense) : w.HasSmallValues s (maximalIdeal (R ⧸ w.cut s)) := by
  intro ε hε
  obtain ⟨a, ha0, hap, hav⟩ := hDense (min ε s) (lt_min hε hs)
  let x := Ideal.Quotient.mk (w.cut s) a
  have hx0 : x ≠ 0 := fun h => (hav.trans_le (min_le_right _ _)).not_ge
    ((w.mem_cut.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)).resolve_left ha0)
  have hxv := w.truncValue_mk hx0
  have hxp : 0 < w.truncValue s x := hxv.symm ▸ hap
  exact ⟨x, (w.truncValue_pos_iff_mem_maximal hs hx0).mp hxp, hx0, hxp,
    hxv.symm ▸ hav.trans_le (min_le_left _ _)⟩

theorem hasSmallValues_pow {s : ℝ} (hs : 0 < s) {I : Ideal (R ⧸ w.cut s)}
    (hI : w.HasSmallValues s I) {n : ℕ} (hn : 0 < n) :
    w.HasSmallValues s (I ^ n) := by
  intro ε hε
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨x, hxI, hx0, hxp, hxv⟩ :=
    hI (min ε s / n) (div_pos (lt_min hε hs) hnR)
  have hxlt : n * w.truncValue s x < min ε s := by
    have := (lt_div_iff₀ hnR).mp hxv
    rwa [mul_comm] at this
  obtain ⟨hpow, hval⟩ := w.truncValue_pow_of_lt hx0 n (hxlt.trans_le (min_le_right _ _))
  exact ⟨x ^ n, Ideal.pow_mem_pow hxI _, hpow, hval.symm ▸ mul_pos hnR hxp,
    hval.symm ▸ hxlt.trans_le (min_le_left _ _)⟩

theorem hasSmallValues_mul {s : ℝ} (hs : 0 < s) {I J : Ideal (R ⧸ w.cut s)}
    (hI : w.HasSmallValues s I) (hJ : w.HasSmallValues s J) : w.HasSmallValues s (I * J) := by
  intro ε hε
  have hmin : 0 < min ε s / 2 := div_pos (lt_min hε hs) (by norm_num)
  obtain ⟨x, hxI, hx0, hxp, hxv⟩ := hI _ hmin
  obtain ⟨y, hyJ, hy0, hyp, hyv⟩ := hJ _ hmin
  have hlt : w.truncValue s x + w.truncValue s y < min ε s := by linarith
  have hprod := w.trunc_mul_ne_zero_of_add_lt hx0 hy0 (hlt.trans_le (min_le_right _ _))
  have hval := w.truncValue_mul_of_ne_zero hprod
  exact ⟨x * y, Ideal.mul_mem_mul hxI hyJ, hprod, hval.symm ▸ add_pos hxp hyp,
    hval.symm ▸ hlt.trans_le (min_le_left _ _)⟩

/-- In a dense, linearly compact positive truncation there is a least ideal
whose nonzero positive values approach zero, and this ideal is idempotent. -/
theorem exists_least_hasSmallValues {s : ℝ} (hs : 0 < s) (hDense : w.Dense)
    [IsLocalRing (R ⧸ w.cut s)]
    (hB : IsLinearlyCompact (R ⧸ w.cut s) (R ⧸ w.cut s)) :
    ∃ P : Ideal (R ⧸ w.cut s), P * P = P ∧ w.HasSmallValues s P ∧
      ∀ I, w.HasSmallValues s I → P ≤ I := by
  let B := R ⧸ w.cut s
  let : Ring.KrullDimLE 0 B := w.dimensionLEZero_truncation hs
  let C := {I : Ideal B // I * I = I ∧ w.HasSmallValues s I}
  let F (i : C) := i.val
  have hdir : Directed (· ≥ ·) F := by
    intro i j
    let k : C := ⟨i.val * j.val, by
      rw [mul_mul_mul_comm, i.property.1, j.property.1],
      w.hasSmallValues_mul hs i.property.2 j.property.2⟩
    exact ⟨k, Ideal.mul_le_left, Ideal.mul_le_right⟩
  have hpow (I : Ideal B) (hI : w.HasSmallValues s I) :
      ∃ (i : C), F i ≤ I := by
    obtain ⟨n, hn, hmul⟩ := DenseCutAlgebra.exists_pos_pow_mul_self hB I
    refine ⟨⟨I ^ n, hmul, w.hasSmallValues_pow hs hI hn⟩, ?_⟩
    exact Ideal.pow_le_self hn.ne'
  obtain ⟨i, hi⟩ := hpow (maximalIdeal B) (w.hasSmallValues_maximal hs hDense)
  let : Nonempty C := ⟨i⟩
  obtain ⟨j, hj⟩ :=
    DenseCutAlgebra.exists_eq_iInf_of_mul_self hB F hdir (fun i => i.property.1)
  refine ⟨F j, j.property.1, j.property.2, fun I hI => ?_⟩
  obtain ⟨i, hi⟩ := hpow I hI
  exact (hj.le.trans (iInf_le F i)).trans hi

end DartLean.CompactCatenary.ValuationCuts.RealValuation

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/DenseShifts.lean)

section

/-! # Uniform small division and upper shifts in valuation cuts

The least ideal with small positive values makes every ideal missing it
avoid all sufficiently small nonzero scalars. Uniform scalar division
therefore applies to its generated submodules. Directed finite containment
bounds the high cuts of its product with an arbitrary ideal by a single
finitely generated submodule. Lower continuity then identifies the high
cuts of the original ideal with those of the product.
-/

namespace DartLean.CompactCatenary.ValuationCuts.RealValuation

open Filter

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] (w : RealValuation R)

private def smallScalarFilter (s : ℝ) : Filter (R ⧸ w.cut s) where
  sets := {U | ∃ ε : ℝ, 0 < ε ∧ ∀ t, t ≠ 0 → 0 < w.truncValue s t →
    w.truncValue s t < ε → t ∈ U}
  univ_sets := ⟨1, zero_lt_one, fun _ _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro U V ⟨ε, hε, hU⟩ hUV
    exact ⟨ε, hε, fun t ht htv hlt => hUV (hU t ht htv hlt)⟩
  inter_sets := by
    rintro U V ⟨ε, hε, hU⟩ ⟨δ, hδ, hV⟩
    exact ⟨min ε δ, lt_min hε hδ, fun t ht htv hlt =>
      ⟨hU t ht htv (hlt.trans_le (min_le_left _ _)),
        hV t ht htv (hlt.trans_le (min_le_right _ _))⟩⟩

theorem exists_uniform_division {s : ℝ} [IsLocalRing (R ⧸ w.cut s)]
    (P : Ideal (R ⧸ w.cut s))
    (hmin : ∀ I, w.HasSmallValues s I → P ≤ I)
    {M : Type*} [AddCommGroup M] [Module (R ⧸ w.cut s) M]
    (hM : IsLinearlyCompact (R ⧸ w.cut s) M)
    (hPM : P • (⊤ : Submodule (R ⧸ w.cut s) M) = ⊤) (S : Finset M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : R ⧸ w.cut s, t ≠ 0 →
      0 < w.truncValue s t → w.truncValue s t < ε → ∀ x ∈ S, ∃ y : M, t • y = x := by
  apply SmallScalarDivision.eventually_dvd_finset hM (w.smallScalarFilter s) P hPM _ S
  intro I hI
  have hn : ¬ w.HasSmallValues s I := fun h => hI (hmin I h)
  rw [HasSmallValues] at hn
  push Not at hn
  obtain ⟨ε, hε, hI⟩ := hn
  exact ⟨ε, hε, fun t ht hpos hlt hmem => hlt.not_ge (hI t hmem ht hpos)⟩

private abbrev Below (s : ℝ) := {β : ℝ // 0 < β ∧ β < s}

private theorem truncCut_directed (s : ℝ) :
    Directed (· ≥ ·) (fun β : Below s => w.truncCut s β) := by
  intro a b
  let c : Below s := ⟨max a b, a.property.1.trans_le (le_max_left _ _),
    max_lt a.property.2 b.property.2⟩
  exact ⟨c, w.truncCut_antitone s (le_max_left _ _), w.truncCut_antitone s (le_max_right _ _)⟩

private theorem iInf_truncCut_eq_bot {s : ℝ} (hs : 0 < s) :
    (⨅ β : Below s, w.truncCut s β) = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  by_contra hx0
  have hx0' : x ≠ 0 := fun h => hx0 (Ideal.mem_bot.mpr h)
  have hlt := w.truncValue_lt hx0'
  have hn := w.truncValue_nonneg hs.le x
  let β : Below s := ⟨(w.truncValue s x + s) / 2, by linarith, by linarith⟩
  have hm : x ∈ w.truncCut s β := (Submodule.mem_iInf _).mp hx β
  have hval := ((w.mem_truncCut).mp hm).resolve_left hx0'
  change (w.truncValue s x + s) / 2 ≤ w.truncValue s x at hval
  linarith

/-- Above a threshold depending on the ideal, every sufficiently small
positive scalar shifts the cut on that ideal by its own value. -/
theorem exists_upper_shift {s : ℝ} (hs : 0 < s) [IsLocalRing (R ⧸ w.cut s)]
    (hB : IsLinearlyCompact (R ⧸ w.cut s) (R ⧸ w.cut s))
    (P : Ideal (R ⧸ w.cut s)) (hid : P * P = P) (hsmall : w.HasSmallValues s P)
    (hmin : ∀ I, w.HasSmallValues s I → P ≤ I) (A : Ideal (R ⧸ w.cut s)) :
    ∃ γ ε : ℝ, 0 < γ ∧ γ < s ∧ 0 < ε ∧
      ∀ {β : ℝ}, γ ≤ β → β < s → ∀ {t : R ⧸ w.cut s},
      0 < w.truncValue s t → w.truncValue s t < ε →
      ∀ x ∈ A, x ∈ w.truncCut s β ↔
        ∃ y ∈ A, y ∈ w.truncCut s (β - w.truncValue s t) ∧ t * y = x := by
  classical
  let B := R ⧸ w.cut s
  let J : Ideal B := P * A
  let K (β : Below s) := w.truncCut s β
  let : Nonempty (Below s) := ⟨⟨s / 2, by linarith, by linarith⟩⟩
  have hdir : Directed (· ≥ ·) K := w.truncCut_directed s
  have hinf : (⨅ β, K β) = ⊥ := w.iInf_truncCut_eq_bot hs
  obtain ⟨γ, G, hG, hGle, hJG⟩ :=
    AtomicCompactDomain.exists_fg_inf_le hB.isAB5Star K hdir hinf J
  obtain ⟨S, hS⟩ := hG
  have hmemJ (a : S) : (a : B) ∈ J := hGle (hS ▸ Ideal.subset_span a.property)
  let SJ : Finset J := S.attach.image fun a => (⟨a.val, hmemJ a⟩ : J)
  have hPJ : P • (⊤ : Submodule B J) = ⊤ := by
    apply Submodule.map_injective_of_injective (Submodule.subtype_injective J)
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, Ideal.smul_eq_mul]
    change P * (P * A) = P * A
    rw [← mul_assoc, hid]
  obtain ⟨ε, hε, hdiv⟩ := w.exists_uniform_division P hmin (hB.of_le J) hPJ SJ
  have hcut_div (t : B) (ht : t ≠ 0) (htp : 0 < w.truncValue s t)
      (htε : w.truncValue s t < ε) (x : B) (hxJ : x ∈ J) (hxK : x ∈ K γ) :
      ∃ y ∈ J, t * y = x := by
    let m : B →ₗ[B] B := LinearMap.lsmul B B t
    have hGm : G ≤ Submodule.map m J := by
      rw [← hS]
      refine Ideal.span_le.mpr fun a ha => ?_
      let aJ : J := ⟨a, hmemJ ⟨a, ha⟩⟩
      have haJ : aJ ∈ SJ := Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩
      obtain ⟨y, hy⟩ := hdiv t ht htp htε aJ haJ
      exact Submodule.mem_map.mpr ⟨y, y.property, congrArg Subtype.val hy⟩
    exact Submodule.mem_map.mp (hGm (hJG ⟨hxJ, hxK⟩))
  have hAtoJ (x : B) (hxA : x ∈ A) (hxK : x ∈ K γ) : x ∈ J := by
    apply AtomicCompactDomain.mem_of_forall_mem_sup hB.isAB5Star K hdir hinf J
    intro b
    obtain ⟨t, htP, ht0, htp, hlt⟩ :=
      hsmall (min ε (s - b)) (lt_min hε (sub_pos.mpr b.property.2))
    have htxJ : t * x ∈ J := Ideal.mul_mem_mul htP hxA
    have htxK : t * x ∈ K γ := Ideal.mul_mem_left _ _ hxK
    obtain ⟨z, hzJ, hz⟩ :=
      hcut_div t ht0 htp (hlt.trans_le (min_le_left _ _)) (t * x) htxJ htxK
    have hprod : t * (x - z) = 0 := by rw [mul_sub, hz, sub_self]
    have hmem : x - z ∈ K b := by
      change x - z ∈ w.truncCut s b
      rw [mem_truncCut]
      by_cases h0 : x - z = 0
      · exact Or.inl h0
      · have hb := w.truncValue_add_le_of_mul_eq_zero ht0 h0 hprod
        have hlt' := hlt.trans_le (min_le_right _ _)
        exact Or.inr (by linarith)
    exact Submodule.mem_sup.mpr ⟨z, hzJ, x - z, hmem, by ring⟩
  refine ⟨γ.val, min ε s, γ.property.1, γ.property.2, lt_min hε hs, ?_⟩
  intro β hβ _ t htp ht x hxA
  have ht0 : t ≠ 0 := fun ht0 => (ht.trans_le (min_le_right _ _)).ne (by simp [ht0])
  constructor
  · intro hxK
    by_cases hx0 : x = 0
    · exact ⟨0, zero_mem _, zero_mem _, by simp [hx0]⟩
    have hxKγ : x ∈ K γ := w.truncCut_antitone s hβ hxK
    obtain ⟨y, hy, he⟩ := hcut_div t ht0 htp (ht.trans_le (min_le_left _ _)) x
      (hAtoJ x hxA hxKγ) hxKγ
    refine ⟨y, Ideal.mul_le_right hy, ?_, he⟩
    have hprod : t * y ≠ 0 := he ▸ hx0
    have hsum := w.truncValue_mul_of_ne_zero hprod
    rw [he] at hsum
    have h := (w.mem_truncCut.mp hxK).resolve_left hx0
    exact w.mem_truncCut.mpr (Or.inr (by linarith))
  · rintro ⟨y, _, hy, rfl⟩
    rw [mem_truncCut]
    by_cases hprod : t * y = 0
    · exact Or.inl hprod
    · have hsum := w.truncValue_mul_of_ne_zero hprod
      have h := (w.mem_truncCut.mp hy).resolve_left (right_ne_zero_of_mul hprod)
      exact Or.inr (by linarith)

end DartLean.CompactCatenary.ValuationCuts.RealValuation

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/LowLayers.lean)

section

/-! # Finite and uniformly bounded initial valuation layers

Each valuation layer is a module over the residue field and inherits compactness
from a nonzero quotient. Multiplication by a nonzero element shifts the layers
injectively. For small positive values, the fixed nonzero point of the least
idempotent ideal has a divisor of every prescribed small attained value,
which embeds the corresponding layers into a single finite layer.
-/

namespace DartLean.CompactCatenary.ValuationCuts.RealValuation

open IsLocalRing

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] (w : RealValuation R)

local notation "k" => R ⧸ maximalIdeal R
noncomputable section

local instance : Field k := Ideal.Quotient.field _

def layerKernel (β : ℝ) : Submodule R (w.cut β) :=
  Submodule.comap ((w.cut β : Submodule R R).subtype) (w.strictCut β : Submodule R R)

abbrev Layer (β : ℝ) := (w.cut β) ⧸ w.layerKernel β

/-- The maximal ideal kills each layer. -/
theorem layer_torsion (β : ℝ) :
    Module.IsTorsionBySet R (w.Layer β) (maximalIdeal R : Set R) := by
  refine (Module.isTorsionBySet_quotient_iff _ _).mpr fun a r hr => ?_
  change r * (a : R) ∈ w.strictCut β
  by_cases hr0 : r = 0
  · exact Or.inl (by simp [hr0])
  by_cases ha0 : (a : R) = 0
  · exact Or.inl (by simp [ha0])
  refine Or.inr ?_
  rw [w.mul hr0 ha0]
  have hrp := (w.pos_iff hr0).mpr hr
  have ha := a.property.resolve_left ha0
  linarith

instance instModuleLayer (β : ℝ) : Module k (w.Layer β) := (w.layer_torsion β).module

def layerMk (β : ℝ) : w.cut β →ₗ[R] w.Layer β := (w.layerKernel β).mkQ

theorem layerMk_surjective (β : ℝ) : Function.Surjective (w.layerMk β) :=
  (w.layerKernel β).mkQ_surjective

@[simp] theorem layerMk_eq_zero {β : ℝ} (x : w.cut β) :
    w.layerMk β x = 0 ↔ (x : R) ∈ w.strictCut β :=
  Submodule.Quotient.mk_eq_zero _

theorem mk_smul_layer (β : ℝ) (r : R) (x : w.Layer β) :
    (Ideal.Quotient.mk (maximalIdeal R) r : k) • x = r • x := rfl

theorem moduleFinite_layer {β : ℝ} (hcut : w.strictCut β ≠ ⊥)
    (hq : ∀ J : Ideal R, J ≠ ⊥ → IsLinearlyCompact (R ⧸ J) (R ⧸ J)) :
    Module.Finite k (w.Layer β) := by
  let I := w.strictCut β
  let u := I.mkQ.comp (w.cut β).subtype
  have hker : LinearMap.ker u = w.layerKernel β := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rfl
  let e := (Submodule.quotEquivOfEq _ _ hker.symm).trans u.quotKerEquivRange
  have hL : IsLinearlyCompact R (R ⧸ I) :=
    isLinearlyCompact_of_surjective_algebraMap Ideal.Quotient.mk_surjective (hq I hcut)
  have hlayer : IsLinearlyCompact R (w.Layer β) :=
    (hL.of_le (LinearMap.range u)).of_surjective e.symm.toLinearMap e.symm.surjective
  let htor := w.layer_torsion β
  have : IsSemisimpleModule R (w.Layer β) := htor.isSemisimpleModule_iff.mp inferInstance
  have := hlayer.isArtinian_of_isSemisimpleModule
  have hfin : Module.Finite R (w.Layer β) :=
    ((IsSemisimpleModule.finite_tfae (R := R) (M := w.Layer β)).out 1 3).mpr this
  let : IsScalarTower R k (w.Layer β) := htor.isScalarTower
  exact Module.Finite.of_restrictScalars_finite R _ _

theorem moduleFinite_layer_of_positive {a : R} (ha : a ≠ 0) (hap : 0 < w.value a) (β : ℝ)
    (hq : ∀ J : Ideal R, J ≠ ⊥ → IsLinearlyCompact (R ⧸ J) (R ⧸ J)) :
    Module.Finite k (w.Layer β) :=
  w.moduleFinite_layer (fun he => w.cut_ne_bot (s := β + 1) ha hap
    (le_bot_iff.mp (he ▸ w.cut_le_strictCut (lt_add_one β)))) hq

/-- Multiplication of weak-cut representatives. -/
def cutMul (a : R) (ha : a ≠ 0) (β : ℝ) : w.cut β →ₗ[R] w.cut (β + w.value a) :=
  (LinearMap.lsmul R R a).domRestrict (w.cut β) |>.codRestrict _ (fun x => by
    change a * (x : R) ∈ w.cut (β + w.value a)
    by_cases hx : (x : R) = 0
    · exact Or.inl (by simp [hx])
    refine Or.inr ?_
    have h := x.property.resolve_left hx
    rw [w.mul ha hx]
    linarith)

theorem cutMul_mem_layerKernel_iff (a : R) (ha : a ≠ 0) (β : ℝ) (x : w.cut β) :
    w.cutMul a ha β x ∈ w.layerKernel (β + w.value a) ↔ x ∈ w.layerKernel β := by
  change a * (x : R) ∈ w.strictCut (β + w.value a) ↔ (x : R) ∈ w.strictCut β
  by_cases hx : (x : R) = 0
  · simp [hx]
  constructor
  · intro hm
    have hh := (w.mem_strictCut.mp hm).resolve_left (mul_ne_zero ha hx)
    rw [w.mul ha hx] at hh
    exact Or.inr (by linarith)
  · intro hm
    have hh := (w.mem_strictCut.mp hm).resolve_left hx
    exact Or.inr (by rw [w.mul ha hx]; linarith)

/-- The base-ring linear multiplication map before passing to residue scalars. -/
def layerMulLinear (a : R) (ha : a ≠ 0) (β : ℝ) :
    w.Layer β →ₗ[R] w.Layer (β + w.value a) :=
  (w.layerKernel β).liftQ ((w.layerMk _).comp (w.cutMul a ha β)) fun x hx =>
    LinearMap.mem_ker.mpr ((w.layerMk_eq_zero _).mpr
      ((w.cutMul_mem_layerKernel_iff a ha β x).mpr hx))

/-- Multiplication by a nonzero element shifts homogeneous layers. -/
def layerMul (a : R) (ha : a ≠ 0) (β : ℝ) :
    w.Layer β →ₗ[k] w.Layer (β + w.value a) where
  toFun := layerMulLinear w a ha β
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact map_smul (layerMulLinear w a ha β) r x

@[simp] theorem layerMul_mk (a : R) (ha : a ≠ 0) (β : ℝ) (x : w.cut β) :
    w.layerMul a ha β (w.layerMk β x) =
      w.layerMk (β + w.value a) (w.cutMul a ha β x) := rfl

theorem layerMul_injective (a : R) (ha : a ≠ 0) (β : ℝ) :
    Function.Injective (w.layerMul a ha β) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨y, rfl⟩ := w.layerMk_surjective β x
  rw [w.layerMul_mk, w.layerMk_eq_zero] at hx
  exact (w.layerMk_eq_zero y).mpr ((w.cutMul_mem_layerKernel_iff a ha β y).mp hx)

theorem finrank_layer_eq_zero_of_not_attained (β : ℝ)
    (h : ¬∃ x : R, x ≠ 0 ∧ w.value x = β) : Module.finrank k (w.Layer β) = 0 := by
  let : Subsingleton (w.Layer β) := ⟨fun x y => by
    obtain ⟨a, rfl⟩ := w.layerMk_surjective β x
    obtain ⟨b, rfl⟩ := w.layerMk_surjective β y
    have hz (v : w.cut β) : w.layerMk β v = 0 := by
      rw [w.layerMk_eq_zero, mem_strictCut]
      by_cases hv : (v : R) = 0
      · exact Or.inl hv
      · exact Or.inr (lt_of_le_of_ne (v.property.resolve_left hv) (fun he => h ⟨v, hv, he.symm⟩))
    rw [hz a, hz b]⟩
  exact Module.finrank_zero_of_subsingleton

/-- A single finite layer bounds the widths of all sufficiently low layers. -/
theorem exists_low_layer_bound {s : ℝ} (hs : 0 < s) [IsLocalRing (R ⧸ w.cut s)]
    (hq : ∀ J : Ideal R, J ≠ ⊥ → IsLinearlyCompact (R ⧸ J) (R ⧸ J))
    (hB : IsLinearlyCompact (R ⧸ w.cut s) (R ⧸ w.cut s))
    (P : Ideal (R ⧸ w.cut s)) (hid : P * P = P) (hsmall : w.HasSmallValues s P)
    (hmin : ∀ I, w.HasSmallValues s I → P ≤ I) :
    ∃ (η : ℝ) (d : ℕ), 0 < η ∧ 0 < d ∧
      ∀ β : ℝ, 0 ≤ β → β < η → Module.finrank k (w.Layer β) ≤ d := by
  obtain ⟨x, hxP, hx0, hxp, _⟩ := hsmall s hs
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x
  have ha0 : a ≠ 0 := fun h => hx0 (by rw [← ha, h, map_zero])
  have hav : w.truncValue s x = w.value a := by rw [← ha]; exact w.truncValue_mk (ha.symm ▸ hx0)
  have hap : 0 < w.value a := hav ▸ hxp
  let α := w.value a
  let d := Module.finrank k (w.Layer α) + 1
  let : Module.Finite k (w.Layer α) := w.moduleFinite_layer_of_positive ha0 hap _ hq
  let u : P := ⟨x, hxP⟩
  have hPP : P • (⊤ : Submodule (R ⧸ w.cut s) P) = ⊤ := by
    apply Submodule.map_injective_of_injective (Submodule.subtype_injective P)
    rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, Ideal.smul_eq_mul]
  obtain ⟨ε, hε, hdiv⟩ := w.exists_uniform_division P hmin (hB.of_le P) hPP {u}
  refine ⟨min ε s, d, lt_min hε hs, Nat.succ_pos _, ?_⟩
  intro β hβ hβ'
  have hind {b : R} (hb : b ≠ 0) (he : β + w.value b = α) :
      Module.finrank k (w.Layer β) ≤ d := by
    have : Module.Finite k (w.Layer (β + w.value b)) := he.symm ▸ ‹Module.Finite k (w.Layer α)›
    have h := LinearMap.finrank_le_finrank_of_injective (w.layerMul_injective b hb β)
    exact (he ▸ h).trans (Nat.le_succ _)
  by_cases h0 : β = 0
  · exact hind ha0 (by simp [h0, α])
  by_cases hatt : ∃ t : R, t ≠ 0 ∧ w.value t = β
  · obtain ⟨t, ht0, htv⟩ := hatt
    let T := Ideal.Quotient.mk (w.cut s) t
    have hT0 : T ≠ 0 := fun h => (hβ'.trans_le (min_le_right _ _)).not_ge
      (htv ▸ (w.mem_cut.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)).resolve_left ht0)
    have hTv : w.truncValue s T = β := (w.truncValue_mk hT0).trans htv
    have hTp : 0 < w.truncValue s T := hTv.symm ▸ lt_of_le_of_ne hβ (Ne.symm h0)
    obtain ⟨y, hy⟩ := hdiv T hT0 hTp (hTv.symm ▸ hβ'.trans_le (min_le_left _ _)) u (by simp)
    have hy' : T * (y : R ⧸ w.cut s) = x := congrArg Subtype.val hy
    have hym : T * (y : R ⧸ w.cut s) ≠ 0 := hy'.symm ▸ hx0
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective y.val
    have hb0 : b ≠ 0 := fun h => (right_ne_zero_of_mul hym) (by rw [← hb, h, map_zero])
    have hsum := w.truncValue_mul_of_ne_zero hym
    rw [hy', hTv, ← hb, w.truncValue_mk (hb.symm ▸ right_ne_zero_of_mul hym), hav] at hsum
    exact hind hb0 hsum.symm
  · rw [w.finrank_layer_eq_zero_of_not_attained β hatt]
    exact Nat.zero_le _

end

end DartLean.CompactCatenary.ValuationCuts.RealValuation

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/LowRatios.lean)

section

/-! # Algebraic residue ratios and coefficient cutoffs

If the low valuation layers have uniformly bounded width, the same-value
residue ratios of sufficiently low elements are algebraic. Otherwise the
mixed monomials of one fixed degree give too many independent vectors in
a low layer. Normalize a polynomial by a coefficient of minimal value to
exclude relations of low coefficient value on a transcendental residue.
-/

namespace DartLean.CompactCatenary.ValuationCuts.RealValuation

open IsLocalRing Polynomial

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
variable {V : ValuationSubring (FractionRing R)} (wV : RealValuation V)
variable (f : R →+* V) (hf : Function.Injective f)
variable (hcenter : (maximalIdeal V).comap f = maximalIdeal R)

local notation "w" => wV.restrict f hf hcenter
local notation "k" => R ⧸ maximalIdeal R
local notation "L" => V ⧸ maximalIdeal V
local notation "ρ" => Ideal.Quotient.mk (maximalIdeal V)
local notation "π" => Ideal.Quotient.mk (maximalIdeal R)

local instance : Field k := Ideal.Quotient.field _
local instance : Field L := Ideal.Quotient.field _

/-- The extension of residue fields induced by a centered embedding. -/
@[instance_reducible]
def residueAlgebra : Algebra k L :=
  (Ideal.quotientMap (maximalIdeal V) f hcenter.ge).toAlgebra

local notation "Int" => @IsIntegral k L _ _ (residueAlgebra f hcenter)

theorem residue_algebraMap_mk (a : R) :
    letI : Algebra k L := residueAlgebra f hcenter
    algebraMap k L (π a) = ρ (f a) := rfl

omit [IsLocalRing R] in
theorem value_dvd_of_le {x y : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : wV.value x ≤ wV.value y) : x ∣ y := by
  rcases ValuationRing.dvd_total x y with hxy | ⟨z, he⟩
  · exact hxy
  have hz0 : z ≠ 0 := fun h => hx (by simp [he, h])
  have hz : wV.value z = 0 := by
    have hh := wV.mul hy hz0
    rw [← he] at hh
    linarith [wV.nonneg hz0]
  have hunit : IsUnit z := notMem_maximalIdeal.mp fun hm =>
    (by simpa [hz] using (wV.pos_iff hz0).mpr hm)
  obtain ⟨u, hu⟩ := hunit
  refine ⟨↑u⁻¹, ?_⟩
  rw [he, ← hu, mul_assoc, Units.mul_inv, mul_one]

/-- At sufficiently low equal values every normalized residue ratio is algebraic. -/
theorem exists_low_ratios_integral
    (hq : ∀ J : Ideal R, J ≠ ⊥ → IsLinearlyCompact (R ⧸ J) (R ⧸ J))
    {η : ℝ} (hη : 0 < η) {d : ℕ} (hd : 0 < d)
    (hwidth : ∀ β : ℝ, 0 ≤ β → β < η → Module.finrank k ((w).Layer β) ≤ d)
    {e : R} (he0 : e ≠ 0) (he : 0 < (w).value e) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧
      ∀ {a b : R}, a ≠ 0 → b ≠ 0 → (w).value a = (w).value b → (w).value b < δ →
        ∀ {z : V}, f b * z = f a → Int (ρ z) := by
  classical
  let : Algebra k L := residueAlgebra f hcenter
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨η / d, div_pos hη hdR, ?_, ?_⟩
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_le_self hη.le hd1
  intro a b ha hb hab hlow z hz
  let θ := (w).value b
  let β := d * θ
  have hβ : β < η := by
    have h := (lt_div_iff₀ hdR).mp hlow
    simpa [β, θ, mul_comm] using h
  have hβ0 : 0 ≤ β := mul_nonneg hdR.le ((w).nonneg hb)
  have := (w).moduleFinite_layer_of_positive he0 he β hq
  by_contra hn
  let m (i : Fin (d + 1)) := a ^ i.val * b ^ (d - i.val)
  have hm0 (i : Fin (d + 1)) : m i ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)
  have hmv (i : Fin (d + 1)) : (w).value (m i) = β := by
    change (w).value (a ^ i.val * b ^ (d - i.val)) = _
    rw [(w).mul (pow_ne_zero _ ha) (pow_ne_zero _ hb), (w).value_pow ha, (w).value_pow hb, hab,
      ← add_mul, Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
    simp [β, θ]
  let M (i : Fin (d + 1)) : (w).cut β := ⟨m i, Or.inr (hmv i).ge⟩
  let Z (i : Fin (d + 1)) := (w).layerMk β (M i)
  have hlin : LinearIndependent k Z := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
    choose c hc using fun j => Ideal.Quotient.mk_surjective (g j)
    have hkg : ∑ j, c j • M j ∈ (w).layerKernel β :=
      (Submodule.Quotient.mk_eq_zero _).mp (by
        change (w).layerMk β (∑ j, c j • M j) = 0
        simpa only [Z, ← hc, (w).mk_smul_layer, map_sum, map_smul] using hg)
    have hsum : (∑ j, c j * m j) ∈ (w).strictCut β := by
      change ((∑ j, c j • M j : (w).cut β) : R) ∈ (w).strictCut β at hkg
      simpa only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] using hkg
    let T : V := ∑ j : Fin (d + 1), f (c j) * z ^ j.val
    have hbV0 : f b ≠ 0 := (map_ne_zero_iff f hf).mpr hb
    have hmul : f (∑ j, c j * m j) = f b ^ d * T := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [m]
      simp only [map_mul, map_pow, ← hz, mul_pow]
      have hsum : j.val + (d - j.val) = d := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
      rw [show f b ^ d = f b ^ j.val * f b ^ (d - j.val) by rw [← pow_add, hsum]]
      ring
    have htJ : T ∈ maximalIdeal V := by
      rcases (w).mem_strictCut.mp hsum with hzero | hgt
      · have hh : f b ^ d * T = 0 := by rw [← hmul, hzero, map_zero]
        exact ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hbV0)).symm ▸ zero_mem _
      · by_cases ht0 : T = 0
        · exact ht0.symm ▸ zero_mem _
        apply (wV.pos_iff ht0).mp
        change β < wV.value (f (∑ j, c j * m j)) at hgt
        rw [hmul, wV.mul (pow_ne_zero _ hbV0) ht0, wV.value_pow hbV0] at hgt
        change d * wV.value (f b) < _ at hgt
        linarith
    have ht0 : ρ T = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr htJ
    have ht : ∑ j : Fin (d + 1), algebraMap k L (g j) * (ρ z) ^ j.val = 0 := by
      have hcg (j : Fin (d + 1)) : ρ (f (c j)) = algebraMap k L (g j) := by
        rw [← hc]
        exact (residue_algebraMap_mk f hcenter (c j)).symm
      simpa only [T, map_sum, map_mul, map_pow, hcg] using ht0
    let p : k[X] := ∑ j : Fin (d + 1), C (g j) * X ^ j.val
    have hp : p.aeval (ρ z) = 0 := by simpa only [p, map_sum, map_mul, aeval_C, map_pow, aeval_X] using ht
    have hp0 : p = 0 := by
      by_contra hp0
      exact hn (isAlgebraic_iff_isIntegral.mp ⟨p, hp0, hp⟩)
    have hcoeff : p.coeff i.val = g i := by
      simp only [p, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
      · simp
      · have hne : i.val ≠ j.val := fun he => hj (Fin.ext he.symm)
        simp [hne]
    exact hcoeff.symm.trans (by rw [hp0, coeff_zero])
  have hdim := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hdim
  exact Nat.not_succ_le_self d (hdim.trans (hwidth β hβ0 hβ))

private theorem integral_of_integral_coefficients_root {K E : Type*} [Field K] [Field E]
    [Algebra K E] {p : E[X]} (hp0 : p ≠ 0) {x : E} (hroot : p.eval x = 0)
    (hcoeff : ∀ i, IsIntegral K (p.coeff i)) : IsIntegral K x := by
  let c := p.leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  let q := C c⁻¹ * p
  have hmon : q.Monic := by
    change (C c⁻¹ * p).leadingCoeff = 1
    rw [leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (inv_ne_zero hc))]
    exact inv_mul_cancel₀ hc
  have hdeg : q.natDegree ≠ 0 := by
    intro he
    have hen : p.natDegree = 0 := (natDegree_C_mul (inv_ne_zero hc)).symm.trans he
    have hp := eq_C_of_natDegree_eq_zero hen
    have hcz : p.coeff 0 = 0 := by rw [hp, eval_C] at hroot; exact hroot
    exact hp0 (by rw [hp, hcz, map_zero])
  have heval : q.eval x = 0 := by simp [q, hroot]
  refine IsIntegral.of_aeval_monic_of_isIntegral_coeff hmon hdeg (heval.symm ▸ isIntegral_zero) fun i => ?_
  rw [show q = C c⁻¹ * p from rfl, coeff_C_mul]
  exact ((hcoeff p.natDegree).inv).mul (hcoeff i)

/-- A polynomial that nearly vanishes at a transcendental residue has every
coefficient in the same valuation cut, provided the cutoff is below the
algebraic-ratio threshold. -/
theorem coeff_mem_cut_of_eval₂_mem_cut
    {η δ : ℝ} (hδη : δ ≤ η)
    (hlow : ∀ {a b : R}, a ≠ 0 → b ≠ 0 → (w).value a = (w).value b → (w).value b < η →
      ∀ {z : V}, f b * z = f a → Int (ρ z))
    {z : V} (hz : ¬ Int (ρ z)) (p : R[X])
    (hEval : p.eval₂ f z ∈ wV.cut δ) :
    ∀ i, p.coeff i ∈ (w).cut δ := by
  classical
  let : Algebra k L := residueAlgebra f hcenter
  intro i
  by_contra hi
  have hi0 : p.coeff i ≠ 0 := fun h => hi (Or.inl h)
  have hiδ : (w).value (p.coeff i) < δ := lt_of_not_ge (fun h => hi (Or.inr h))
  have hiSupp : i ∈ p.support := mem_support_iff.mpr hi0
  obtain ⟨j, hj, hjmin⟩ :=
    Finset.exists_min_image p.support (fun i => (w).value (p.coeff i)) ⟨i, hiSupp⟩
  let b := p.coeff j
  have hb : b ≠ 0 := mem_support_iff.mp hj
  have hbV : f b ≠ 0 := (map_ne_zero_iff f hf).mpr hb
  have hbδ : (w).value b < δ := (hjmin i hiSupp).trans_lt hiδ
  have hdiv (a : p.support) : ∃ q : V, f b * q = f (p.coeff a) := by
    obtain ⟨c, hc⟩ := value_dvd_of_le wV hbV
      ((map_ne_zero_iff f hf).mpr (mem_support_iff.mp a.property)) (hjmin a a.property)
    exact ⟨c, hc.symm⟩
  choose q hq using hdiv
  let Q : V[X] := ∑ a : p.support, C (q a) * X ^ (a : ℕ)
  have he : f b * Q.eval z = p.eval₂ f z := by
    rw [eval₂_eq_sum, sum]
    simp only [Q, eval_finsetSum, Finset.mul_sum]
    rw [← Finset.sum_attach p.support]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, ← mul_assoc, hq a]
  have hqJ : Q.eval z ∈ maximalIdeal V := by
    by_cases h0 : Q.eval z = 0
    · exact h0.symm ▸ zero_mem _
    apply (wV.pos_iff h0).mp
    have hv := (wV.mem_cut.mp hEval).resolve_left (he ▸ mul_ne_zero hbV h0)
    rw [← he, wV.mul hbV h0] at hv
    change wV.value (f b) < δ at hbδ
    linarith
  have hcoeffQ (a : p.support) : Q.coeff a.val = q a := by
    simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)]
    · simp
    · have hne : a.val ≠ b.val := fun he => hb (Subtype.ext he.symm)
      simp [hne]
  have hqint (a : p.support) : Int (ρ (q a)) := by
    have ha0 : p.coeff a ≠ 0 := mem_support_iff.mp a.property
    have hqa0 : q a ≠ 0 := fun h => ((map_ne_zero_iff f hf).mpr ha0) (by rw [← hq a, h, mul_zero])
    have hv := wV.mul hbV hqa0
    rw [hq] at hv
    by_cases hpos : 0 < wV.value (q a)
    · rw [Ideal.Quotient.eq_zero_iff_mem.mpr ((wV.pos_iff hqa0).mp hpos)]
      exact isIntegral_zero
    · have hh : wV.value (q a) = 0 := (le_of_not_gt hpos).antisymm (wV.nonneg hqa0)
      have hba : (w).value (p.coeff a) = (w).value b := by
        change wV.value (f (p.coeff a)) = wV.value (f b)
        linarith
      exact hlow ha0 hb hba (hbδ.trans_le hδη) (hq a)
  let H := Q.map ρ
  have hHroot : H.eval (ρ z) = 0 := by
    rw [eval_map]
    have he : eval₂ ρ (ρ z) Q = ρ (Q.eval z) := by
      simpa only [RingHom.comp_id, eval₂_id] using (hom_eval₂ Q (RingHom.id V) ρ z).symm
    rw [he]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hqJ
  have hH0 : H ≠ 0 := by
    intro hzero
    let j' : p.support := ⟨j, hj⟩
    have hq1 : q j' = 1 := mul_left_cancel₀ hbV (by rw [hq j', mul_one])
    have hcj : H.coeff j = 1 := by
      change (Q.map ρ).coeff j'.val = 1
      rw [coeff_map, hcoeffQ j', hq1, map_one]
    rw [hzero, coeff_zero] at hcj
    exact zero_ne_one hcj
  have hHint (m : ℕ) : IsIntegral k (H.coeff m) := by
    by_cases hm : m ∈ p.support
    · let m' : p.support := ⟨m, hm⟩
      change IsIntegral k ((Q.map ρ).coeff m'.val)
      rw [coeff_map, hcoeffQ]
      exact hqint m'
    · have hzcoeff : Q.coeff m = 0 := by
        simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : m ≠ j.val := fun he => hm (he.symm ▸ j.property)
        simp [hne]
      change IsIntegral k ((Q.map ρ).coeff m)
      rw [coeff_map, hzcoeff, map_zero]
      exact isIntegral_zero
  exact hz (integral_of_integral_coefficients_root hH0 hHroot hHint)

/-- The dense valuation supplies a common threshold for bounded layer width and
algebraic equal-value residue ratios. -/
theorem exists_dense_low_bounds
    (hq : ∀ J : Ideal R, J ≠ ⊥ → IsLinearlyCompact (R ⧸ J) (R ⧸ J))
    (hDense : (w).Dense) :
    ∃ (δ : ℝ) (d : ℕ), 0 < δ ∧ 0 < d ∧
      (∀ β : ℝ, 0 ≤ β → β < δ → Module.finrank k ((w).Layer β) ≤ d) ∧
      ∀ {a b : R}, a ≠ 0 → b ≠ 0 → (w).value a = (w).value b → (w).value b < δ →
        ∀ {z : V}, f b * z = f a → Int (ρ z) := by
  obtain ⟨e, he0, hep, _⟩ := hDense 1 zero_lt_one
  let hw := w
  let : IsLocalRing (R ⧸ hw.cut 1) := hw.isLocalRing_truncation zero_lt_one
  let hB := hq (hw.cut 1) (hw.cut_ne_bot he0 hep)
  obtain ⟨P, hid, hsmall, hmin⟩ := hw.exists_least_hasSmallValues zero_lt_one hDense hB
  obtain ⟨η, d, hη, hd, hwidth⟩ :=
    hw.exists_low_layer_bound zero_lt_one hq hB P hid hsmall hmin
  obtain ⟨δ, hδ, hδη, hlow⟩ :=
    exists_low_ratios_integral wV f hf hcenter hq hη hd hwidth he0 hep
  exact ⟨δ, d, hδ, hd, fun β hβ0 hβ => hwidth β hβ0 (hβ.trans_le hδη), hlow⟩

end

end DartLean.CompactCatenary.ValuationCuts.RealValuation

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/DensePackingWhole.lean)

section

/-! # Extending the scalar-index bound from a high valuation cut

A small positive-value scalar is nilpotent in the truncation. Its kernel is in the
high cut, and each factor of its successive kernel filtration embeds into that
kernel. The scalar-index bound therefore extends to the whole truncation.
-/

namespace DartLean.CompactCatenary.ValuationCuts

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
variable (w : RealValuation R)

theorem isNilpotent_trunc_of_pos {s : ℝ} {t : R ⧸ w.cut s} (ht : 0 < w.truncValue s t) :
    IsNilpotent t := by
  by_cases h0 : t = 0
  · rw [h0]
    exact IsNilpotent.zero
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
  have hx : x ≠ 0 := fun h => h0 (by rw [h, map_zero])
  have hxv : 0 < w.value x := by rwa [w.truncValue_mk h0] at ht
  obtain ⟨n, hn⟩ := exists_nat_ge (s / w.value x)
  refine ⟨n, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  right
  rw [w.value_pow hx]
  exact (div_le_iff₀ hxv).mp hn

/-- A bound for chains contained in a high cut is also a bound for the cut
viewed as a module. -/
theorem hasScalarIndexBound_high_of_ambient {s γ C : ℝ}
    (h : ∀ (n : ℕ) (A : ℕ →o Ideal (R ⧸ w.cut s)),
      (∀ j, A j ≤ w.truncCut s γ) → ∀ ε : ℝ, 0 < ε →
      ∃ d > 0, ∀ t, 0 < w.truncValue s t → w.truncValue s t < d →
        w.truncValue s t * (↑(∑ j ∈ Finset.range n, scalarIndex t (A j) (A (j+1))) : ℝ)
          ≤ C + ε) :
    HasScalarIndexBound (w.truncValue s) (w.truncCut s γ) C := by
  intro n A ε hε
  let K := w.truncCut s γ
  let F : ℕ →o Ideal (R ⧸ w.cut s) :=
    ⟨fun j => (A j).map K.subtype, fun _ _ hab => Submodule.map_mono (A.monotone hab)⟩
  have hF (j : ℕ) : F j ≤ K := fun _ hz => by
    obtain ⟨z, -, rfl⟩ := hz
    exact z.property
  obtain ⟨d, hd, hb⟩ := h n F hF ε hε
  refine ⟨d, hd, fun t ht htd => ?_⟩
  have he (j : ℕ) : scalarIndex t (F j) (F (j+1)) = scalarIndex t (A j) (A (j+1)) :=
    scalarIndex_map_of_injective t _ _ K.subtype K.subtype_injective
  simpa only [he] using hb t ht htd

theorem hasScalarIndexBound_cut_of_high (hd : w.Dense) {s γ C : ℝ} (hs : 0 < s) (hγ : γ < s)
    (hH : HasScalarIndexBound (w.truncValue s) (w.truncCut s γ) C) :
    ∃ C', HasScalarIndexBound (w.truncValue s) (R ⧸ w.cut s) C' := by
  let D := R ⧸ w.cut s
  obtain ⟨u, hu0, huv, hsmall⟩ := hd (min s (s - γ)) (lt_min hs (sub_pos.mpr hγ))
  let t : D := Ideal.Quotient.mk (w.cut s) u
  have h0 : t ≠ 0 := by
    intro ht
    have hu := (Ideal.Quotient.eq_zero_iff_mem).mp ht
    exact (hsmall.trans_le (min_le_left _ _)).not_ge (hu.resolve_left hu0)
  have htv : w.truncValue s t = w.value u := w.truncValue_mk h0
  let K (j : ℕ) := LinearMap.ker (LinearMap.lsmul D D (t ^ j))
  have hk (j : ℕ) : K j ≤ K (j + 1) := by
    intro x hx
    change t ^ j * x = 0 at hx
    change t ^ (j + 1) * x = 0
    rw [pow_succ', mul_assoc, hx, mul_zero]
  have hk1 : K 1 ≤ w.truncCut s γ := by
    intro x hx
    by_cases hz : x = 0
    · exact hz ▸ zero_mem _
    change (t ^ 1) * x = 0 at hx
    rw [pow_one] at hx
    have hb := w.truncValue_add_le_of_mul_eq_zero h0 hz hx
    have hlt : w.value u < s - γ := hsmall.trans_le (min_le_right _ _)
    exact w.mem_truncCut.mpr (Or.inr (by linarith))
  have hb (j : ℕ) : ∃ C', HasScalarIndexBound (w.truncValue s) (K j) C' := by
    induction j with
    | zero =>
      have he : K 0 = ⊥ := by ext x; simp [K, LinearMap.mem_ker]
      refine ⟨C, ?_⟩
      exact hH.of_injective _ (Submodule.inclusion_injective (he ▸ bot_le))
    | succ j ih =>
      obtain ⟨C', hC'⟩ := ih
      let J := (K j).comap (K (j + 1)).subtype
      let g : K (j + 1) →ₗ[D] (K 1) :=
        ((LinearMap.lsmul D D (t ^ j)).comp (K (j + 1)).subtype).codRestrict _ (by
          intro z
          change t ^ 1 * (t ^ j * (z : D)) = 0
          rw [pow_one, ← mul_assoc, ← pow_succ']
          exact z.property)
      have hg : g.ker = J := by
        ext z
        change g z = 0 ↔ t ^ j * (z : D) = 0
        exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      have he := Submodule.comapSubtypeEquivOfLe (hk j)
      have hjBound : HasScalarIndexBound (w.truncValue s) J C' :=
        hC'.of_injective he.toLinearMap he.injective
      have hrange : HasScalarIndexBound (w.truncValue s) g.range C :=
        (hH.of_injective (Submodule.inclusion hk1) (Submodule.inclusion_injective hk1)).submodule _
      have hqBound : HasScalarIndexBound (w.truncValue s) ((K (j + 1)) ⧸ J) C := by
        rw [← hg]
        exact hrange.of_injective g.quotKerEquivRange.toLinearMap g.quotKerEquivRange.injective
      refine ⟨C' + C, hjBound.extension hqBound fun a ha => ?_⟩
      obtain ⟨k, he⟩ := isNilpotent_trunc_of_pos w ha
      exact ⟨k, by intro x; rw [he, zero_smul]⟩
  obtain ⟨n, hn⟩ := isNilpotent_trunc_of_pos w (htv.symm ▸ huv)
  obtain ⟨C', hC'⟩ := hb n
  have htop : K n = ⊤ := by ext x; simp [K, hn]
  refine ⟨C', ?_⟩
  exact (htop ▸ hC').of_injective
      (Submodule.topEquiv.symm.toLinearMap) Submodule.topEquiv.symm.injective

end DartLean.CompactCatenary.ValuationCuts

end
