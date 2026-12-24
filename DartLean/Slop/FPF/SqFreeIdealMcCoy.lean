module

public import DartLean.Slop.FPF.FPFN0Helpers
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.FPF.SqFreeIdealBasics
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Tactic.ENatToNat

@[expose] public section

/-! # Left FPF rings with enough square-free ideals are left McCoy

`P_156_left_of_sqFree_ideals`: if `R` is left FPF and every nonzero two-sided ideal contains a
nonzero two-sided ideal that is square free as a left module, then `R` is left McCoy.

* A maximal independent family of nonzero square-free two-sided ideals has a sum `S` meeting every
  nonzero two-sided ideal, so `S` is an essential left ideal (`isEssential_of_meets`).
* Given `f g = 0` with `f ≠ 0`, a left multiple `r f ≠ 0` has all coefficients in `S`
  (`FPFN0.exists_smul_forall_mem`). Some member `T` of the family carries a nonzero component; as
  `T` and the sum `B` of the other members are disjoint two-sided ideals, the components of
  `r f` in `T` still give a polynomial `f_T ≠ 0` with `f_T g = 0`.
* `exists_left_ann_of_sqFree`: if `f ≠ 0` has all coefficients in a square-free left ideal and
  `f g = 0`, pass to a multiple `p = s f ≠ 0` on whose cyclic module every coefficient map and every
  map `q ↦ q_i g_j` is zero or injective. Two nonzero coefficient maps give isomorphic submodules of
  the square-free ideal, so for each `j` they agree on whether `g_j` kills their images. If some
  `g_j` acts injectively, the coefficient of `X^(i₀ + j₀)` of `p g` (for the least such `i₀`, `j₀`)
  has a single nonzero term. Hence the first nonzero coefficient of `p` left-annihilates `g`.
-/

namespace DartLean.FPFSqFree

open QCTypes Polynomial

universe u

variable {R : Type u} [Ring R]

/-- **Zero-or-injective refinement.** For finitely many linear maps `φₖ` out of `M` and `v ≠ 0`,
some `r • v ≠ 0` has each `φₖ` either zero or injective on its cyclic module. -/
theorem exists_refine {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {ι : Type*} (s : Finset ι) (φ : ι → M →ₗ[R] N) {v : M} (hv : v ≠ 0) :
    ∃ r : R, r • v ≠ 0 ∧ ∀ k ∈ s, φ k (r • v) = 0 ∨
      ∀ t : R, φ k (t • r • v) = 0 → t • r • v = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simpa using hv, fun k hk => absurd hk (Finset.notMem_empty k)⟩
  | insert k s _ ih =>
    obtain ⟨r, hr0, hr⟩ := ih
    by_cases hinj : ∀ t : R, φ k (t • r • v) = 0 → t • r • v = 0
    · exact ⟨r, hr0, fun k' hk' => by
        rcases Finset.mem_insert.mp hk' with rfl | hk'
        · exact .inr hinj
        · exact hr k' hk'⟩
    · push Not at hinj
      obtain ⟨t, ht, ht0⟩ := hinj
      refine ⟨t * r, by rwa [mul_smul], fun k' hk' => ?_⟩
      rcases Finset.mem_insert.mp hk' with rfl | hk'
      · left; rwa [mul_smul]
      · rcases hr k' hk' with h | h
        · left; rw [mul_smul, map_smul, h, smul_zero]
        · right; intro t' ht'
          rw [smul_smul, ← mul_assoc, ← smul_smul] at ht' ⊢
          exact h _ ht'

/-- **The square-free polynomial lemma.** -/
theorem exists_left_ann_of_sqFree {T : Submodule R R} (hT : SqFree T) {f g : R[X]}
    (hf : f ≠ 0) (hfT : ∀ j, f.coeff j ∈ T) (hfg : f * g = 0) :
    ∃ r : R, r ≠ 0 ∧ C r * g = 0 := by
  classical
  set N := f.natDegree
  set Mg := g.natDegree
  let φ : ℕ ⊕ (ℕ × ℕ) → R[X] →ₗ[R] R := fun k => match k with
    | .inl i => lcoeff R i
    | .inr ij => mulR (g.coeff ij.2) ∘ₗ lcoeff R ij.1
  obtain ⟨s, hs0, hs⟩ := exists_refine
    ((Finset.range (N + 1)).disjSum ((Finset.range (N + 1)) ×ˢ (Finset.range (Mg + 1)))) φ hf
  set p := s • f
  have hpcoeff : ∀ i, p.coeff i = s * f.coeff i := fun i => by simp [p]
  have hpT : ∀ i, p.coeff i ∈ T := fun i => by rw [hpcoeff]; exact T.smul_mem s (hfT i)
  have hpg : p * g = 0 := by simp [p, smul_eq_C_mul, mul_assoc, hfg]
  have hpN : ∀ i, N < i → p.coeff i = 0 := fun i hi => by
    rw [hpcoeff, coeff_eq_zero_of_natDegree_lt hi, mul_zero]
  have hgM : ∀ j, Mg < j → g.coeff j = 0 := fun j hj => coeff_eq_zero_of_natDegree_lt hj
  -- dichotomies
  have hcoef : ∀ i, p.coeff i ≠ 0 → ∀ t : R, t * p.coeff i = 0 → t • p = 0 := by
    intro i hi t ht
    have hiN : i ≤ N := by by_contra h; exact hi (hpN i (by omega))
    rcases hs (.inl i) (Finset.inl_mem_disjSum.mpr (Finset.mem_range.mpr (by omega))) with h | h
    · exact absurd (by simpa [φ, p] using h) hi
    · exact h t (by simpa [φ, p, smul_eq_mul, mul_assoc] using ht)
  have hcoefg : ∀ i j, p.coeff i * g.coeff j ≠ 0 →
      ∀ t : R, t * p.coeff i * g.coeff j = 0 → t • p = 0 := by
    intro i j hij t ht
    have hiN : i ≤ N := by
      by_contra h; exact hij (by rw [hpN i (by omega), zero_mul])
    have hjM : j ≤ Mg := by
      by_contra h; exact hij (by rw [hgM j (by omega), mul_zero])
    rcases hs (.inr (i, j)) (Finset.inr_mem_disjSum.mpr
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩)) with h | h
    · exact absurd (by simpa [φ, p, mul_assoc] using h) hij
    · exact h t (by simpa [φ, p, smul_eq_mul, mul_assoc] using ht)
  -- uniformity across nonzero coefficients
  have hunif : ∀ i i' j, p.coeff i ≠ 0 → p.coeff i' ≠ 0 → p.coeff i * g.coeff j ≠ 0 →
      p.coeff i' * g.coeff j ≠ 0 := by
    intro i i' j hi hi' hij hi'j
    set C : Submodule R R[X] := Submodule.span R {p}
    have hinjOn : ∀ k, p.coeff k ≠ 0 → Set.InjOn (lcoeff R k) C := by
      intro k hk x hx y hy hxy
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have h0 := hcoef k hk (a - b) (by
        simpa [smul_eq_mul, sub_mul, sub_eq_zero] using hxy)
      rw [sub_smul, sub_eq_zero] at h0
      exact h0
    have hmap : ∀ k, C.map (lcoeff R k) = Submodule.span R {p.coeff k} := by
      intro k; rw [Submodule.map_span, Set.image_singleton, lcoeff_apply]
    have e1 : C ≃ₗ[R] Submodule.span R {p.coeff i} :=
      (equivMapInjOn _ (hinjOn i hi)).trans (LinearEquiv.ofEq _ _ (hmap i))
    have e2 : C ≃ₗ[R] Submodule.span R {p.coeff i'} :=
      (equivMapInjOn _ (hinjOn i' hi')).trans (LinearEquiv.ofEq _ _ (hmap i'))
    have e : Submodule.span R {p.coeff i} ≃ₗ[R] Submodule.span R {p.coeff i'} := e1.symm.trans e2
    have hd : Disjoint (Submodule.span R {p.coeff i}) (Submodule.span R {p.coeff i'}) := by
      rw [Submodule.disjoint_def]
      intro x hx hx'
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hx'
      have h1 : a * p.coeff i * g.coeff j = 0 := by
        rw [← smul_eq_mul a, ← hb, smul_eq_mul, mul_assoc, hi'j, mul_zero]
      have := hcoefg i j hij a h1
      have h2 := congrArg (fun q : R[X] => q.coeff i) this
      simpa [smul_eq_mul] using h2
    have h0 := hT _ _ ((Submodule.span_singleton_le_iff_mem _ _).mpr (hpT i))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (hpT i')) hd ⟨e⟩
    exact hi (by simpa using h0)
  -- the least nonzero coefficient
  have hp0 : p ≠ 0 := hs0
  set I0 := (Finset.range (N + 1)).filter fun i => p.coeff i ≠ 0
  have hI0 : I0.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hp0
    ext i
    rw [coeff_zero]
    by_contra hi
    by_cases hiN : i ≤ N
    · have : i ∈ I0 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi⟩
      rw [h] at this; exact Finset.notMem_empty i this
    · exact hi (hpN i (by omega))
  set i₀ := I0.min' hI0
  have hi₀ : p.coeff i₀ ≠ 0 := (Finset.mem_filter.mp (I0.min'_mem hI0)).2
  have hlt : ∀ i < i₀, p.coeff i = 0 := by
    intro i hi
    by_contra h
    by_cases hiN : i ≤ N
    · have := I0.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
      omega
    · exact h (hpN i (by omega))
  refine ⟨p.coeff i₀, hi₀, ?_⟩
  by_contra hne
  have hJ0 : ∃ j, p.coeff i₀ * g.coeff j ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext j
    simp [coeff_C_mul, h j]
  set J0 := (Finset.range (Mg + 1)).filter fun j => p.coeff i₀ * g.coeff j ≠ 0
  have hJ0n : J0.Nonempty := by
    obtain ⟨j, hj⟩ := hJ0
    have hjM : j ≤ Mg := by by_contra h; exact hj (by rw [hgM j (by omega), mul_zero])
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj⟩⟩
  set j₀ := J0.min' hJ0n
  have hj₀ : p.coeff i₀ * g.coeff j₀ ≠ 0 := (Finset.mem_filter.mp (J0.min'_mem hJ0n)).2
  have hltj : ∀ j < j₀, p.coeff i₀ * g.coeff j = 0 := by
    intro j hj
    by_contra h
    have hjM : j ≤ Mg := by by_contra h'; exact h (by rw [hgM j (by omega), mul_zero])
    have := J0.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
    omega
  have hcoeff := congrArg (fun q : R[X] => q.coeff (i₀ + j₀)) hpg
  simp only [coeff_mul, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single_of_mem (i₀, j₀) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)] at hcoeff
  · exact hj₀ hcoeff
  · rintro ⟨a, b⟩ hab hne'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    simp only at hab ⊢
    rcases lt_trichotomy a i₀ with h | h | h
    · rw [hlt a h, zero_mul]
    · exact absurd (Prod.ext h (by simp only; omega)) hne'
    · by_contra hab0
      have ha0 : p.coeff a ≠ 0 := fun h0 => hab0 (by rw [h0, zero_mul])
      exact hunif a i₀ b ha0 hi₀ hab0 (hltj b (by omega))

/-- Adding an element disjoint from the supremum preserves independence. -/
theorem sSupIndep_insert {α : Type*} [CompleteLattice α] [IsModularLattice α] {s : Set α}
    (h : sSupIndep s) {a : α} (ha : Disjoint a (sSup s)) : sSupIndep (insert a s) := by
  intro b hb
  rcases hb with rfl | hb
  · refine ha.mono_right (sSup_le_sSup fun x hx => ?_)
    rcases hx.1 with rfl | hx'
    · exact absurd rfl hx.2
    · exact hx'
  · by_cases hba : b = a
    · subst hba
      have : b = ⊥ := ha.eq_bot_of_le (le_sSup hb)
      rw [this]; exact disjoint_bot_left
    · have h1 : Disjoint (b ⊔ sSup (s \ {b})) a :=
        ha.symm.mono_left (sup_le (le_sSup hb) (sSup_le_sSup Set.sdiff_subset))
      refine (Disjoint.disjoint_sup_right_of_disjoint_sup_left (h hb) h1).mono_right
        (sSup_le fun x hx => ?_)
      rcases hx.1 with rfl | hx'
      · exact le_sup_right
      · exact le_sup_of_le_left (le_sSup ⟨hx', hx.2⟩)

/-- A nonzero element of the supremum of an independent family has a nonzero component in some
member. -/
theorem exists_not_mem_sSup_diff {s : Set (Submodule R R)} (hs : sSupIndep s) {x : R}
    (hx : x ∈ sSup s) (hx0 : x ≠ 0) : ∃ T ∈ s, x ∉ sSup (s \ {T}) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨F, hFs, hxF⟩ := Submodule.mem_sSup_iff_exists_finset.mp hx
  apply hx0
  have key : ∀ F : Finset (Submodule R R), ↑F ⊆ s → x ∈ ⨆ i ∈ F, i → x = 0 := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _ h; simpa using h
    | insert T F hTF ih =>
      intro hsub hxF'
      have hTs : T ∈ s := hsub (Finset.mem_insert_self T F)
      have hFs' : ↑F ⊆ s := fun y hy => hsub (Finset.mem_insert_of_mem hy)
      rw [Finset.iSup_insert] at hxF'
      obtain ⟨t, ht, y, hy, hxy⟩ := Submodule.mem_sup.mp hxF'
      have hFB : (⨆ i ∈ F, i) ≤ sSup (s \ {T}) := iSup₂_le fun i hi =>
        le_sSup (show i ∈ s \ {T} from
          ⟨hFs' hi, fun h => hTF ((Set.mem_singleton_iff.mp h) ▸ hi)⟩)
      have htB : t ∈ sSup (s \ {T}) := by
        have : t = x - y := by rw [← hxy]; abel
        rw [this]; exact Submodule.sub_mem _ (hcon T hTs) (hFB hy)
      have ht0 : t = 0 := (Submodule.mem_bot R).mp ((hs hTs).le_bot ⟨ht, htB⟩)
      rw [ht0, zero_add] at hxy
      exact ih hFs' (hxy ▸ hy)
  exact key F hFs hxF

/-- **Left McCoy from square-free ideals.** -/
theorem P_156_left_of_sqFree_ideals (h79 : P_79.left R)
    (hsq : ∀ H : Submodule R R, TS H → H ≠ ⊥ → ∃ T ≤ H, TS T ∧ T ≠ ⊥ ∧ SqFree T) :
    P_156.left R := by
  classical
  intro f g hf hg hfg
  set good : Submodule R R → Prop := fun T => TS T ∧ T ≠ ⊥ ∧ SqFree T
  obtain ⟨𝒯, -, h𝒯⟩ := zorn_subset_nonempty {𝒯 : Set (Submodule R R) | (∀ T ∈ 𝒯, good T) ∧
      sSupIndep 𝒯} (fun c hc hchain hne => ⟨⋃₀ c, ⟨fun T ⟨𝒯, h𝒯c, hT⟩ => (hc h𝒯c).1 T hT,
        iSupIndep_sUnion_of_directed hchain.directedOn fun 𝒯 h𝒯c => (hc h𝒯c).2⟩,
        fun 𝒯 h𝒯c => Set.subset_sUnion_of_mem h𝒯c⟩) ∅ ⟨fun T hT => absurd hT (Set.notMem_empty T),
      sSupIndep_empty⟩
  obtain ⟨hgood, hind⟩ := h𝒯.1
  set S := sSup 𝒯
  have hTS : TS S := TS.sSup fun T hT => (hgood T hT).1
  have hSess : IsEssential S := by
    refine isEssential_of_meets h79 hTS fun J hJ hJ0 hcon => ?_
    obtain ⟨T, hTJ, hT, hT0, hTsq⟩ := hsq J hJ hJ0
    have hdis : Disjoint T S := by
      rw [disjoint_comm, disjoint_iff]
      exact le_bot_iff.mp (hcon ▸ inf_le_inf_left S hTJ)
    have hmem : insert T 𝒯 ⊆ 𝒯 := (h𝒯.2 ⟨fun T' hT' => by
      rcases hT' with rfl | hT'
      · exact ⟨hT, hT0, hTsq⟩
      · exact hgood T' hT', sSupIndep_insert hind hdis⟩ (Set.subset_insert T 𝒯))
    exact hT0 (hdis.eq_bot_of_le (le_sSup (hmem (Set.mem_insert T 𝒯))))
  -- push the coefficients of `f` into `S`
  set N := f.natDegree
  have hy : (fun i : Fin (N + 1) => f.coeff i) ≠ 0 := by
    intro h
    have := congrFun h ⟨N, by omega⟩
    exact hf (leadingCoeff_eq_zero.mp this)
  obtain ⟨r, hr0, hrS⟩ := FPFN0.exists_smul_forall_mem hSess _ hy
  set f₁ := C r * f
  have hf₁ : ∀ j, f₁.coeff j = r * f.coeff j := fun j => coeff_C_mul f
  have hf₁S : ∀ j, f₁.coeff j ∈ S := by
    intro j
    by_cases hj : j ≤ N
    · rw [hf₁]; simpa using hrS ⟨j, by omega⟩
    · rw [hf₁, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]; exact S.zero_mem
  obtain ⟨j₀, hj₀⟩ : ∃ j, f₁.coeff j ≠ 0 := by
    by_contra h
    push Not at h
    apply hr0
    funext i
    have := h i
    rw [hf₁] at this
    simpa using this
  obtain ⟨T, hT𝒯, hTB⟩ := exists_not_mem_sSup_diff hind (hf₁S j₀) hj₀
  set B := sSup (𝒯 \ {T})
  have hTSB : TS B := TS.sSup fun T' hT' => (hgood T' hT'.1).1
  have hTT : TS T := (hgood T hT𝒯).1
  have hTBd : Disjoint T B := hind hT𝒯
  have hSTB : S = T ⊔ B := by
    rw [← sSup_insert, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hT𝒯]
  have hdec : ∀ j, ∃ t ∈ T, ∃ b ∈ B, t + b = f₁.coeff j := fun j => by
    have := hf₁S j; rw [hSTB] at this; exact Submodule.mem_sup.mp this
  choose t ht b hb htb using hdec
  have huniq : ∀ j, f₁.coeff j = 0 → t j = 0 := by
    intro j hj
    have h1 : t j = -b j := eq_neg_of_add_eq_zero_left ((htb j).trans hj)
    exact (Submodule.mem_bot R).mp (hTBd.le_bot ⟨ht j, h1 ▸ B.neg_mem (hb j)⟩)
  set fT : R[X] := ∑ j ∈ Finset.range (N + 1), monomial j (t j)
  have hfT : ∀ j, fT.coeff j = t j := by
    intro j
    simp only [fT, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs with hj
    · rfl
    · refine (huniq j ?_).symm
      rw [hf₁, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have hfT0 : fT ≠ 0 := by
    intro h
    have h1 := hfT j₀
    rw [h, coeff_zero] at h1
    apply hTB
    rw [← htb j₀, ← h1, zero_add]; exact hb j₀
  have hfTg : fT * g = 0 := by
    ext n
    rw [coeff_mul, coeff_zero]
    have h0 : (f₁ * g).coeff n = 0 := by simp [f₁, mul_assoc, hfg]
    rw [coeff_mul] at h0
    simp only [hfT]
    have hsplit : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, f₁.coeff x.1 * g.coeff x.2 =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, t x.1 * g.coeff x.2 +
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, b x.1 * g.coeff x.2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [← htb, add_mul]
    rw [hsplit] at h0
    have hT' : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, t x.1 * g.coeff x.2 ∈ T :=
      Submodule.sum_mem _ fun x _ => hTT _ (ht x.1) _
    have hB' : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, b x.1 * g.coeff x.2 ∈ B :=
      Submodule.sum_mem _ fun x _ => hTSB _ (hb x.1) _
    have := eq_neg_of_add_eq_zero_left h0
    exact (Submodule.mem_bot R).mp (hTBd.le_bot ⟨hT', this ▸ B.neg_mem hB'⟩)
  exact exists_left_ann_of_sqFree (hgood T hT𝒯).2.2 hfT0 (fun j => hfT j ▸ ht j) hfTg

end DartLean.FPFSqFree
