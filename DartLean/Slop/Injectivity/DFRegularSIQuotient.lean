module

public import DartLean.Slop.Regular.SimpleRegularRank
public import DartLean.Slop.Regular.OrthogonalLiftRegular
public import DartLean.Slop.Regular.CuntzRegularHelpers
public import DartLean.Slop.FPF.FPFRegularSelfInjective
public import DartLean.Slop.FPF.FPFBoundedIndex
public import DartLean.Slop.Regular.FisherSniderPrimeFactors
public import DartLean.Slop.Regular.BiregularPatching

@[expose] public section

/-!
# Maximal two-sided quotients of directly finite regular left self-injective rings

This file develops the quotient and bounded-index theory of directly finite, von Neumann regular,
left self-injective rings, following K. R. Goodearl, *Von Neumann Regular Rings* (Pitman, 1979),
**Prop. 5.9**, **Prop. 9.31**, **Thm. 9.32**, **Prop. 10.26**, and **Prop. 10.28**:

1. **`no_uncountable_indep_of_simple_unitRegular`** (Goodearl, Prop. 5.9): a simple unit-regular
   ring has no uncountable independent family of nonzero left ideals. Every nonzero principal left
   ideal `S e` generates `S` in finitely many copies (`S ≲ n • S e`); more than `n` independent
   ideals at level `n` would yield `(n + 1) • S ≲ n • S`, contradicting Dedekind-finiteness of
   `M_{n+1}(S)`.
2. **`injective_quotient_of_no_uncountable_indep`** (Goodearl, Prop. 9.31): if `R` is regular and
   left self-injective and `R ⧸ I` has no uncountable independent family of nonzero left ideals,
   then `R ⧸ I` is left self-injective. A maximal independent family of principal left ideals inside
   `K ≤ R ⧸ I` is countable and essential in `K`, orthogonalizes in `R ⧸ I`, lifts to orthogonal
   idempotents in `R` (`OrthLift.exists_orthogonal_lift`), interpolates via `SelfInjOrth.exists_interpolate`,
   and extends to `K` by left nonsingularity of the regular ring `R ⧸ I`.
3. **`maximal_quotient_isSimple_regular_df_injective`** (Goodearl, Thm. 9.32 & Prop. 10.26):
   for a directly finite, regular, left self-injective ring `R` and any maximal two-sided ideal `M`,
   the factor ring `R ⧸ M` is simple, von Neumann regular, directly finite, and left self-injective.
4. **`P_45_of_forall_maximal_quotient_isArtinian`** (Goodearl, Prop. 10.28 + bounded index):
   if every maximal two-sided quotient of a directly finite, regular, left self-injective ring `R`
   is Artinian, then `R` is strongly π-regular (`P_45 R`).
   - Exact halving in the type-II (no-abelian) central summand (Goodearl, Prop. 10.28) rules out
     any nonzero type-II summand, leaving a faithful abelian idempotent `g`.
   - Taking the central sup `e_n` of central idempotents `c` with `R c ≲ n • R g`: if `e_N = 1`,
     then `1` is a sum of `N` abelian idempotents, every prime factor ring has left length `≤ N`
     (`FPFBoundedIndex.length_le_of_sum_eq_one`), hence is Artinian and strongly π-regular, so
     `FisherSnider.P_45_of_forall_isPrimeIdeal` gives `P_45 R`. If `e_n ≠ 1` for all `n`, a maximal
     two-sided ideal `M` containing all `e_n` has `R ⧸ M` containing `k` nonzero orthogonal
     idempotents for every `k ≥ 1`, contradicting `IsArtinianRing (R ⧸ M)`.
-/

namespace DartLean.DFRegularSIQuotient

open DartLean SimpleRegularRank CuntzRegular

universe u

section Helpers

variable {R : Type u} [Ring R]

/-- A left Artinian ring is strongly π-regular (`P_45`). -/
private theorem P_45_of_isArtinianRing {S : Type*} [Ring S] [IsArtinianRing S] : P_45 S := by
  have hop : P_45.toPred Sᵐᵒᵖ := by
    intro a
    set x := MulOpposite.unop a
    let F : ℕ →o (Submodule S S)ᵒᵈ := ⟨fun n => OrderDual.toDual (Ideal.span {x ^ n}), by
      intro m n hmn
      change (Ideal.span {x ^ n} : Ideal S) ≤ Ideal.span {x ^ m}
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
      exact ⟨x ^ (n - m), by rw [← pow_add, Nat.sub_add_cancel hmn]⟩⟩
    obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes F
    have heq : (Ideal.span {x ^ (N + 1)} : Ideal S) = Ideal.span {x ^ (N + 2)} :=
      (hN (N + 1) (Nat.le_succ _)).symm.trans (hN (N + 2) (by omega))
    have hmem : x ^ (N + 1) ∈ (Ideal.span {x ^ (N + 2)} : Ideal S) :=
      heq ▸ Ideal.mem_span_singleton_self _
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hmem
    refine ⟨N + 1, MulOpposite.op y, Nat.succ_pos _, ?_⟩
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_pow, MulOpposite.unop_pow]
    exact hy.symm
  exact P_45.well_defined (RingEquiv.opOp S).symm (P_45.symmetric hop)

/-- A ring containing `k` nonzero pairwise orthogonal idempotents for every `k > 0` is not
left Artinian. -/
private theorem not_isArtinianRing_of_forall_orthogonal {S : Type*} [Ring S]
    (h : ∀ k : ℕ, 0 < k → ∃ q : Fin k → S,
      (∀ i, IsIdempotentElem (q i)) ∧ (∀ i j, i ≠ j → q i * q j = 0) ∧ ∀ i, q i ≠ 0) :
    ¬ IsArtinianRing S := by
  intro hart
  have hfl : IsFiniteLength S S :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, hart⟩
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp (Module.length_ne_top_iff.mpr hfl)
  obtain ⟨q, hqi, hqo, hq0⟩ := h (N + 1) (Nat.succ_pos N)
  let Φ : (Π i : Fin (N + 1), (Ideal.span {q i} : Ideal S)) →ₗ[S] S :=
    ∑ i, (Ideal.span {q i} : Ideal S).subtype ∘ₗ LinearMap.proj i
  have hΦ : Function.Injective Φ := by
    intro v w hvw
    have h0 : Φ (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    funext j
    have hj := congrArg (· * q j) h0
    simp only [Φ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_proj, Submodule.coe_subtype, zero_mul, Finset.sum_mul] at hj
    have hterm : ∀ i : Fin (N + 1), ((v - w) i : S) * q j =
        if i = j then ((v - w) j : S) else 0 := fun i => by
      have hi := (TauCeti.mem_span_singleton_iff_mul_eq_self (hqi i)).mp ((v - w) i).property
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, hi]
      · rw [ite_eq_right hij, ← hi, mul_assoc, hqo i j hij, mul_zero]
    simp_rw [hterm] at hj
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
    exact sub_eq_zero.mp (Subtype.ext hj)
  have hle := Module.length_le_of_injective Φ hΦ
  rw [Module.length_pi_of_fintype, ← hN] at hle
  have hge : ((N + 1 : ℕ) : ℕ∞) ≤ ∑ i : Fin (N + 1), Module.length S (Ideal.span {q i} : Ideal S) := by
    calc ((N + 1 : ℕ) : ℕ∞) = ∑ _i : Fin (N + 1), (1 : ℕ∞) := by simp
      _ ≤ ∑ i : Fin (N + 1), Module.length S (Ideal.span {q i} : Ideal S) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hnt : Nontrivial (Ideal.span {q i} : Ideal S) :=
            ⟨⟨⟨q i, Ideal.mem_span_singleton_self _⟩, 0, fun heq =>
              hq0 i (congrArg Subtype.val heq)⟩⟩
          exact Order.one_le_iff_pos.mpr Module.length_pos
  have hcontra := hge.trans hle
  norm_cast at hcontra
  omega

/-- Orthogonalizing a finite independent family of idempotent-generated left ideals inside a
regular ring. -/
private theorem exists_orthogonal_of_iSupIndep_span {S : Type*} [Ring S]
    (hreg : IsVonNeumannRegular S) {k : ℕ} {e : Fin k → S} (he : ∀ i, IsIdempotentElem (e i))
    (hind : iSupIndep fun i => (Ideal.span {e i} : Ideal S)) {u : S} (hu : IsIdempotentElem u)
    (heu : ∀ i, e i * u = e i) :
    ∃ w : Fin k → S, (∀ i, IsIdempotentElem (w i)) ∧ (∀ i j, i ≠ j → w i * w j = 0) ∧
      (∀ i, w i * e i = w i ∧ e i * w i = e i) ∧
      (∀ i, u * w i = w i ∧ w i * u = w i) ∧
      (Ideal.span {∑ i, w i} : Ideal S) = ⨆ i, (Ideal.span {e i} : Ideal S) := by
  classical
  set K : Ideal S := ⨆ i, (Ideal.span {e i} : Ideal S) with hK
  have hKspan : K = Ideal.span (Set.range e) := by
    rw [hK, ← Submodule.span_iUnion]
    congr 1
    ext x
    simp [eq_comm]
  have hKfg : K.FG := by
    rw [hKspan]
    exact Submodule.fg_span (Set.finite_range e)
  obtain ⟨P₀, hP₀, hP₀eq⟩ := exists_isIdempotentElem_span_eq_of_fg hreg K hKfg
  have hKu : K ≤ Ideal.span {u} := iSup_le fun i =>
    DartLean.BezoutKasch.span_le_span_of_mul_eq (heu i)
  have hP₀u : P₀ * u = P₀ := (TauCeti.mem_span_singleton_iff_mul_eq_self hu).mp
    (hKu (hP₀eq.symm ▸ Ideal.mem_span_singleton_self P₀))
  set P : S := u * P₀ with hPdef
  have hP : IsIdempotentElem P := by
    change u * P₀ * (u * P₀) = u * P₀
    rw [show u * P₀ * (u * P₀) = u * (P₀ * u) * P₀ by noncomm_ring, hP₀u, mul_assoc, hP₀.eq]
  have huP : u * P = P := by rw [hPdef, ← mul_assoc, hu.eq]
  have hPu : P * u = P := by rw [hPdef, mul_assoc, hP₀u]
  have hPeq : (Ideal.span {P} : Ideal S) = K := by
    rw [hP₀eq]
    refine le_antisymm (DartLean.BezoutKasch.span_le_span_of_mul_eq (by rw [hPdef, mul_assoc, hP₀.eq]))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    exact Ideal.mem_span_singleton'.mpr ⟨P₀, by rw [hPdef, ← mul_assoc, hP₀u, hP₀.eq]⟩
  have hPmem : P ∈ ⨆ i, (Ideal.span {e i} : Ideal S) := by
    rw [← hK, ← hPeq]
    exact Ideal.mem_span_singleton_self P
  have hlsum : P ∈ LinearMap.range
      (DFinsupp.lsum ℕ (fun i : Fin k => (Ideal.span {e i} : Ideal S).subtype)) := by
    rw [← Submodule.iSup_eq_range_dfinsupp_lsum]
    exact hPmem
  obtain ⟨f, hf⟩ := hlsum
  have hlsum_eq : ∀ g : Π₀ i : Fin k, (Ideal.span {e i} : Ideal S),
      DFinsupp.lsum ℕ (fun i : Fin k => (Ideal.span {e i} : Ideal S).subtype) g =
      ∑ i : Fin k, (g i : S) := fun g => by
    rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have hg0 : g i = 0 := DFinsupp.notMem_support_iff.mp hi
    simp [hg0]
  set w : Fin k → S := fun i => u * (f i : S) with hwdef
  have hwmem : ∀ i, w i ∈ (Ideal.span {e i} : Ideal S) := fun i =>
    Ideal.mul_mem_left _ u (f i).property
  have hwe : ∀ i, w i * e i = w i := fun i =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self (he i)).mp (hwmem i)
  have huw : ∀ i, u * w i = w i := fun i => by rw [hwdef, ← mul_assoc, hu.eq]
  have hwu : ∀ i, w i * u = w i := fun i => by rw [← hwe i, mul_assoc, heu i]
  have hwsum : ∑ i, w i = P := by
    rw [← huP, ← hf, hlsum_eq f, Finset.mul_sum]
  have hew_all : ∀ i j, e i * w j = if j = i then e i else 0 := by
    intro i
    have heiP : e i * P = e i := (TauCeti.mem_span_singleton_iff_mul_eq_self hP).mp
      (hPeq.symm ▸ Ideal.mem_iSup_of_mem i (Ideal.mem_span_singleton_self _))
    let g : Π₀ j : Fin k, (Ideal.span {e j} : Ideal S) :=
      DFinsupp.equivFunOnFintype.symm fun j =>
        ⟨e i * w j - if j = i then e i else 0, by
          refine Submodule.sub_mem _ (Ideal.mul_mem_left _ (e i) (hwmem j)) ?_
          split_ifs with hji
          · subst hji; exact Ideal.mem_span_singleton_self _
          · exact Submodule.zero_mem _⟩
    have hg0 : DFinsupp.lsum ℕ (fun j : Fin k => (Ideal.span {e j} : Ideal S).subtype) g = 0 := by
      rw [hlsum_eq g]
      change ∑ j : Fin k, (e i * w j - if j = i then e i else 0) = 0
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hwsum, heiP, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ i), sub_self]
    have hge : g = 0 := hind.dfinsupp_lsum_injective (hg0.trans (map_zero _).symm)
    intro j
    have hj := congrArg (fun x => (x j : S)) hge
    exact sub_eq_zero.mp hj
  refine ⟨w, fun i => ?_, fun i j hij => ?_, fun i => ⟨hwe i, by simpa using hew_all i i⟩,
    fun i => ⟨huw i, hwu i⟩, by rw [hwsum]; exact hPeq⟩
  · change w i * w i = w i
    calc w i * w i = (w i * e i) * w i := by rw [hwe i]
      _ = w i * (e i * w i) := by rw [mul_assoc]
      _ = w i * e i := by rw [hew_all i i, ite_eq_left rfl]
      _ = w i := hwe i
  · calc w i * w j = (w i * e i) * w j := by rw [hwe i]
      _ = w i * (e i * w j) := by rw [mul_assoc]
      _ = 0 := by rw [hew_all i j, ite_eq_right hij.symm, mul_zero]

/-- Two-sided ideal membership from `CopiesEmbeds 1 r k b`: `r ∈ TwoSidedIdeal.span {b}`. -/
private theorem mem_twoSidedIdeal_span_of_copiesEmbeds {k : ℕ} {r b : R}
    (h : CopiesEmbeds 1 r k b) : r ∈ TwoSidedIdeal.span ({b} : Set R) := by
  obtain ⟨A, B, hA, -, hAB⟩ := h
  have h1 := congrFun (congrFun hAB 0) 0
  rw [Matrix.mul_apply, Matrix.diagonal_apply_eq] at h1
  rw [← h1]
  refine Submodule.sum_mem (TwoSidedIdeal.span ({b} : Set R)).asIdeal fun j _ => ?_
  rw [← (hA 0 j).2]
  exact (TwoSidedIdeal.span ({b} : Set R)).mul_mem_right _ (B j 0)
    ((TwoSidedIdeal.span ({b} : Set R)).mul_mem_left (A 0 j) b
      (TwoSidedIdeal.subset_span (Set.mem_singleton b)))

end Helpers

/-! ## Section 1: Goodearl Prop. 5.9 — simple unit-regular rings have no uncountable independent family -/

section Goodearl59

variable {S : Type u} [Ring S]

/-- **Goodearl, *Von Neumann Regular Rings*, Prop. 5.9**: a simple unit-regular ring has no
uncountable independent family of nonzero left ideals. -/
theorem no_uncountable_indep_of_simple_unitRegular (hsim : IsSimpleRing S)
    (hur : IsUnitRegular S) {ι : Type*} (L : ι → Ideal S) (hind : iSupIndep L)
    (hne : ∀ i, L i ≠ ⊥) : Countable ι := by
  classical
  have hreg : IsVonNeumannRegular S := isVonNeumannRegular_of_isUnitRegular hur
  have : IsSimpleRing S := hsim
  have hnt : Nontrivial S := inferInstance
  have hex : ∀ i, ∃ e : S, IsIdempotentElem e ∧ e ≠ 0 ∧ (Ideal.span {e} : Ideal S) ≤ L i := by
    intro i
    obtain ⟨x, hxL, hx0⟩ := (Submodule.ne_bot_iff (L i)).mp (hne i)
    obtain ⟨e, he, hxe, -, hspan⟩ := exists_isIdempotentElem_span_singleton_eq hreg x
    refine ⟨e, he, fun h0 => hx0 ?_, ?_⟩
    · rw [h0, mul_zero] at hxe; exact hxe.symm
    · rw [← hspan, Ideal.span_le, Set.singleton_subset_iff]
      exact hxL
  choose e he he0 heL using hex
  have hcov : ∀ i, ∃ n : ℕ, CopiesEmbeds 1 (1 : S) n (e i) := fun i =>
    let ⟨n, _, h⟩ := exists_copiesEmbeds_one_of_ne_zero hsim (he i) (he0 i)
    ⟨n, h⟩
  let X : ℕ → Set ι := fun n => {i : ι | CopiesEmbeds 1 (1 : S) n (e i)}
  have hfin : ∀ n : ℕ, (X n).Finite := by
    intro n
    by_contra hinf
    obtain ⟨F, hFX, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
    let σ : Fin (n + 1) ↪ ι := (F.equivFinOfCardEq hFcard).symm.toEmbedding.trans
      (Function.Embedding.subtype _)
    have hσX : ∀ k : Fin (n + 1), CopiesEmbeds 1 (1 : S) n (e (σ k)) := fun k =>
      hFX ((F.equivFinOfCardEq hFcard).symm k).property
    have hσind : iSupIndep fun k : Fin (n + 1) => (Ideal.span {e (σ k)} : Ideal S) := by
      have hind' : iSupIndep fun i => (Ideal.span {e i} : Ideal S) := hind.mono heL
      exact hind'.comp σ.injective
    obtain ⟨w, hwi, hwo, hwe, -, -⟩ := exists_orthogonal_of_iSupIndep_span hreg
      (fun k => he (σ k)) hσind IsIdempotentElem.one (fun _ => mul_one _)
    choose A B hA hB hAB using hσX
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) S := Matrix.of fun k j =>
      if hj : j.val < n then A k 0 ⟨j.val, hj⟩ * w k else 0
    let N : Matrix (Fin (n + 1)) (Fin (n + 1)) S := Matrix.of fun j k =>
      if hj : j.val < n then w k * B k ⟨j.val, hj⟩ 0 else 0
    have hMN : M * N = 1 := by
      ext k₁ k₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hterm : ∀ j : Fin (n + 1), M k₁ j * N j k₂ =
          if hj : j.val < n then
            (A k₁ 0 ⟨j.val, hj⟩ * w k₁) * (w k₂ * B k₂ ⟨j.val, hj⟩ 0)
          else 0 := fun j => by
        dsimp only [M, N, Matrix.of_apply]
        split_ifs <;> simp
      simp_rw [hterm]
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ (Fin.last n).val < n := by simp
      rw [dite_eq_right hlast, add_zero]
      have hcast : ∀ j : Fin n, (Fin.castSucc j).val < n := fun j => j.isLt
      simp_rw [dite_eq_left (hcast _)]
      by_cases h12 : k₁ = k₂
      · subst h12
        rw [ite_eq_left rfl]
        have hsum : (∑ j : Fin n,
              (A k₁ 0 ⟨(Fin.castSucc j).val, hcast j⟩ * w k₁) *
                (w k₁ * B k₁ ⟨(Fin.castSucc j).val, hcast j⟩ 0)) =
            (A k₁ * B k₁) 0 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : (⟨(Fin.castSucc j).val, hcast j⟩ : Fin n) = j := Fin.ext rfl
          rw [hj]
          calc (A k₁ 0 j * w k₁) * (w k₁ * B k₁ j 0)
              = A k₁ 0 j * (w k₁ * w k₁) * B k₁ j 0 := by noncomm_ring
            _ = (A k₁ 0 j * e (σ k₁)) * w k₁ * B k₁ j 0 := by rw [(hwi k₁).eq, (hA k₁ 0 j).2]
            _ = A k₁ 0 j * (e (σ k₁) * w k₁) * B k₁ j 0 := by noncomm_ring
            _ = A k₁ 0 j * B k₁ j 0 := by rw [(hwe k₁).2, (hA k₁ 0 j).2]
        rw [hsum, hAB k₁, Matrix.diagonal_apply_eq]
      · rw [ite_eq_right h12]
        refine Finset.sum_eq_zero fun j _ => ?_
        calc (A k₁ 0 ⟨(Fin.castSucc j).val, hcast j⟩ * w k₁) *
              (w k₂ * B k₂ ⟨(Fin.castSucc j).val, hcast j⟩ 0)
            = A k₁ 0 ⟨(Fin.castSucc j).val, hcast j⟩ * (w k₁ * w k₂) *
                B k₂ ⟨(Fin.castSucc j).val, hcast j⟩ 0 := by noncomm_ring
          _ = 0 := by rw [hwo k₁ k₂ h12, mul_zero, zero_mul]
    have hdfM : IsDedekindFiniteMonoid (Matrix (Fin (n + 1)) (Fin (n + 1)) S) :=
      isDedekindFinite_of_isUnitRegular (MP_2_P_13 (n + 1) (Nat.succ_pos n) hur)
    have hNM : N * M = 1 := hdfM.mul_eq_one_symm hMN
    have hlast := congrFun (congrFun hNM (Fin.last n)) (Fin.last n)
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hlast
    have h0 : ∑ k : Fin (n + 1), N (Fin.last n) k * M k (Fin.last n) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [N]
    exact zero_ne_one (h0.symm.trans hlast)
  have hunion : (⋃ n : ℕ, X n) = Set.univ := by
    ext i
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, X, Set.mem_ofPred_eq]
    exact hcov i
  have hcnt_univ : (Set.univ : Set ι).Countable := by
    rw [← hunion]
    exact Set.countable_iUnion fun n => (hfin n).countable
  exact Set.countable_univ_iff.mp hcnt_univ

end Goodearl59

/-! ## Section 2: Goodearl Prop. 9.31 & Thm. 9.32 / Prop. 10.26 -/

section Goodearl931

variable {R : Type u} [Ring R]

/-- **Gram–Schmidt orthogonalization** of a countable sequence in a von Neumann regular ring:
any `c : ℕ → S` has an orthogonal sequence of idempotents `d : ℕ → S` with the same ideal
supremum `⨆ n, S (d n) = ⨆ n, S (c n)`. -/
private theorem exists_orthogonal_span_eq {S : Type*} [Ring S] (hreg : IsVonNeumannRegular S)
    (c : ℕ → S) :
    ∃ d : ℕ → S, OrthogonalIdempotents d ∧
      (⨆ n, (Ideal.span {d n} : Ideal S)) = ⨆ n, (Ideal.span {c n} : Ideal S) := by
  classical
  have hstep : ∀ (n : ℕ) (E : S), ∃ d : S,
      IsIdempotentElem E →
        IsIdempotentElem d ∧ E * d = 0 ∧ d * E = 0 ∧
        (Ideal.span {E + d} : Ideal S) = Ideal.span {E} ⊔ Ideal.span {c n} := by
    intro n E
    by_cases hE : IsIdempotentElem E
    · obtain ⟨F, hF, hFeq⟩ := exists_isIdempotentElem_span_eq_of_fg hreg
        ((Ideal.span {E} : Ideal S) ⊔ Ideal.span {c n})
        ((Submodule.fg_span_singleton E).sup (Submodule.fg_span_singleton (c n)))
      have hEF : E * F = E := (TauCeti.mem_span_singleton_iff_mul_eq_self hF).mp
        (hFeq.symm ▸ Submodule.mem_sup_left (Ideal.mem_span_singleton_self E))
      set d : S := F - F * E with hddef
      have hd : IsIdempotentElem d := by
        change (F - F * E) * (F - F * E) = F - F * E
        calc (F - F * E) * (F - F * E)
            = F * F - F * F * E - F * (E * F) + F * (E * F) * E := by noncomm_ring
          _ = F - F * E - F * E + F * E * E := by rw [hF.eq, hEF]
          _ = F - F * E := by rw [mul_assoc, hE.eq]; abel
      have hEd : E * d = 0 := by rw [hddef, mul_sub, ← mul_assoc, hEF, hE.eq, sub_self]
      have hdE : d * E = 0 := by rw [hddef, sub_mul, mul_assoc, hE.eq, sub_self]
      have hEdF : (E + d) * F = E + d := by
        rw [hddef, add_mul, sub_mul, hEF, hF.eq, mul_assoc, hEF]
      have hFEd : F * (E + d) = F := by
        rw [hddef, mul_add, mul_sub, ← mul_assoc, hF.eq]; abel
      have hspan : (Ideal.span {E + d} : Ideal S) = Ideal.span {F} :=
        le_antisymm (DartLean.BezoutKasch.span_le_span_of_mul_eq hEdF)
          (DartLean.BezoutKasch.span_le_span_of_mul_eq hFEd)
      exact ⟨d, fun _ => ⟨hd, hEd, hdE, hspan.trans hFeq.symm⟩⟩
    · exact ⟨0, fun h => absurd h hE⟩
  choose D hD using hstep
  let E : ℕ → S := fun n => Nat.rec 0 (fun k Ek => Ek + D k Ek) n
  have hE0 : E 0 = 0 := rfl
  have hEs : ∀ n, E (n + 1) = E n + D n (E n) := fun _ => rfl
  set d : ℕ → S := fun n => D n (E n) with hddef
  have key : ∀ n, IsIdempotentElem (E n) ∧
      (Ideal.span {E n} : Ideal S) = ⨆ i < n, (Ideal.span {c i} : Ideal S) ∧
      (∀ i < n, d i * E n = d i ∧ E n * d i = d i) ∧
      (∀ i < n, IsIdempotentElem (d i)) ∧
      (∀ i < n, ∀ j < n, i ≠ j → d i * d j = 0) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by rw [hE0]; exact IsIdempotentElem.zero, ?_, by simp, by simp, by simp⟩
      simp [hE0]
    | succ n ih =>
      obtain ⟨hEi, hEspan, hdE, hidem, horth⟩ := ih
      obtain ⟨hdn, hEdn, hdnE, hspan'⟩ := hD n (E n) hEi
      change IsIdempotentElem (d n) at hdn
      change E n * d n = 0 at hEdn
      change d n * E n = 0 at hdnE
      change (Ideal.span {E n + d n} : Ideal S) = Ideal.span {E n} ⊔ Ideal.span {c n} at hspan'
      have hin : ∀ i < n, d i * d n = 0 := fun i hi => by
        rw [← (hdE i hi).1, mul_assoc, hEdn, mul_zero]
      have hni : ∀ i < n, d n * d i = 0 := fun i hi => by
        rw [← (hdE i hi).2, ← mul_assoc, hdnE, zero_mul]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change E (n + 1) * E (n + 1) = E (n + 1)
        rw [hEs]
        change (E n + d n) * (E n + d n) = E n + d n
        rw [add_mul, mul_add, mul_add, hEi.eq, hEdn, hdnE, hdn.eq, add_zero, zero_add]
      · rw [hEs]
        change (Ideal.span {E n + d n} : Ideal S) = _
        rw [hspan', hEspan]
        refine le_antisymm (sup_le (iSup₂_le fun i hi => le_iSup₂_of_le i (Nat.lt_succ_of_lt hi) le_rfl)
            (le_iSup₂_of_le n (Nat.lt_succ_self n) le_rfl)) ?_
        refine iSup₂_le fun i hi => ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact (le_iSup₂_of_le i hi (le_rfl : (Ideal.span {c i} : Ideal S) ≤ _)).trans le_sup_left
        · exact le_sup_right
      · intro i hi
        rw [hEs]
        change d i * (E n + d n) = d i ∧ (E n + d n) * d i = d i
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · rw [mul_add, add_mul, (hdE i hi).1, (hdE i hi).2, hin i hi, hni i hi, add_zero]
          exact ⟨rfl, rfl⟩
        · rw [mul_add, add_mul, hdnE, hEdn, hdn.eq, zero_add]
          exact ⟨rfl, rfl⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact hidem i hi
        · exact hdn
      · intro i hi j hj hij
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact horth i hi j hj hij
          · exact hin i hi
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hni j hj
          · exact absurd rfl hij
  have hE_sum : ∀ n, (Ideal.span {E n} : Ideal S) ≤ ⨆ i, (Ideal.span {d i} : Ideal S) := by
    intro n
    induction n with
    | zero => rw [hE0]; simp
    | succ n ih =>
      rw [hEs]
      change (Ideal.span {E n + d n} : Ideal S) ≤ _
      rw [Ideal.span_singleton_le_iff_mem]
      exact Submodule.add_mem _ (ih (Ideal.mem_span_singleton_self _))
        (Ideal.mem_iSup_of_mem n (Ideal.mem_span_singleton_self _))
  refine ⟨d, ⟨fun n => (key (n + 1)).2.2.2.1 n (Nat.lt_succ_self n), fun i j hij =>
    (key (max i j + 1)).2.2.2.2 i (by omega) j (by omega) hij⟩, le_antisymm ?_ ?_⟩
  · refine iSup_le fun n => ?_
    have hdn : (Ideal.span {d n} : Ideal S) ≤ Ideal.span {E (n + 1)} :=
      DartLean.BezoutKasch.span_le_span_of_mul_eq ((key (n + 1)).2.2.1 n (Nat.lt_succ_self n)).1
    rw [(key (n + 1)).2.1] at hdn
    exact hdn.trans (iSup₂_le fun i _ => le_iSup (fun m => (Ideal.span {c m} : Ideal S)) i)
  · refine iSup_le fun n => ?_
    have hcn : (Ideal.span {c n} : Ideal S) ≤ Ideal.span {E (n + 1)} := by
      rw [(key (n + 1)).2.1]
      exact le_iSup₂_of_le n (Nat.lt_succ_self n) le_rfl
    exact hcn.trans (hE_sum (n + 1))

/-- **Goodearl, *Von Neumann Regular Rings*, Prop. 9.31**: if `R` is von Neumann regular and left
self-injective and `R ⧸ I` has no uncountable independent family of nonzero left ideals, then
`R ⧸ I` is left self-injective. -/
theorem injective_quotient_of_no_uncountable_indep (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (I : TwoSidedIdeal R)
    (hcnt : ∀ (ι : Type u) (L : ι → Ideal I.ringCon.Quotient),
      iSupIndep L → (∀ i, L i ≠ ⊥) → Countable ι) :
    Module.Injective I.ringCon.Quotient I.ringCon.Quotient := by
  classical
  let S := I.ringCon.Quotient
  let π : R →+* S := I.ringCon.mk'
  have hπ : Function.Surjective π := I.ringCon.mk'_surjective
  have hregS : IsVonNeumannRegular S := fun s => by
    obtain ⟨r, rfl⟩ := hπ s
    obtain ⟨y, hy⟩ := hreg r
    exact ⟨π y, by rw [← map_mul, ← map_mul, ← hy]⟩
  have hnsS : IsLeftNonsingular S := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hregS
  refine Module.Baer.injective fun K f => ?_
  let Cand : Ideal S → Prop := fun J =>
    J ≠ ⊥ ∧ J ≤ K ∧ ∃ x : S, J = Ideal.span {x}
  let 𝒮 : Set (Set (Ideal S)) := {𝓕 | (∀ J ∈ 𝓕, Cand J) ∧ sSupIndep 𝓕}
  obtain ⟨𝓕, h𝓕max⟩ := zorn_subset 𝒮 (fun ch hch hchain =>
    ⟨⋃₀ ch, ⟨fun J hJ => by
      obtain ⟨A, hA, hJA⟩ := hJ
      exact (hch hA).1 J hJA, iSupIndep_sUnion_of_directed hchain.directedOn
        fun A hA => (hch hA).2⟩, fun A hA => Set.subset_sUnion_of_mem hA⟩)
  have h𝓕 : 𝓕 ∈ 𝒮 := h𝓕max.prop
  set N : Ideal S := sSup 𝓕 with hNdef
  have hNK : N ≤ K := sSup_le fun J hJ => (h𝓕.1 J hJ).2.1
  have hess : IsEssentialIn N K := by
    refine ⟨hNK, fun L hLK hL0 => ?_⟩
    by_contra hNL
    obtain ⟨x, hxL, hx0⟩ := (Submodule.ne_bot_iff L).mp hL0
    have hJ0 : (Ideal.span {x} : Ideal S) ≠ ⊥ := by
      simpa [Ideal.span_singleton_eq_bot] using hx0
    have hJL : (Ideal.span {x} : Ideal S) ≤ L :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxL)
    have hdisj : Disjoint (Ideal.span {x} : Ideal S) N := by
      rw [disjoint_iff, eq_bot_iff]
      exact (inf_le_inf_right N hJL).trans (by rw [inf_comm, hNL])
    have hins : insert (Ideal.span {x} : Ideal S) 𝓕 ∈ 𝒮 := by
      refine ⟨fun J hJ => ?_, sSupIndep_insert_of_disjoint h𝓕.2 hdisj⟩
      rcases Set.mem_insert_iff.mp hJ with rfl | hJ
      · exact ⟨hJ0, hJL.trans hLK, x, rfl⟩
      · exact h𝓕.1 J hJ
    have hmem : (Ideal.span {x} : Ideal S) ∈ 𝓕 :=
      h𝓕max.2 hins (Set.subset_insert _ 𝓕) (Set.mem_insert _ 𝓕)
    have hle : (Ideal.span {x} : Ideal S) ≤ N ⊓ L := le_inf (le_sSup hmem) hJL
    rw [hNL] at hle
    exact hJ0 (le_bot_iff.mp hle)
  obtain ⟨c, hc⟩ : ∃ c : S, ∀ y (hy : y ∈ N), y * c = f ⟨y, hNK hy⟩ := by
    by_cases hne : 𝓕.Nonempty
    · have hcnt𝓕 : Countable ↥𝓕 :=
        hcnt ↥𝓕 Subtype.val ((sSupIndep_iff 𝓕).mp h𝓕.2) fun J => (h𝓕.1 J.val J.property).1
      have : Nonempty ↥𝓕 := hne.to_subtype
      obtain ⟨enum, henum⟩ := exists_surjective_nat ↥𝓕
      choose gen hgen using fun J : ↥𝓕 => (h𝓕.1 J.val J.property).2.2
      let c_seq : ℕ → S := fun n => gen (enum n)
      obtain ⟨d, hd, hdeq⟩ := exists_orthogonal_span_eq hregS c_seq
      have hNeq : (⨆ n, (Ideal.span {d n} : Ideal S)) = N := by
        rw [hdeq, hNdef]
        refine le_antisymm (iSup_le fun n => ?_) (sSup_le fun J hJ => ?_)
        · rw [← hgen (enum n)]
          exact le_sSup (enum n).property
        · obtain ⟨n, hn⟩ := henum ⟨J, hJ⟩
          have hJn : J = Ideal.span {c_seq n} := by
            have h1 := hgen (enum n)
            change (enum n).val = Ideal.span {c_seq n} at h1
            rw [hn] at h1
            exact h1
          rw [hJn]
          exact le_iSup (fun m => (Ideal.span {c_seq m} : Ideal S)) n
      have hdK : ∀ n, d n ∈ K := fun n =>
        hNK (hNeq ▸ Ideal.mem_iSup_of_mem n (Ideal.mem_span_singleton_self (d n)))
      obtain ⟨e, he, hπe⟩ := OrthLift.exists_orthogonal_lift hreg π hπ hd
      choose a ha using fun n => hπ (f ⟨d n, hdK n⟩)
      obtain ⟨r, hr⟩ := SelfInjOrth.exists_interpolate hinj he a
      refine ⟨π r, fun y hy => ?_⟩
      have hdn : ∀ n, d n * π r = f ⟨d n, hdK n⟩ := fun n => by
        calc d n * π r = π (e n * r) := by rw [map_mul, hπe]
          _ = π (e n * a n) := by rw [hr n]
          _ = d n * f ⟨d n, hdK n⟩ := by rw [map_mul, hπe, ha n]
          _ = f (d n • ⟨d n, hdK n⟩) := by rw [map_smul, smul_eq_mul]
          _ = f ⟨d n, hdK n⟩ := by
              congr 1
              exact Subtype.ext (hd.idem n).eq
      let Good : Ideal S :=
        { carrier := {y : S | ∃ hy : y ∈ K, y * π r = f ⟨y, hy⟩}
          zero_mem' := ⟨K.zero_mem, by change 0 * π r = f 0; rw [zero_mul, map_zero]⟩
          add_mem' := fun {x y} ⟨hxK, hx⟩ ⟨hyK, hy⟩ => ⟨K.add_mem hxK hyK, by
            change (x + y) * π r = f (⟨x, hxK⟩ + ⟨y, hyK⟩)
            rw [add_mul, map_add, hx, hy]⟩
          smul_mem' := fun s {x} ⟨hxK, hx⟩ => ⟨K.smul_mem s hxK, by
            change (s * x) * π r = f (s • ⟨x, hxK⟩)
            rw [mul_assoc, map_smul, smul_eq_mul, hx]⟩ }
      have hNle : N ≤ Good := by
        rw [← hNeq]
        refine iSup_le fun n => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ⟨hdK n, hdn n⟩)
      exact (hNle hy).2
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, fun y hy => ?_⟩
      have hy0 : y = 0 := by simpa [hNdef, hne] using hy
      subst hy0
      change 0 * 0 = f 0
      rw [mul_zero, map_zero]
  refine ⟨LinearMap.toSpanSingleton S S c, fun x hx => ?_⟩
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul]
  set z : S := x * c - f ⟨x, hx⟩ with hzdef
  have hE : IsEssential (Submodule.comap (LinearMap.toSpanSingleton S S x) N) :=
    isEssential_comap_of_isEssentialIn (LinearMap.toSpanSingleton S S x) hess
      (fun s => K.smul_mem s hx)
  have hz0 : z = 0 := hnsS z (IsEssential.mono (fun s hs => by
    rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul] at hs
    simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq, hzdef, mul_sub]
    have h1 := hc (s * x) hs
    have h2 : s * f ⟨x, hx⟩ = f ⟨s * x, hNK hs⟩ := by
      rw [← smul_eq_mul, ← map_smul]; rfl
    rw [← mul_assoc, h1, h2, sub_self]) hE)
  exact sub_eq_zero.mp hz0

/-- **Goodearl, *Von Neumann Regular Rings*, Thm. 9.32 & Prop. 10.26**: for a directly finite,
von Neumann regular, left self-injective ring `R` and any maximal two-sided ideal `M`, the
quotient `R ⧸ M` is simple, von Neumann regular, directly finite, and left self-injective. -/
theorem maximal_quotient_isSimple_regular_df_injective (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    (M : TwoSidedIdeal R) (hM : IsCoatom M) :
    IsSimpleRing M.ringCon.Quotient ∧ IsVonNeumannRegular M.ringCon.Quotient ∧
      IsDedekindFiniteMonoid M.ringCon.Quotient ∧
      Module.Injective M.ringCon.Quotient M.ringCon.Quotient := by
  have hsim : IsSimpleRing M.ringCon.Quotient :=
    TwoSidedIdeal.isSimpleRing_ringCon_quotient_of_isCoatom hM
  have hurR : IsUnitRegular R := isUnitRegular_of_regular_injective_df hreg hinj hdf
  have hurM : IsUnitRegular M.ringCon.Quotient :=
    hurR.surjective M.ringCon.mk' M.ringCon.mk'_surjective
  have hregM : IsVonNeumannRegular M.ringCon.Quotient := isVonNeumannRegular_of_isUnitRegular hurM
  have hdfM : IsDedekindFiniteMonoid M.ringCon.Quotient := isDedekindFinite_of_isUnitRegular hurM
  have hinjM : Module.Injective M.ringCon.Quotient M.ringCon.Quotient :=
    injective_quotient_of_no_uncountable_indep hreg hinj M fun ι L hind hne =>
      no_uncountable_indep_of_simple_unitRegular hsim hurM L hind hne
  exact ⟨hsim, hregM, hdfM, hinjM⟩

end Goodearl931

/-! ## Section 3: General comparability, peeling, and maximal `k`-tuple decompositions -/

section ComparisonAndDecomp

variable {R : Type u} [Ring R]

/-- Every central element of `M₂(R)` is a scalar matrix with a central diagonal entry. -/
private theorem exists_scalar_of_mem_center_matrix2 {U : Matrix (Fin 2) (Fin 2) R}
    (hU : U ∈ Set.center (Matrix (Fin 2) (Fin 2) R)) :
    ∃ u : R, u ∈ Set.center R ∧ U = Matrix.diagonal (fun _ => u) := by
  have hcomm := Semigroup.mem_center_iff.mp hU
  have h01 : U 0 1 = 0 := by
    have h := congrFun (congrFun (hcomm (Matrix.single (0 : Fin 2) 0 1)) 0) 1
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
    simpa using h
  have h10 : U 1 0 = 0 := by
    have h := congrFun (congrFun (hcomm (Matrix.single (1 : Fin 2) 1 1)) 1) 0
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
    simpa using h
  have h0011 : U 0 0 = U 1 1 := by
    have h := congrFun (congrFun (hcomm (Matrix.single (0 : Fin 2) 1 1)) 0) 1
    simp only [Matrix.single_mul_apply_same, Matrix.mul_single_apply_same, one_mul, mul_one] at h
    exact h.symm
  refine ⟨U 0 0, Semigroup.mem_center_iff.mpr fun r => ?_, ?_⟩
  · have h := congrFun (congrFun (hcomm (Matrix.single (0 : Fin 2) 0 r)) 0) 0
    simp only [Matrix.single_mul_apply_same, Matrix.mul_single_apply_same] at h
    exact h
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, h0011]

/-- **Goodearl, Thm. 9.14 for arbitrary (not necessarily disjoint) idempotents**: in a regular
left self-injective ring, for any idempotents `e, k` there is a central idempotent `u` with
`R (1 - u) e ≲ R (1 - u) k` and `R u k ≲ R u e`. -/
private theorem exists_central_comparison_any (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) {e k : R} (he : IsIdempotentElem e) (hk : IsIdempotentElem k) :
    ∃ u : R, IsIdempotentElem u ∧ u ∈ Set.center R ∧
      Embeds ((1 - u) * e) ((1 - u) * k) ∧ Embeds (u * k) (u * e) := by
  let S := Matrix (Fin 2) (Fin 2) R
  have hregS : IsVonNeumannRegular S := MP_2_P_14 2 (by decide) hreg
  have hinjS : Module.Injective S S := Corner.injective_matrix_of_index (0 : Fin 2) hinj
  have hcsS : IsCSRing S := isCSRing_of_injective hinjS
  have hnsS : IsLeftNonsingular S := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hregS
  let E : S := Matrix.single (0 : Fin 2) 0 e
  let K : S := Matrix.single (1 : Fin 2) 1 k
  have hE : IsIdempotentElem E := isIdempotentElem_single he
  have hK : IsIdempotentElem K := isIdempotentElem_single hk
  have hKE : K * E = 0 := single_mul_single_eq_zero (by decide) k e
  have hdisj : Disjoint (Ideal.span {E} : Ideal S) (Ideal.span {K}) :=
    disjoint_span_of_mul_eq_zero hE hK hKE
  obtain ⟨U, hU, hUc, hEmb1, hEmb2⟩ := exists_central_comparison hregS hcsS hnsS hE hK hdisj
  obtain ⟨u, huc, rfl⟩ := exists_scalar_of_mem_center_matrix2 hUc
  have hu : IsIdempotentElem u := by
    have h := congrFun (congrFun hU.eq 0) 0
    rw [Matrix.diagonal_mul_diagonal] at h
    simpa [IsIdempotentElem] using h
  have hdiag_mul_single : ∀ (c x : R) (i : Fin 2),
      Matrix.diagonal (fun _ : Fin 2 => c) * Matrix.single i i x = Matrix.single i i (c * x) := by
    intro c x i
    ext a b
    rw [Matrix.diagonal_mul]
    fin_cases a <;> fin_cases b <;> fin_cases i <;> simp
  have h1u : (1 : S) - Matrix.diagonal (fun _ : Fin 2 => u) =
      Matrix.diagonal (fun _ : Fin 2 => 1 - u) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S]
  rw [h1u, hdiag_mul_single, hdiag_mul_single] at hEmb1
  rw [hdiag_mul_single, hdiag_mul_single] at hEmb2
  have hdesc01 : ∀ {a b : R},
      Embeds (Matrix.single (0 : Fin 2) 0 a : S) (Matrix.single 1 1 b) → Embeds a b := by
    rintro a b ⟨A, B, h1, h2, h3, h4, h5⟩
    refine ⟨A 0 1, B 1 0, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Matrix.single_mul_apply_same] using congrFun (congrFun h1 0) 1
    · simpa [Matrix.mul_single_apply_same] using congrFun (congrFun h2 0) 1
    · simpa [Matrix.single_mul_apply_same] using congrFun (congrFun h3 1) 0
    · simpa [Matrix.mul_single_apply_same] using congrFun (congrFun h4 1) 0
    · have h00 : A 0 0 = 0 := by
        have h := congrFun (congrFun h2 0) 0
        rw [Matrix.mul_apply, Fin.sum_univ_two] at h
        simpa using h.symm
      have h := congrFun (congrFun h5 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, h00, zero_mul, zero_add] at h
      simpa using h
  have hdesc10 : ∀ {a b : R},
      Embeds (Matrix.single (1 : Fin 2) 1 a : S) (Matrix.single 0 0 b) → Embeds a b := by
    rintro a b ⟨A, B, h1, h2, h3, h4, h5⟩
    refine ⟨A 1 0, B 0 1, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Matrix.single_mul_apply_same] using congrFun (congrFun h1 1) 0
    · simpa [Matrix.mul_single_apply_same] using congrFun (congrFun h2 1) 0
    · simpa [Matrix.single_mul_apply_same] using congrFun (congrFun h3 0) 1
    · simpa [Matrix.mul_single_apply_same] using congrFun (congrFun h4 0) 1
    · have h11 : A 1 1 = 0 := by
        have h := congrFun (congrFun h2 1) 1
        rw [Matrix.mul_apply, Fin.sum_univ_two] at h
        simpa using h.symm
      have h := congrFun (congrFun h5 1) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, h11, zero_mul, add_zero] at h
      simpa using h
  exact ⟨u, hu, huc, hdesc01 hEmb1, hdesc10 hEmb2⟩

/-- Combining `CopiesEmbeds 1 (c₁ * r) m b` and `CopiesEmbeds 1 (c₂ * r) m b` across two
orthogonal central idempotents `c₁, c₂` preserves the multiplicity `m`. -/
private theorem copiesEmbeds_central_orth_add {c₁ c₂ r b : R} {m : ℕ}
    (hc₁ : IsIdempotentElem c₁) (hc₁c : c₁ ∈ Set.center R)
    (hc₂ : IsIdempotentElem c₂) (hc₂c : c₂ ∈ Set.center R)
    (horth : c₁ * c₂ = 0)
    (h₁ : CopiesEmbeds 1 (c₁ * r) m b) (h₂ : CopiesEmbeds 1 (c₂ * r) m b) :
    CopiesEmbeds 1 ((c₁ + c₂) * r) m b := by
  have hcomm₁ := Semigroup.mem_center_iff.mp hc₁c
  have hcomm₂ := Semigroup.mem_center_iff.mp hc₂c
  have h21 : c₂ * c₁ = 0 := (hcomm₁ c₂).trans horth
  obtain ⟨A₁, B₁, hA₁, hB₁, hAB₁⟩ := h₁
  obtain ⟨A₂, B₂, hA₂, hB₂, hAB₂⟩ := h₂
  have hc₁A₁ : ∀ i j, c₁ * A₁ i j = A₁ i j := fun i j => by
    calc c₁ * A₁ i j = c₁ * (c₁ * r * A₁ i j) := by rw [(hA₁ i j).1]
      _ = (c₁ * c₁) * r * A₁ i j := by noncomm_ring
      _ = A₁ i j := by rw [hc₁.eq, (hA₁ i j).1]
  have hc₂A₂ : ∀ i j, c₂ * A₂ i j = A₂ i j := fun i j => by
    calc c₂ * A₂ i j = c₂ * (c₂ * r * A₂ i j) := by rw [(hA₂ i j).1]
      _ = (c₂ * c₂) * r * A₂ i j := by noncomm_ring
      _ = A₂ i j := by rw [hc₂.eq, (hA₂ i j).1]
  have hB₁c₁ : ∀ j i, B₁ j i * c₁ = B₁ j i := fun j i => by
    calc B₁ j i * c₁ = B₁ j i * (c₁ * r) * c₁ := by rw [(hB₁ j i).2]
      _ = B₁ j i * (c₁ * (r * c₁)) := by noncomm_ring
      _ = B₁ j i * ((c₁ * c₁) * r) := by rw [hcomm₁ r]; noncomm_ring
      _ = B₁ j i := by rw [hc₁.eq, (hB₁ j i).2]
  have hB₂c₂ : ∀ j i, B₂ j i * c₂ = B₂ j i := fun j i => by
    calc B₂ j i * c₂ = B₂ j i * (c₂ * r) * c₂ := by rw [(hB₂ j i).2]
      _ = B₂ j i * (c₂ * (r * c₂)) := by noncomm_ring
      _ = B₂ j i * ((c₂ * c₂) * r) := by rw [hcomm₂ r]; noncomm_ring
      _ = B₂ j i := by rw [hc₂.eq, (hB₂ j i).2]
  refine ⟨A₁ + A₂, B₁ + B₂, ?_, ?_, ?_⟩
  · intro i j
    simp only [Matrix.add_apply]
    constructor
    · rw [add_mul, mul_add, add_mul, add_mul, (hA₁ i j).1, (hA₂ i j).1]
      have z1 : c₁ * r * A₂ i j = 0 := by
        calc c₁ * r * A₂ i j = c₁ * r * (c₂ * A₂ i j) := by rw [hc₂A₂ i j]
          _ = c₁ * (r * c₂) * A₂ i j := by noncomm_ring
          _ = (c₁ * c₂) * r * A₂ i j := by rw [hcomm₂ r]; noncomm_ring
          _ = 0 := by rw [horth, zero_mul, zero_mul]
      have z2 : c₂ * r * A₁ i j = 0 := by
        calc c₂ * r * A₁ i j = c₂ * r * (c₁ * A₁ i j) := by rw [hc₁A₁ i j]
          _ = c₂ * (r * c₁) * A₁ i j := by noncomm_ring
          _ = (c₂ * c₁) * r * A₁ i j := by rw [hcomm₁ r]; noncomm_ring
          _ = 0 := by rw [h21, zero_mul, zero_mul]
      rw [z1, z2, add_zero, zero_add]
    · rw [add_mul, (hA₁ i j).2, (hA₂ i j).2]
  · intro j i
    simp only [Matrix.add_apply]
    constructor
    · rw [mul_add, (hB₁ j i).1, (hB₂ j i).1]
    · rw [add_mul (B₁ j i), add_mul c₁, mul_add, mul_add, (hB₁ j i).2, (hB₂ j i).2]
      have z1 : B₁ j i * (c₂ * r) = 0 := by
        calc B₁ j i * (c₂ * r) = (B₁ j i * c₁) * (c₂ * r) := by rw [hB₁c₁ j i]
          _ = B₁ j i * (c₁ * c₂) * r := by noncomm_ring
          _ = 0 := by rw [horth, mul_zero, zero_mul]
      have z2 : B₂ j i * (c₁ * r) = 0 := by
        calc B₂ j i * (c₁ * r) = (B₂ j i * c₂) * (c₁ * r) := by rw [hB₂c₂ j i]
          _ = B₂ j i * (c₂ * c₁) * r := by noncomm_ring
          _ = 0 := by rw [h21, mul_zero, zero_mul]
      rw [z1, z2, add_zero, zero_add]
  · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hAB₁, hAB₂]
    have h12 : A₁ * B₂ = 0 := by
      ext i₁ i₂
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← hc₁A₁ i₁ j, ← hB₂c₂ j i₂]
      calc c₁ * A₁ i₁ j * (B₂ j i₂ * c₂) = c₁ * (A₁ i₁ j * B₂ j i₂ * c₂) := by noncomm_ring
        _ = (c₁ * c₂) * (A₁ i₁ j * B₂ j i₂) := by rw [hcomm₂]; noncomm_ring
        _ = 0 := by rw [horth, zero_mul]
    have h21' : A₂ * B₁ = 0 := by
      ext i₁ i₂
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← hc₂A₂ i₁ j, ← hB₁c₁ j i₂]
      calc c₂ * A₂ i₁ j * (B₁ j i₂ * c₁) = c₂ * (A₂ i₁ j * B₁ j i₂ * c₁) := by noncomm_ring
        _ = (c₂ * c₁) * (A₂ i₁ j * B₁ j i₂) := by rw [hcomm₁]; noncomm_ring
        _ = 0 := by rw [h21, zero_mul]
    rw [h12, h21', add_zero, zero_add]
    ext i₁ i₂
    simp only [Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs <;> simp [add_mul]

/-- Cutting down `DartLean.SerialPInj.Iso` by a central idempotent. -/
private theorem iso_mul_central {a b c : R} (h : DartLean.SerialPInj.Iso a b)
    (hc : IsIdempotentElem c) (hcc : c ∈ Set.center R) :
    DartLean.SerialPInj.Iso (c * a) (c * b) := by
  obtain ⟨α, β, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨c * α, c * β, by rw [central_mul_mul hcc hc, h1], by rw [central_mul_mul hcc hc, h2],
    by rw [central_mul_mul hcc hc, h3], by rw [central_mul_mul hcc hc, h4],
    by rw [central_mul_mul hcc hc, h5], by rw [central_mul_mul hcc hc, h6]⟩

/-- **Central peeling lemma**: given a central idempotent `u` and idempotents `r, b ≤ u`, for
every `k : ℕ` there is a central idempotent `v ≤ u` such that `(u - v) * r` embeds in `k` copies
of `b` and `v * r` contains `k` pairwise orthogonal idempotents each isomorphic to `v * b`. -/
private theorem exists_peeling_central (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) {u r b : R}
    (hu : IsIdempotentElem u) (huc : u ∈ Set.center R)
    (hr : IsIdempotentElem r) (hb : IsIdempotentElem b) (k : ℕ) :
    ∃ (v : R) (q : Fin k → R),
      IsIdempotentElem v ∧ v ∈ Set.center R ∧ v * u = v ∧
      CopiesEmbeds 1 ((u - v) * r) k b ∧
      (∀ j, IsIdempotentElem (q j)) ∧
      (∀ j, (v * r) * q j = q j ∧ q j * (v * r) = q j) ∧
      (∀ i j, i ≠ j → q i * q j = 0) ∧
      (∀ j, DartLean.SerialPInj.Iso (q j) (v * b)) := by
  have hucomm := Semigroup.mem_center_iff.mp huc
  induction k with
  | zero =>
    refine ⟨u, Fin.elim0, hu, huc, hu.eq, ?_, fun j => j.elim0, fun j => j.elim0,
      fun i => i.elim0, fun j => j.elim0⟩
    rw [sub_self, zero_mul]
    exact CopiesEmbeds.zero_elem 1 0 b
  | succ k ih =>
    obtain ⟨v, q, hv, hvc, hvu, hcov, hqi, hqvr, hqo, hqiso⟩ := ih
    have hvcomm := Semigroup.mem_center_iff.mp hvc
    have hvr : IsIdempotentElem (v * r) := isIdempotentElem_central_mul hvc hv hr
    have hvb : IsIdempotentElem (v * b) := isIdempotentElem_central_mul hvc hv hb
    set Q : R := ∑ j : Fin k, q j with hQdef
    have hQ : IsIdempotentElem Q := by
      change (∑ i : Fin k, q i) * (∑ j : Fin k, q j) = ∑ i : Fin k, q i
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji => hqo i j (Ne.symm hji))
        (fun hi => absurd (Finset.mem_univ i) hi), (hqi i).eq]
    have hvrQ : (v * r) * Q = Q := by
      rw [hQdef, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => (hqvr j).1
    have hQvr : Q * (v * r) = Q := by
      rw [hQdef, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => (hqvr j).2
    set r' : R := v * r - Q with hr'def
    have hr' : IsIdempotentElem r' := by
      change (v * r - Q) * (v * r - Q) = v * r - Q
      rw [sub_mul, mul_sub, mul_sub, hvr.eq, hvrQ, hQvr, hQ.eq]; abel
    have hvr_r' : (v * r) * r' = r' := by rw [hr'def, mul_sub, hvr.eq, hvrQ]
    have hr'_vr : r' * (v * r) = r' := by rw [hr'def, sub_mul, hvr.eq, hQvr]
    have hr'q : ∀ j, r' * q j = 0 ∧ q j * r' = 0 := fun j => by
      have hQq : Q * q j = q j := by
        rw [hQdef, Finset.sum_mul, Finset.sum_eq_single j (fun i _ hij => hqo i j hij)
          (fun hj => absurd (Finset.mem_univ j) hj), (hqi j).eq]
      have hqQ : q j * Q = q j := by
        rw [hQdef, Finset.mul_sum, Finset.sum_eq_single j (fun i _ hij => hqo j i (Ne.symm hij))
          (fun hj => absurd (Finset.mem_univ j) hj), (hqi j).eq]
      exact ⟨by rw [hr'def, sub_mul, (hqvr j).1, hQq, sub_self],
        by rw [hr'def, mul_sub, (hqvr j).2, hqQ, sub_self]⟩
    obtain ⟨w, hw, hwc, hE1, hE2⟩ := exists_central_comparison_any hreg hinj hr' hvb
    have hwcomm := Semigroup.mem_center_iff.mp hwc
    have h1w : IsIdempotentElem (1 - w) := hw.one_sub
    have h1wc : (1 - w) ∈ Set.center R := one_sub_mem_center hwc
    have h1wcomm := Semigroup.mem_center_iff.mp h1wc
    set v' : R := w * v with hv'def
    have hv' : IsIdempotentElem v' := isIdempotentElem_central_mul hwc hw hv
    have hv'c : v' ∈ Set.center R := Semigroup.mem_center_iff.mpr fun t => by
      rw [hv'def, ← mul_assoc, hwcomm t, mul_assoc, hvcomm t, ← mul_assoc]
    have hv'u : v' * u = v' := by rw [hv'def, mul_assoc, hvu]
    have huv : IsIdempotentElem (u - v) := by
      change (u - v) * (u - v) = u - v
      have hvu' : u * v = v := (hucomm v).symm.trans hvu
      rw [sub_mul, mul_sub, mul_sub, hu.eq, hvu', hvu, hv.eq]; abel
    have huvc : u - v ∈ Set.center R := Semigroup.mem_center_iff.mpr fun t => by
      rw [mul_sub, sub_mul, hucomm t, hvcomm t]
    have hvv'eq : v - v' = (1 - w) * v := by rw [hv'def, sub_mul, one_mul]
    have hvv' : IsIdempotentElem (v - v') := by
      rw [hvv'eq]; exact isIdempotentElem_central_mul h1wc h1w hv
    have hvv'c : v - v' ∈ Set.center R := by
      rw [hvv'eq]
      exact Semigroup.mem_center_iff.mpr fun t => by
        rw [← mul_assoc, h1wcomm t, mul_assoc, hvcomm t, ← mul_assoc]
    have horth_uv : (u - v) * (v - v') = 0 := by
      rw [hvv'eq]
      calc (u - v) * ((1 - w) * v) = ((u - v) * (1 - w)) * v := by rw [← mul_assoc]
        _ = ((1 - w) * (u - v)) * v := by rw [h1wcomm (u - v)]
        _ = (1 - w) * ((u - v) * v) := by rw [mul_assoc]
        _ = (1 - w) * (u * v - v * v) := by rw [sub_mul u v v]
        _ = 0 := by rw [(hucomm v).symm.trans hvu, hv.eq, sub_self, mul_zero]
    have hcov_new : CopiesEmbeds 1 ((v - v') * r) (k + 1) b := by
      have hsum_eq : (v - v') * r = (∑ j : Fin k, (1 - w) * q j) + (1 - w) * r' := by
        rw [hvv'eq, mul_assoc, ← Finset.mul_sum, ← hQdef, ← mul_add, hr'def, add_sub_cancel]
      rw [hsum_eq]
      have hq_emb : ∀ j : Fin k, CopiesEmbeds 1 ((1 - w) * q j) 1 b := fun j => by
        rw [CopiesEmbeds.one_iff_embeds]
        exact Embeds.trans' (IsoE.embeds (iso_mul_central (hqiso j) h1w h1wc))
          (Embeds.of_mul_eq (isIdempotentElem_central_mul h1wc h1w hvb) hb (by
            rw [mul_assoc, mul_assoc, hb.eq]))
      have hr'_emb : CopiesEmbeds 1 ((1 - w) * r') 1 b := by
        rw [CopiesEmbeds.one_iff_embeds]
        exact Embeds.trans' hE1 (Embeds.of_mul_eq (isIdempotentElem_central_mul h1wc h1w hvb) hb (by
          rw [mul_assoc, mul_assoc, hb.eq]))
      have hfin_emb : ∀ s : Finset (Fin k),
          CopiesEmbeds 1 (∑ j ∈ s, (1 - w) * q j) s.card b := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using CopiesEmbeds.zero_elem 1 0 b
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, add_comm s.card 1]
          refine CopiesEmbeds.add_left_orth ?_ ?_ (hq_emb a) ihs
          · rw [Finset.mul_sum]
            refine Finset.sum_eq_zero fun j hj => ?_
            rw [central_mul_mul h1wc h1w, hqo a j (fun h => ha (h ▸ hj)), mul_zero]
          · rw [Finset.sum_mul]
            refine Finset.sum_eq_zero fun j hj => ?_
            rw [central_mul_mul h1wc h1w, hqo j a (fun h => ha (h ▸ hj)), mul_zero]
      have hQ_emb : CopiesEmbeds 1 (∑ j : Fin k, (1 - w) * q j) k b := by
        simpa using hfin_emb Finset.univ
      refine CopiesEmbeds.add_left_orth ?_ ?_ hQ_emb hr'_emb
      · rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [central_mul_mul h1wc h1w, (hr'q j).2, mul_zero]
      · rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [central_mul_mul h1wc h1w, (hr'q j).1, mul_zero]
    have hcov' : CopiesEmbeds 1 ((u - v') * r) (k + 1) b := by
      rw [show u - v' = (u - v) + (v - v') by abel]
      exact copiesEmbeds_central_orth_add huv huvc hvv' hvv'c horth_uv
        (hcov.trans (CopiesEmbeds.of_le_same (Nat.le_succ k) hb)) hcov_new
    obtain ⟨p₀, hp₀, hp₀r', hiso₀⟩ := Embeds.exists_isoE hE2
    have hwr' : IsIdempotentElem (w * r') := isIdempotentElem_central_mul hwc hw hr'
    set p : R := (w * r') * p₀ with hpdef
    have hp : IsIdempotentElem p := by
      change (w * r') * p₀ * ((w * r') * p₀) = (w * r') * p₀
      rw [show (w * r') * p₀ * ((w * r') * p₀) = (w * r') * (p₀ * (w * r')) * p₀ by noncomm_ring,
        hp₀r', mul_assoc, hp₀.eq]
    have hwr'p : (w * r') * p = p := by rw [hpdef, ← mul_assoc, hwr'.eq]
    have hpwr' : p * (w * r') = p := by rw [hpdef, mul_assoc, hp₀r']
    have hv'rp : (v' * r) * p = p := by
      calc (v' * r) * p = (w * (v * r)) * ((w * r') * p) := by
            rw [hv'def, mul_assoc w v r, hwr'p]
        _ = (w * (v * r) * (w * r')) * p := by noncomm_ring
        _ = (w * ((v * r) * r')) * p := by rw [central_mul_mul hwc hw]
        _ = (w * r') * p := by rw [hvr_r']
        _ = p := hwr'p
    have hpv'r : p * (v' * r) = p := by
      calc p * (v' * r) = (p * (w * r')) * (w * (v * r)) := by
            rw [hv'def, mul_assoc w v r, hpwr']
        _ = p * ((w * r') * (w * (v * r))) := by noncomm_ring
        _ = p * (w * (r' * (v * r))) := by rw [central_mul_mul hwc hw]
        _ = p * (w * r') := by rw [hr'_vr]
        _ = p := hpwr'
    have hp_iso_p₀ : DartLean.SerialPInj.Iso p p₀ :=
      ⟨p, p₀, hp.eq, by rw [hpdef, mul_assoc, hp₀.eq], hp₀.eq,
        by rw [hpdef, ← mul_assoc, hp₀r', hp₀.eq],
        by rw [hpdef, mul_assoc, hp₀.eq],
        by rw [hpdef, ← mul_assoc, hp₀r', hp₀.eq]⟩
    have hp_iso : DartLean.SerialPInj.Iso p (v' * b) := by
      rw [hv'def, mul_assoc]
      exact hp_iso_p₀.trans hiso₀.symm
    have hpwq : ∀ j : Fin k, p * (w * q j) = 0 ∧ (w * q j) * p = 0 := fun j =>
      ⟨by calc p * (w * q j) = p * (w * r') * (w * q j) := by rw [hpwr']
            _ = p * (w * (r' * q j)) := by rw [mul_assoc, central_mul_mul hwc hw]
            _ = 0 := by rw [(hr'q j).1, mul_zero, mul_zero],
       by calc (w * q j) * p = (w * q j) * ((w * r') * p) := by rw [hwr'p]
            _ = (w * (q j * r')) * p := by rw [← mul_assoc, central_mul_mul hwc hw]
            _ = 0 := by rw [(hr'q j).2, mul_zero, zero_mul]⟩
    refine ⟨v', Fin.snoc (fun j => w * q j) p, hv', hv'c, hv'u, hcov', ?_, ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using hp
      · simpa using isIdempotentElem_central_mul hwc hw (hqi i)
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using ⟨hv'rp, hpv'r⟩
      · simp only [Fin.snoc_castSucc]
        rw [hv'def, mul_assoc w v r]
        exact ⟨by rw [central_mul_mul hwc hw, (hqvr i).1],
          by rw [central_mul_mul hwc hw, (hqvr i).2]⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
        simpa using (hpwq j').1
      · refine Fin.lastCases (fun _ => ?_) (fun j' hij' => ?_) j
        · simpa using (hpwq i').2
        · simp only [Fin.snoc_castSucc]
          rw [central_mul_mul hwc hw, hqo i' j' (fun h => hij' (congrArg Fin.castSucc h)), mul_zero]
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using hp_iso
      · simp only [Fin.snoc_castSucc]
        rw [hv'def, mul_assoc]
        exact iso_mul_central (hqiso i) hw hwc

/-- Essential closures of a finite `iSupIndep` family remain `iSupIndep`. -/
private theorem iSupIndep_of_isEssentialIn_fin {k : ℕ} {U V : Fin k → Ideal R}
    (hind : iSupIndep U) (hess : ∀ i, IsEssentialIn (U i) (V i)) :
    iSupIndep V := by
  classical
  have hfin : ∀ s : Finset (Fin k), IsEssentialIn (⨆ i ∈ s, U i) (⨆ i ∈ s, V i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [IsEssentialIn]
    | insert a s ha ih =>
      rw [Finset.iSup_insert, Finset.iSup_insert]
      have hdisjU : Disjoint (U a) (⨆ i ∈ s, U i) :=
        (hind a).mono_right (iSup₂_le fun i hi =>
          le_iSup₂_of_le i (fun (h : i = a) => ha (h ▸ hi)) (le_rfl : U i ≤ _))
      have hdisjV : Disjoint (V a) (⨆ i ∈ s, V i) :=
        disjoint_of_isEssentialIn (hess a) ih hdisjU
      exact (hess a).sup_disjoint ih hdisjV
  intro i
  have hdisjU : Disjoint (U i) (⨆ j ∈ Finset.univ.erase i, U j) :=
    (hind i).mono_right (iSup₂_le fun j hj =>
      le_iSup₂_of_le j (Finset.mem_erase.mp hj).1 le_rfl)
  have hdisjV : Disjoint (V i) (⨆ j ∈ Finset.univ.erase i, V j) :=
    disjoint_of_isEssentialIn (hess i) (hfin (Finset.univ.erase i)) hdisjU
  refine hdisjV.mono_right (iSup₂_le fun j hj => ?_)
  exact le_iSup₂_of_le j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) le_rfl

/-- Grouping a product-indexed `iSupIndep` family of ideals along the second coordinate preserves
`iSupIndep`. -/
private theorem iSupIndep_iSup_snd {α β : Type*} {F : α × β → Ideal R}
    (h : iSupIndep F) : iSupIndep fun b : β => ⨆ a : α, F (a, b) := by
  classical
  intro b
  rw [disjoint_iff, eq_bot_iff]
  rintro x ⟨hx1, hx2⟩
  have h1 : x ∈ LinearMap.range
      (DFinsupp.lsum ℕ (fun a : α => (F (a, b)).subtype)) := by
    rw [← Submodule.iSup_eq_range_dfinsupp_lsum]; exact hx1
  obtain ⟨f₁, hf₁⟩ := h1
  have h2 : x ∈ LinearMap.range
      (DFinsupp.lsum ℕ (fun p : {p : α × β // p.2 ≠ b} => (F p.val).subtype)) := by
    rw [← Submodule.iSup_eq_range_dfinsupp_lsum]
    have hle : (⨆ (b' : β) (_ : b' ≠ b), ⨆ a : α, F (a, b')) ≤
        ⨆ p : {p : α × β // p.2 ≠ b}, F p.val :=
      iSup₂_le fun b' hb' => iSup_le fun a =>
        le_iSup (fun p : {p : α × β // p.2 ≠ b} => F p.val) ⟨(a, b'), hb'⟩
    exact hle hx2
  obtain ⟨f₂, hf₂⟩ := h2
  let g₁ : Π₀ p : α × β, F p :=
    f₁.sum fun a y => DFinsupp.single (a, b) y
  let g₂ : Π₀ p : α × β, F p :=
    f₂.sum fun p y => DFinsupp.single p.val y
  have hg₁ : DFinsupp.lsum ℕ (fun p : α × β => (F p).subtype) g₁ = x := by
    rw [← hf₁]
    simp only [g₁, DFinsupp.sum, map_sum, DFinsupp.lsum_single]
    rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum]
    rfl
  have hg₂ : DFinsupp.lsum ℕ (fun p : α × β => (F p).subtype) g₂ = x := by
    rw [← hf₂]
    simp only [g₂, DFinsupp.sum, map_sum, DFinsupp.lsum_single]
    rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum]
    rfl
  have heq : g₁ = g₂ := h.dfinsupp_lsum_injective (hg₁.trans hg₂.symm)
  have hf₁0 : f₁ = 0 := by
    ext a
    have hval := congrArg (fun g : Π₀ p : α × β, F p => g (a, b)) heq
    have hlhs : g₁ (a, b) = f₁ a := by
      dsimp only [g₁]
      rw [DFinsupp.sum_apply, DFinsupp.sum]
      by_cases ha : a ∈ f₁.support
      · rw [Finset.sum_eq_single a]
        · exact DFinsupp.single_eq_same
        · intro a' _ hne
          exact DFinsupp.single_eq_of_ne (fun h => hne (congrArg Prod.fst h).symm)
        · intro hna; exact absurd ha hna
      · rw [DFinsupp.notMem_support_iff.mp ha]
        exact Finset.sum_eq_zero fun a' ha' =>
          DFinsupp.single_eq_of_ne (fun h => ha (by
            have h' : a' = a := (congrArg Prod.fst h).symm
            rwa [← h']))
    have hrhs : g₂ (a, b) = 0 := by
      dsimp only [g₂]
      rw [DFinsupp.sum_apply, DFinsupp.sum]
      refine Finset.sum_eq_zero fun p _ =>
        DFinsupp.single_eq_of_ne (fun h => p.property (congrArg Prod.snd h).symm)
    rw [hlhs, hrhs] at hval
    exact congrArg Subtype.val hval
  rw [Submodule.mem_bot, ← hf₁, hf₁0, map_zero]

/-- **Maximal `k`-tuple decomposition** of an idempotent `u`: in a regular, left self-injective,
Dedekind-finite ring, for any `k > 0` and any idempotent `u`, we can write
`u = h₀ + ⋯ + h_{k-1} + w` with pairwise orthogonal idempotents under `u`, `hᵢ ≅ hⱼ`, such that
`R w` contains no `k` pairwise orthogonal nonzero isomorphic idempotents. -/
private theorem exists_maximal_iso_tuple_decomp (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    {k : ℕ} (hk : 0 < k) {u : R} (hu : IsIdempotentElem u) :
    ∃ (h : Fin k → R) (w : R),
      (∀ j, IsIdempotentElem (h j)) ∧ (∀ j, u * h j = h j ∧ h j * u = h j) ∧
      (∀ i j, i ≠ j → h i * h j = 0) ∧
      (∀ i j, DartLean.SerialPInj.Iso (h i) (h j)) ∧
      IsIdempotentElem w ∧ u * w = w ∧ w * u = w ∧
      (∀ j, w * h j = 0 ∧ h j * w = 0) ∧
      (∑ j : Fin k, h j) + w = u ∧
      ¬ ∃ q : Fin k → R, (∀ j, IsIdempotentElem (q j)) ∧ (∀ j, q j * w = q j) ∧
          (∀ i j, i ≠ j → q i * q j = 0) ∧ (∀ i j, DartLean.SerialPInj.Iso (q i) (q j)) ∧
          q ⟨0, hk⟩ ≠ 0 := by
  classical
  have hcs : IsCSRing R := isCSRing_of_injective hinj
  have hns : IsLeftNonsingular R := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  have hbaer : Module.Baer R R := Module.Baer.of_injective hinj
  let GoodTuple : (Fin k → Ideal R) → Prop := fun T =>
    ∃ q : Fin k → R, (∀ j, IsIdempotentElem (q j)) ∧ (∀ j, q j * u = q j) ∧
      (∀ j, T j = Ideal.span {q j}) ∧ (∀ i j, DartLean.SerialPInj.Iso (q i) (q j)) ∧
      q ⟨0, hk⟩ ≠ 0
  let 𝒮 : Set (Set (Fin k → Ideal R)) :=
    {𝓕 | (∀ T ∈ 𝓕, GoodTuple T) ∧ iSupIndep (fun p : ↥𝓕 × Fin k => p.1.val p.2)}
  obtain ⟨𝓕, h𝓕max⟩ := zorn_subset 𝒮 (fun ch hch hchain => by
    refine ⟨⋃₀ ch, ⟨fun T hT => ?_, ?_⟩, fun A hA => Set.subset_sUnion_of_mem hA⟩
    · obtain ⟨A, hA, hTA⟩ := hT
      exact (hch hA).1 T hTA
    · rcases ch.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
      · rintro ⟨⟨_, hT⟩, _⟩
        simp at hT
      · rw [iSupIndep_iff_supIndep]
        intro s
        have hsub : ∃ A ∈ ch, ∀ p ∈ s, p.1.val ∈ A := by
          induction s using Finset.induction_on with
          | empty => exact ⟨A₀, hA₀, by simp⟩
          | insert p s _ ih =>
            obtain ⟨A₁, hA₁, h1⟩ := ih
            obtain ⟨A₂, hA₂, h2⟩ := p.1.property
            rcases hchain.total hA₁ hA₂ with hle | hle
            · refine ⟨A₂, hA₂, fun q hq => ?_⟩
              rcases Finset.mem_insert.mp hq with rfl | hq
              · exact h2
              · exact hle (h1 q hq)
            · refine ⟨A₁, hA₁, fun q hq => ?_⟩
              rcases Finset.mem_insert.mp hq with rfl | hq
              · exact hle h2
              · exact h1 q hq
        obtain ⟨A, hA, hAs⟩ := hsub
        intro t ht x hx hxt
        have hxA : x.1.val ∈ A := hAs x hx
        have hAind := (hch hA).2 (⟨x.1.val, hxA⟩, x.2)
        refine hAind.mono_right (Finset.sup_le fun y hy => ?_)
        have hyA : y.1.val ∈ A := hAs y (ht hy)
        have hne : ((⟨y.1.val, hyA⟩ : ↥A), y.2) ≠ ((⟨x.1.val, hxA⟩ : ↥A), x.2) := fun heq => by
          apply hxt
          have h1 : y.1 = x.1 := Subtype.ext (congrArg (fun z : ↥A × Fin k => z.1.val) heq)
          have h2 : y.2 = x.2 := congrArg (fun z : ↥A × Fin k => z.2) heq
          have : y = x := Prod.ext h1 h2
          rwa [← this]
        exact le_iSup₂_of_le ((⟨y.1.val, hyA⟩ : ↥A), y.2) hne le_rfl)
  have h𝓕 : 𝓕 ∈ 𝒮 := h𝓕max.prop
  choose qT hqTi hqTu hqTspan hqTiso hqT0 using fun T : ↥𝓕 => h𝓕.1 T.val T.property
  let U : Fin k → Ideal R := fun j => ⨆ T : ↥𝓕, T.val j
  have hindU : iSupIndep U := iSupIndep_iSup_snd h𝓕.2
  have hUle : ∀ j, U j ≤ Ideal.span {u} := fun j => iSup_le fun T => by
    rw [hqTspan T j]
    exact DartLean.BezoutKasch.span_le_span_of_mul_eq (hqTu T j)
  choose c hc hcess using fun j : Fin k => exists_idem_isEssentialIn hcs (U j)
  have hcu : ∀ j, c j * u = c j := fun j =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self hu).mp
      (le_span_of_isEssentialIn hns (hcess j) hu (hUle j) (Ideal.mem_span_singleton_self (c j)))
  have hc_ind : iSupIndep fun j : Fin k => (Ideal.span {c j} : Ideal R) :=
    iSupIndep_of_isEssentialIn_fin hindU hcess
  obtain ⟨h, hhi, hho, hhc, hhu, -⟩ :=
    exists_orthogonal_of_iSupIndep_span hreg hc hc_ind hu hcu
  have hspan_eq : ∀ j, (Ideal.span {h j} : Ideal R) = Ideal.span {c j} := fun j =>
    le_antisymm (DartLean.BezoutKasch.span_le_span_of_mul_eq (hhc j).1)
      (DartLean.BezoutKasch.span_le_span_of_mul_eq (hhc j).2)
  have hhess : ∀ j, IsEssentialIn (U j) (Ideal.span {h j}) := fun j => by
    rw [hspan_eq j]; exact hcess j
  have hhiso : ∀ i j, DartLean.SerialPInj.Iso (h i) (h j) := by
    have hemb : ∀ i j, Embeds (h i) (h j) := fun i j => by
      have hi_ind : iSupIndep fun T : ↥𝓕 => (Ideal.span {qT T i} : Ideal R) := by
        have hcomp := h𝓕.2.comp (f := fun T : ↥𝓕 => (T, i)) (fun _ _ heq => congrArg Prod.fst heq)
        simpa only [Function.comp_def, ← hqTspan] using hcomp
      have hj_ind : iSupIndep fun T : ↥𝓕 => (Ideal.span {qT T j} : Ideal R) := by
        have hcomp := h𝓕.2.comp (f := fun T : ↥𝓕 => (T, j)) (fun _ _ heq => congrArg Prod.fst heq)
        simpa only [Function.comp_def, ← hqTspan] using hcomp
      have hess_i : IsEssentialIn (⨆ T : ↥𝓕, (Ideal.span {qT T i} : Ideal R)) (Ideal.span {h i}) := by
        simpa only [U, hqTspan] using hhess i
      refine embeds_of_family hbaer hns hi_ind hj_ind (fun T => IsoE.embeds (hqTiso T i j))
        (hhi i) (hhi j) hess_i fun T => ?_
      have hmem : qT T j ∈ U j := by
        change qT T j ∈ ⨆ T' : ↥𝓕, T'.val j
        exact Ideal.mem_iSup_of_mem T (by rw [hqTspan T j]; exact Ideal.mem_span_singleton_self _)
      exact (TauCeti.mem_span_singleton_iff_mul_eq_self (hhi j)).mp ((hhess j).le hmem)
    intro i j
    obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := hemb i j
    exact ⟨a, b, h1, h2, h3, h4, h5,
      mul_eq_of_embeds_of_embeds hdf (hhi i) h1 h2 h3 h4 h5 (hemb j i)⟩
  set P : R := ∑ j : Fin k, h j with hPdef
  have hP : IsIdempotentElem P := by
    change (∑ i : Fin k, h i) * (∑ j : Fin k, h j) = ∑ i : Fin k, h i
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji => hho i j (Ne.symm hji))
      (fun hi => absurd (Finset.mem_univ i) hi), (hhi i).eq]
  have huP : u * P = P := by
    rw [hPdef, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => (hhu j).1
  have hPu : P * u = P := by
    rw [hPdef, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => (hhu j).2
  set w : R := u - P with hwdef
  have hw : IsIdempotentElem w := by
    change (u - P) * (u - P) = u - P
    rw [sub_mul, mul_sub, mul_sub, hu.eq, huP, hPu, hP.eq]; abel
  have huw : u * w = w := by rw [hwdef, mul_sub, hu.eq, huP]
  have hwu : w * u = w := by rw [hwdef, sub_mul, hu.eq, hPu]
  have hPh : ∀ j, P * h j = h j ∧ h j * P = h j := fun j =>
    ⟨by rw [hPdef, Finset.sum_mul, Finset.sum_eq_single j (fun i _ hij => hho i j hij)
          (fun hj => absurd (Finset.mem_univ j) hj), (hhi j).eq],
     by rw [hPdef, Finset.mul_sum, Finset.sum_eq_single j (fun i _ hij => hho j i (Ne.symm hij))
          (fun hj => absurd (Finset.mem_univ j) hj), (hhi j).eq]⟩
  have hwh : ∀ j, w * h j = 0 ∧ h j * w = 0 := fun j =>
    ⟨by rw [hwdef, sub_mul, (hhu j).1, (hPh j).1, sub_self],
     by rw [hwdef, mul_sub, (hhu j).2, (hPh j).2, sub_self]⟩
  have hPw : P * w = 0 := by
    rw [hPdef, Finset.sum_mul]; exact Finset.sum_eq_zero fun j _ => (hwh j).2
  refine ⟨h, w, hhi, hhu, hho, hhiso, hw, huw, hwu, hwh, by rw [hwdef, add_sub_cancel], ?_⟩
  rintro ⟨q, hqi, hqw, hqo, hqiso, hq0⟩
  let T₀ : Fin k → Ideal R := fun j => Ideal.span {q j}
  have hT₀good : GoodTuple T₀ :=
    ⟨q, hqi, fun j => by rw [← hqw j, mul_assoc, hwu], fun _ => rfl, hqiso, hq0⟩
  have hT₀not : T₀ ∉ 𝓕 := by
    intro hmem
    have hq_in_U : q ⟨0, hk⟩ ∈ U ⟨0, hk⟩ :=
      Ideal.mem_iSup_of_mem ⟨T₀, hmem⟩ (Ideal.mem_span_singleton_self _)
    have hq_h : q ⟨0, hk⟩ * h ⟨0, hk⟩ = q ⟨0, hk⟩ :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self (hhi ⟨0, hk⟩)).mp ((hhess ⟨0, hk⟩).le hq_in_U)
    apply hq0
    calc q ⟨0, hk⟩ = q ⟨0, hk⟩ * h ⟨0, hk⟩ := hq_h.symm
      _ = q ⟨0, hk⟩ * w * h ⟨0, hk⟩ := by rw [hqw]
      _ = 0 := by rw [mul_assoc, (hwh ⟨0, hk⟩).1, mul_zero]
  have hdisj_wP : Disjoint (Ideal.span {w} : Ideal R) (Ideal.span {P}) :=
    disjoint_span_of_mul_eq_zero hw hP hPw
  have hT₀le : ∀ j, T₀ j ≤ Ideal.span {w} := fun j =>
    DartLean.BezoutKasch.span_le_span_of_mul_eq (hqw j)
  have h𝓕le : ∀ (T : ↥𝓕) (j : Fin k), T.val j ≤ Ideal.span {P} := fun T j => by
    have h1 : T.val j ≤ U j := le_iSup (fun T' : ↥𝓕 => T'.val j) T
    have h2 : U j ≤ Ideal.span {h j} := (hhess j).le
    have h3 : (Ideal.span {h j} : Ideal R) ≤ Ideal.span {P} :=
      DartLean.BezoutKasch.span_le_span_of_mul_eq (hPh j).2
    exact h1.trans (h2.trans h3)
  have hins : insert T₀ 𝓕 ∈ 𝒮 := by
    refine ⟨fun T hT => ?_, ?_⟩
    · rcases Set.mem_insert_iff.mp hT with rfl | hT
      · exact hT₀good
      · exact h𝓕.1 T hT
    · rintro ⟨⟨T, hT⟩, j₀⟩
      rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨hx1, hx2⟩
      let A : Ideal R := ⨆ (j : Fin k)
        (_ : ((⟨T₀, Set.mem_insert T₀ 𝓕⟩ : ↥(insert T₀ 𝓕)), j) ≠ (⟨T, hT⟩, j₀)), T₀ j
      let B : Ideal R := ⨆ (p : ↥𝓕 × Fin k)
        (_ : ((⟨p.1.val, Set.mem_insert_of_mem T₀ p.1.property⟩ : ↥(insert T₀ 𝓕)), p.2) ≠ (⟨T, hT⟩, j₀)),
        p.1.val p.2
      have hsup_le : (⨆ (p : ↥(insert T₀ 𝓕) × Fin k) (_ : p ≠ (⟨T, hT⟩, j₀)), p.1.val p.2) ≤
          A ⊔ B := by
        refine iSup₂_le fun p hp => ?_
        rcases Set.mem_insert_iff.mp p.1.property with hT0 | hTF
        · have hp' : ((⟨T₀, Set.mem_insert T₀ 𝓕⟩ : ↥(insert T₀ 𝓕)), p.2) ≠
              ((⟨T, hT⟩ : ↥(insert T₀ 𝓕)), j₀) := by
            intro heq; apply hp
            exact Prod.ext (Subtype.ext (hT0.trans (congrArg (fun z => z.1.val) heq)))
              (congrArg (fun z => z.2) heq)
          have hle : p.1.val p.2 ≤ A := by
            rw [hT0]; exact le_iSup₂_of_le p.2 hp' le_rfl
          exact hle.trans le_sup_left
        · have hp' : ((⟨p.1.val, Set.mem_insert_of_mem T₀ hTF⟩ : ↥(insert T₀ 𝓕)), p.2) ≠
              ((⟨T, hT⟩ : ↥(insert T₀ 𝓕)), j₀) := hp
          have hle : p.1.val p.2 ≤ B := le_iSup₂_of_le (⟨p.1.val, hTF⟩, p.2) hp' le_rfl
          exact hle.trans le_sup_right
      have hAle : A ≤ Ideal.span {w} := iSup₂_le fun j _ => hT₀le j
      have hBle : B ≤ Ideal.span {P} := iSup₂_le fun p _ => h𝓕le p.1 p.2
      obtain ⟨y, hyA, z, hzB, hyz⟩ := Submodule.mem_sup.mp (hsup_le hx2)
      rcases Set.mem_insert_iff.mp hT with rfl | hTF
      · have hz0 : z = 0 := by
          have hz_in : z ∈ (Ideal.span {w} : Ideal R) ⊓ Ideal.span {P} := by
            refine ⟨?_, hBle hzB⟩
            have : z = x - y := by rw [← hyz]; abel
            rw [this]
            exact Submodule.sub_mem _ (hT₀le j₀ hx1) (hAle hyA)
          exact (Submodule.mem_bot R).mp (hdisj_wP.le_bot hz_in)
        have hxy : x = y := by rw [← hyz, hz0, add_zero]
        have hA_le : A ≤ ⨆ (j : Fin k) (_ : j ≠ j₀), T₀ j :=
          iSup₂_le fun j hj => le_iSup₂_of_le j (fun h => hj (by rw [h])) le_rfl
        have hT₀ind : iSupIndep T₀ := iSupIndep_span_of_orthogonal hqi hqo
        exact (hT₀ind j₀).le_bot ⟨hx1, hA_le (hxy ▸ hyA)⟩
      · have hy0 : y = 0 := by
          have hy_in : y ∈ (Ideal.span {w} : Ideal R) ⊓ Ideal.span {P} := by
            refine ⟨hAle hyA, ?_⟩
            have : y = x - z := by rw [← hyz]; abel
            rw [this]
            exact Submodule.sub_mem _ (h𝓕le ⟨T, hTF⟩ j₀ hx1) (hBle hzB)
          exact (Submodule.mem_bot R).mp (hdisj_wP.le_bot hy_in)
        have hxz : x = z := by rw [← hyz, hy0, zero_add]
        have hB_le : B ≤ ⨆ (p : ↥𝓕 × Fin k) (_ : p ≠ (⟨T, hTF⟩, j₀)), p.1.val p.2 :=
          iSup₂_le fun p hp => le_iSup₂_of_le p (fun heq => hp (by
            exact Prod.ext (Subtype.ext (congrArg (fun z : ↥𝓕 × Fin k => z.1.val) heq))
              (congrArg (fun z : ↥𝓕 × Fin k => z.2) heq))) le_rfl
        exact (h𝓕.2 (⟨T, hTF⟩, j₀)).le_bot ⟨hx1, hB_le (hxz ▸ hzB)⟩
  exact hT₀not (h𝓕max.2 hins (Set.subset_insert T₀ 𝓕) (Set.mem_insert T₀ 𝓕))

/-- **Goodearl, *Von Neumann Regular Rings*, Prop. 10.28 (exact halving in the type-II part)**:
if `e` is a central idempotent with no nonzero abelian idempotent below it, then every idempotent
`u ≤ e` splits as `u = h₀ + h₁` with orthogonal isomorphic idempotents `h₀ ≅ h₁`. -/
private theorem exists_exact_halving (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    {e : R} (hno : ∀ f : R, IsIdempotentElem f → f * e = f → IsAbelianIdem f → f = 0)
    {u : R} (hu : IsIdempotentElem u) (hue : u * e = u) :
    ∃ h₀ h₁ : R, IsIdempotentElem h₀ ∧ IsIdempotentElem h₁ ∧
      h₀ * h₁ = 0 ∧ h₁ * h₀ = 0 ∧ u * h₀ = h₀ ∧ h₀ * u = h₀ ∧ u * h₁ = h₁ ∧ h₁ * u = h₁ ∧
      DartLean.SerialPInj.Iso h₀ h₁ ∧ h₀ + h₁ = u := by
  obtain ⟨h, w, hhi, hhu, hho, hhiso, hw, huw, hwu, -, hsum, hmax⟩ :=
    exists_maximal_iso_tuple_decomp hreg hinj hdf (k := 2) (by decide) hu
  have hw0 : w = 0 := by
    by_contra hne
    have hwe : w * e = w := by rw [← hwu, mul_assoc, hue]
    obtain ⟨e₁, e₂, a, b, he₁, he₂, h12, h21, -, he₁w, -, he₂w, hea, hae₂, he₂b, hbe₁, hab, hba,
      hfaith⟩ := exists_halving hreg (isCSRing_of_injective hinj)
        (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg) hno hw hwe
    have he₁0 : e₁ ≠ 0 := by
      intro h0
      have := hfaith 1 fun s => by rw [h0, mul_zero]
      rw [one_mul] at this
      exact hne this
    refine hmax ⟨fun j : Fin 2 => if j = 0 then e₁ else e₂,
      fun j => by fin_cases j <;> simp [he₁, he₂],
      fun j => by fin_cases j <;> simp [he₁w, he₂w],
      fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact h12
        · exact h21
        · exact absurd rfl hij,
      fun i j => by
        fin_cases i <;> fin_cases j
        · exact ⟨e₁, e₁, he₁.eq, he₁.eq, he₁.eq, he₁.eq, he₁.eq, he₁.eq⟩
        · exact ⟨a, b, hea, hae₂, he₂b, hbe₁, hab, hba⟩
        · exact ⟨b, a, he₂b, hbe₁, hea, hae₂, hba, hab⟩
        · exact ⟨e₂, e₂, he₂.eq, he₂.eq, he₂.eq, he₂.eq, he₂.eq, he₂.eq⟩,
      by simpa using he₁0⟩
  rw [Fin.sum_univ_two, hw0, add_zero] at hsum
  exact ⟨h 0, h 1, hhi 0, hhi 1, hho 0 1 (by decide), hho 1 0 (by decide),
    (hhu 0).1, (hhu 0).2, (hhu 1).1, (hhu 1).2, hhiso 0 1, hsum⟩

/-- Iterated exact halving: a type-II central idempotent `e` is a sum of `2 ^ m` pairwise
orthogonal pairwise isomorphic idempotents for every `m : ℕ`. -/
private theorem exists_pow_two_orthogonal_iso (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    {e : R} (he : IsIdempotentElem e)
    (hno : ∀ f : R, IsIdempotentElem f → f * e = f → IsAbelianIdem f → f = 0) (m : ℕ) :
    ∃ h : Fin (2 ^ m) → R, (∀ i, IsIdempotentElem (h i)) ∧ (∀ i, h i * e = h i) ∧
      (∀ i j, i ≠ j → h i * h j = 0) ∧ (∀ i j, DartLean.SerialPInj.Iso (h i) (h j)) ∧
      ∑ i, h i = e := by
  induction m with
  | zero =>
    refine ⟨fun _ => e, fun _ => he, fun _ => he.eq,
      fun i j hij => absurd (Fin.ext (by omega)) hij,
      fun _ _ => ⟨e, e, he.eq, he.eq, he.eq, he.eq, he.eq, he.eq⟩, by simp⟩
  | succ m ih =>
    obtain ⟨h, hhi, hhe, hho, hhiso, hsum⟩ := ih
    have h0_lt : 0 < 2 ^ m := Nat.two_pow_pos m
    let i₀ : Fin (2 ^ m) := ⟨0, h0_lt⟩
    obtain ⟨h₀, h₁, hh₀, hh₁, h01, h10, huh₀, hh₀u, huh₁, hh₁u, hiso01, hadd⟩ :=
      exists_exact_halving hreg hinj hdf hno (hhi i₀) (hhe i₀)
    choose α β hα1 hα2 hβ1 hβ2 hαβ hβα using fun i : Fin (2 ^ m) => hhiso i₀ i
    let p : Fin (2 ^ m) → Fin 2 → R := fun i b =>
      if b = 0 then β i * h₀ * α i else β i * h₁ * α i
    have hconj_mul : ∀ (i : Fin (2 ^ m)) (x y : R), h i₀ * y = y →
        (β i * x * α i) * (β i * y * α i) = β i * (x * y) * α i := fun i x y hy => by
      calc β i * x * α i * (β i * y * α i) = β i * (x * (α i * β i) * y) * α i := by noncomm_ring
        _ = β i * (x * y) * α i := by rw [hαβ i, mul_assoc x, hy]
    have hconj_iso : ∀ (i : Fin (2 ^ m)) (x : R), IsIdempotentElem x →
        h i₀ * x = x → x * h i₀ = x → DartLean.SerialPInj.Iso (β i * x * α i) x :=
      fun i x hx hx1 hx2 =>
        ⟨β i * x, x * α i,
          by calc β i * x * α i * (β i * x) = β i * x * (α i * β i) * x := by noncomm_ring
                _ = β i * (x * x) := by rw [hαβ i, mul_assoc (β i * x), hx1]; noncomm_ring
                _ = β i * x := by rw [hx.eq],
          by rw [mul_assoc, hx.eq],
          by rw [← mul_assoc, hx.eq],
          by calc x * α i * (β i * x * α i) = x * (α i * β i) * x * α i := by noncomm_ring
                _ = (x * x) * α i := by rw [hαβ i, hx2]
                _ = x * α i := by rw [hx.eq],
          by rw [show β i * x * (x * α i) = β i * (x * x) * α i by noncomm_ring, hx.eq],
          by calc x * α i * (β i * x) = x * (α i * β i) * x := by noncomm_ring
                _ = x * x := by rw [hαβ i, hx2]
                _ = x := hx.eq⟩
    have hp_under : ∀ i b, h i * p i b = p i b ∧ p i b * h i = p i b := fun i b => by
      dsimp only [p]; split_ifs
      · exact ⟨by rw [← mul_assoc, ← mul_assoc, hβ1 i], by rw [mul_assoc, hα2 i]⟩
      · exact ⟨by rw [← mul_assoc, ← mul_assoc, hβ1 i], by rw [mul_assoc, hα2 i]⟩
    have hp_idem : ∀ i b, IsIdempotentElem (p i b) := fun i b => by
      dsimp only [p]; split_ifs
      · change (β i * h₀ * α i) * (β i * h₀ * α i) = β i * h₀ * α i
        rw [hconj_mul i h₀ h₀ huh₀, hh₀.eq]
      · change (β i * h₁ * α i) * (β i * h₁ * α i) = β i * h₁ * α i
        rw [hconj_mul i h₁ h₁ huh₁, hh₁.eq]
    have hp_orth : ∀ i₁ b₁ i₂ b₂, (i₁, b₁) ≠ (i₂, b₂) → p i₁ b₁ * p i₂ b₂ = 0 := by
      intro i₁ b₁ i₂ b₂ hne
      by_cases hi : i₁ = i₂
      · subst hi
        have hb : b₁ ≠ b₂ := fun h => hne (by rw [h])
        fin_cases b₁ <;> fin_cases b₂
        · exact absurd rfl hb
        · change (if (0 : Fin 2) = 0 then β i₁ * h₀ * α i₁ else β i₁ * h₁ * α i₁) *
            (if (1 : Fin 2) = 0 then β i₁ * h₀ * α i₁ else β i₁ * h₁ * α i₁) = 0
          rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
            hconj_mul i₁ h₀ h₁ huh₁, h01, mul_zero, zero_mul]
        · change (if (1 : Fin 2) = 0 then β i₁ * h₀ * α i₁ else β i₁ * h₁ * α i₁) *
            (if (0 : Fin 2) = 0 then β i₁ * h₀ * α i₁ else β i₁ * h₁ * α i₁) = 0
          rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_left rfl,
            hconj_mul i₁ h₁ h₀ huh₀, h10, mul_zero, zero_mul]
        · exact absurd rfl hb
      · calc p i₁ b₁ * p i₂ b₂ = (p i₁ b₁ * h i₁) * (h i₂ * p i₂ b₂) := by
              rw [(hp_under i₁ b₁).2, (hp_under i₂ b₂).1]
          _ = p i₁ b₁ * (h i₁ * h i₂) * p i₂ b₂ := by noncomm_ring
          _ = 0 := by rw [hho i₁ i₂ hi, mul_zero, zero_mul]
    have hp_iso : ∀ i b, DartLean.SerialPInj.Iso (p i b) h₀ := fun i b => by
      dsimp only [p]; split_ifs
      · exact hconj_iso i h₀ hh₀ huh₀ hh₀u
      · exact (hconj_iso i h₁ hh₁ huh₁ hh₁u).trans hiso01.symm
    let equiv : Fin (2 ^ (m + 1)) ≃ Fin (2 ^ m) × Fin 2 :=
      (finCongr (pow_succ 2 m)).trans finProdFinEquiv.symm
    refine ⟨fun t => p (equiv t).1 (equiv t).2, fun t => hp_idem _ _,
      fun t => by
        change p (equiv t).1 (equiv t).2 * e = p (equiv t).1 (equiv t).2
        rw [← (hp_under (equiv t).1 (equiv t).2).2, mul_assoc, hhe],
      fun t₁ t₂ hne => hp_orth _ _ _ _ fun h => hne (equiv.injective (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))),
      fun t₁ t₂ => (hp_iso _ _).trans (hp_iso _ _).symm, ?_⟩
    rw [← Equiv.sum_comp equiv.symm]
    simp only [Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    calc ∑ i : Fin (2 ^ m), ∑ b : Fin 2, p i b
        = ∑ i : Fin (2 ^ m), h i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_two]
          simp only [p, ↓reduceIte, one_ne_zero]
          calc β i * h₀ * α i + β i * h₁ * α i = β i * (h₀ + h₁) * α i := by noncomm_ring
            _ = β i * h i₀ * α i := by rw [hadd]
            _ = β i * α i := by rw [hβ2 i]
            _ = h i := hβα i
      _ = e := hsum

end ComparisonAndDecomp

/-! ## Section 4: Artinian maximal quotients imply strong π-regularity (`P_45`) -/

section MainTheorem

variable {R : Type u} [Ring R]

/-- In a prime von Neumann regular ring, every nonzero abelian idempotent generates a simple
left ideal. -/
private theorem isSimpleModule_span_of_isAbelianIdem {Q : Type*} [Ring Q]
    (hprime : P_9 Q) (hreg : IsVonNeumannRegular Q) {q : Q}
    (hq : IsIdempotentElem q) (hqab : IsAbelianIdem q) (hq0 : q ≠ 0) :
    IsSimpleModule Q (Submodule.span Q {q}) := by
  rw [isSimpleModule_iff_isAtom]
  refine ⟨by rwa [Ne, Submodule.span_singleton_eq_bot], fun L hL => ?_⟩
  by_contra hL0
  obtain ⟨l, hlL, hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hL.le hlL)
  rw [smul_eq_mul] at hr
  have hlq : l * q = l := by rw [← hr, mul_assoc, hq.eq]
  obtain ⟨y, hy⟩ := hreg l
  set f : Q := q * y * l with hfdef
  have hqf : q * f = f := by rw [hfdef, ← mul_assoc, ← mul_assoc, hq.eq]
  have hfq : f * q = f := by rw [hfdef, mul_assoc, hlq]
  have hf : IsIdempotentElem f := by
    change q * y * l * (q * y * l) = q * y * l
    calc q * y * l * (q * y * l) = q * y * ((l * q) * y * l) := by noncomm_ring
      _ = q * y * l := by rw [hlq, ← hy]
  have hf0 : f ≠ 0 := by
    intro h0
    apply hl0
    calc l = l * y * l := hy
      _ = (l * q) * y * l := by rw [hlq]
      _ = l * (q * y * l) := by noncomm_ring
      _ = 0 := by rw [← hfdef, h0, mul_zero]
  have hqf_mul : ∀ s : Q, f * s * (q - f) = 0 := fun s => by
    have hcomm := hqab f hf hqf hfq s
    calc f * s * (q - f) = (f * q) * s * (q * (q - f)) := by
          rw [hfq, mul_sub q, hq.eq, hqf]
      _ = f * (q * s * q) * (q - f) := by noncomm_ring
      _ = (q * s * q) * f * (q - f) := by rw [hcomm]
      _ = (q * s * q) * (f * (q - f)) := by rw [mul_assoc]
      _ = 0 := by rw [mul_sub, hfq, hf.eq, sub_self, mul_zero]
  have hqf0 : q - f = 0 := (hprime f (q - f) hqf_mul).resolve_left hf0
  have hfeq : q = f := sub_eq_zero.mp hqf0
  refine hL.not_ge ?_
  rw [Submodule.span_singleton_le_iff_mem, hfeq, hfdef]
  exact L.smul_mem (q * y) hlL

/-- Abelian idempotents descend along surjections from a von Neumann regular ring (via
`OrthLift.exists_lift_corner`). -/
private theorem isAbelianIdem_map_of_surjective {Q : Type u} [Ring Q]
    (hreg : IsVonNeumannRegular R) (π : R →+* Q) (hπ : Function.Surjective π)
    {g : R} (hg : IsIdempotentElem g) (hgab : IsAbelianIdem g) :
    IsAbelianIdem (π g) := by
  intro fb hfb hgfb hfbg sb
  obtain ⟨x₀, hx₀⟩ := hπ fb
  obtain ⟨s, rfl⟩ := hπ sb
  set x : R := g * x₀ * g with hxdef
  have hgx : g * x = x := by rw [hxdef, ← mul_assoc, ← mul_assoc, hg.eq]
  have hxg : x * g = x := by rw [hxdef, mul_assoc, hg.eq]
  have hπx : π x = fb := by rw [hxdef, map_mul, map_mul, hx₀, hgfb, hfbg]
  obtain ⟨f, hf, hgf, hfg, hπf⟩ := OrthLift.exists_lift_corner hreg π hg hgx hxg
    (by rw [map_mul, hπx]; exact hfb.eq)
  have hcomm := hgab f hf hgf hfg s
  have hπcomm := congrArg π hcomm
  simp only [map_mul, hπf, hπx] at hπcomm
  exact hπcomm

/-- **Goodearl, Prop. 10.28 + bounded index**: if `R` is von Neumann regular, left self-injective,
and directly finite, and every maximal two-sided quotient `R ⧸ M` is Artinian, then `R` is
strongly π-regular (`P_45 R`). -/
theorem P_45_of_forall_maximal_quotient_isArtinian (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    (hart : ∀ M : TwoSidedIdeal R, IsCoatom M → IsArtinianRing M.ringCon.Quotient) :
    P_45 R := by
  classical
  have hsemi := isSemiprime_of_isVonNeumannRegular hreg
  have hns := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  have hcs := isCSRing_of_injective hinj
  have hbaer := Module.Baer.of_injective hinj
  -- Step 1: Type-I / Type-II central decomposition via left annihilator of two-sided products
  -- of abelian idempotents.
  let X_ab : Set R := {y : R | ∃ f a b : R, IsIdempotentElem f ∧ IsAbelianIdem f ∧ y = a * f * b}
  obtain ⟨e_II, he_II, he_IIc, hmem_II⟩ :=
    exists_central_isIdempotentElem_leftAnnihilator hsemi hns hcs (X := X_ab) (by
      rintro r hr s _ ⟨f, a, b, hf, hfab, rfl⟩
      have := hr _ ⟨f, s * a, b, hf, hfab, rfl⟩
      simpa [mul_assoc] using this)
  have he_IIcomm := Semigroup.mem_center_iff.mp he_IIc
  have hno_ab : ∀ f : R, IsIdempotentElem f → f * e_II = f → IsAbelianIdem f → f = 0 := by
    intro f hf hfe hfab
    have hmem : e_II ∈ leftAnnihilator X_ab := (hmem_II e_II).mpr he_II.eq
    have h0 : e_II * f = 0 := by
      have := hmem (1 * f * 1) ⟨f, 1, 1, hf, hfab, rfl⟩
      simpa using this
    rw [← hfe, he_IIcomm f, h0]
  -- Step 2: Rule out `e_II ≠ 0` using exact halving (Goodearl 10.28) + Artinian maximal quotient.
  have he_II0 : e_II = 0 := by
    by_contra hne
    let J : TwoSidedIdeal R := TwoSidedIdeal.span ({1 - e_II} : Set R)
    have hJkill : ∀ x ∈ J, x * e_II = 0 := by
      have hle : J ≤ TwoSidedIdeal.mk' {x : R | x * e_II = 0} (by simp)
          (fun {x y} hx hy => by
            change (x + y) * e_II = 0
            rw [add_mul, hx, hy, add_zero])
          (fun {x} hx => by
            change -x * e_II = 0
            rw [neg_mul, hx, neg_zero])
          (fun {x y} hy => by
            change x * y * e_II = 0
            rw [mul_assoc, hy, mul_zero])
          (fun {x y} hx => by
            change x * y * e_II = 0
            rw [mul_assoc, he_IIcomm y, ← mul_assoc, hx, zero_mul]) := by
        refine TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
        refine SetLike.mem_coe.mpr ((TwoSidedIdeal.mem_mk' ..).mpr ?_)
        change (1 - e_II) * e_II = 0
        rw [sub_mul, one_mul, he_II.eq, sub_self]
      intro x hx
      exact (TwoSidedIdeal.mem_mk' ..).mp (hle hx)
    have hJtop : J ≠ ⊤ := fun htop =>
      hne (by simpa using hJkill 1 (htop ▸ TwoSidedIdeal.mem_top R))
    obtain ⟨M, hM, hJM⟩ := TwoSidedIdeal.exists_le_coatom hJtop
    have h1eM : 1 - e_II ∈ M := hJM (TwoSidedIdeal.subset_span (Set.mem_singleton _))
    let Q := M.ringCon.Quotient
    let π := M.ringCon.mk'
    have hπe : π e_II = 1 := by
      have h0 : π (1 - e_II) = 0 := (MarkovMaxPI.mk'_eq_zero_iff M _).mpr h1eM
      rw [map_sub, map_one, sub_eq_zero] at h0
      exact h0.symm
    have : IsSimpleRing Q := TwoSidedIdeal.isSimpleRing_ringCon_quotient_of_isCoatom hM
    have hntQ : Nontrivial Q := inferInstance
    refine not_isArtinianRing_of_forall_orthogonal (S := Q) (fun k hk => ?_) (hart M hM)
    obtain ⟨h, hhi, -, hho, hhiso, hsum⟩ :=
      exists_pow_two_orthogonal_iso hreg hinj hdf he_II hno_ab k
    have hk_le : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
    have hπh0 : ∀ i : Fin (2 ^ k), π (h i) ≠ 0 := by
      intro i hi0
      have hall : ∀ j : Fin (2 ^ k), π (h j) = 0 := fun j => by
        obtain ⟨α, β, -, hα2, -, -, hαβ, -⟩ := hhiso j i
        rw [← hαβ, ← hα2, map_mul, map_mul, hi0, mul_zero, zero_mul]
      have h10 : (1 : Q) = 0 := by
        calc (1 : Q) = π e_II := hπe.symm
          _ = π (∑ j, h j) := by rw [hsum]
          _ = ∑ j, π (h j) := map_sum π _ _
          _ = 0 := Finset.sum_eq_zero fun j _ => hall j
      exact one_ne_zero h10
    refine ⟨fun i => π (h (Fin.castLE hk_le i)),
      fun i => (hhi _).map π,
      fun i j hij => by
        rw [← map_mul, hho _ _ (fun heq => hij (Fin.castLE_injective hk_le heq)), map_zero],
      fun i => hπh0 _⟩
  -- Hence every nonzero central idempotent has a nonzero abelian idempotent below it,
  -- giving a faithful abelian idempotent `g`.
  have hle_ab : ∀ c : R, IsIdempotentElem c → c ∈ Set.center R → c ≠ 0 →
      ∃ f : R, IsIdempotentElem f ∧ f ≠ 0 ∧ f * c = f ∧ IsAbelianIdem f := by
    intro c hc hcc hc0
    have hcnot : c ∉ leftAnnihilator X_ab := fun hcL => by
      have := (hmem_II c).mp hcL
      rw [he_II0, mul_zero] at this
      exact hc0 this.symm
    rw [mem_leftAnnihilator] at hcnot
    push Not at hcnot
    obtain ⟨_, ⟨f, a, b, hf, hfab, rfl⟩, hne⟩ := hcnot
    have hcomm := Semigroup.mem_center_iff.mp hcc
    refine ⟨c * f, isIdempotentElem_central_mul hcc hc hf, fun h0 => hne ?_,
      by rw [mul_assoc, hcomm f, ← mul_assoc, hc.eq], ?_⟩
    · calc c * (a * f * b) = (c * a) * f * b := by noncomm_ring
        _ = (a * c) * f * b := by rw [← hcomm a]
        _ = a * (c * f) * b := by noncomm_ring
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    · intro p hp hcfp hpcf s
      have hfp : f * p = p := by
        calc f * p = f * (c * f * p) := by rw [hcfp]
          _ = (f * c) * f * p := by noncomm_ring
          _ = c * (f * f) * p := by rw [hcomm f]; noncomm_ring
          _ = p := by rw [hf.eq, hcfp]
      have hpf : p * f = p := by
        calc p * f = p * (c * f) * f := by rw [hpcf]
          _ = p := by rw [mul_assoc, mul_assoc, hf.eq, hpcf]
      have heq : c * f * s * (c * f) = f * (c * s * c) * f := by
        calc c * f * s * (c * f) = (c * f) * s * c * f := by noncomm_ring
          _ = (f * c) * s * c * f := by rw [← hcomm f]
          _ = f * (c * s * c) * f := by noncomm_ring
      rw [heq]
      exact hfab p hp hfp hpf (c * s * c)
  obtain ⟨g, hg, hgab, hgfaith⟩ := FPFRegular.exists_faithful_abelianIdem hreg hinj hle_ab
  -- Step 3: Define the central sup `e_n` of central idempotents `c` with `CopiesEmbeds 1 c n g`.
  let GoodC : ℕ → R → Prop := fun n c =>
    IsIdempotentElem c ∧ c ∈ Set.center R ∧ CopiesEmbeds 1 c n g
  have hfn_ex : ∀ n : ℕ, ∃ f : R, IsIdempotentElem f ∧ f ∈ Set.center R ∧
      ∀ r : R, r ∈ leftAnnihilator {c | GoodC n c} ↔ r * f = r := fun n =>
    exists_central_isIdempotentElem_leftAnnihilator hsemi hns hcs fun r hr s c hc => by
      rw [mul_assoc, Semigroup.mem_center_iff.mp hc.2.1 s, ← mul_assoc, hr c hc, zero_mul]
  choose fn hfn hfnc hfn_mem using hfn_ex
  let en : ℕ → R := fun n => 1 - fn n
  have hen : ∀ n, IsIdempotentElem (en n) := fun n => (hfn n).one_sub
  have henc : ∀ n, en n ∈ Set.center R := fun n => one_sub_mem_center (hfnc n)
  have hen_ge : ∀ n c, GoodC n c → c * en n = c := fun n c hc => by
    have h0 : fn n * c = 0 := ((hfn_mem n (fn n)).mpr (hfn n).eq) c hc
    rw [show en n = 1 - fn n from rfl, mul_sub, mul_one,
      Semigroup.mem_center_iff.mp (hfnc n) c, h0, sub_zero]
  have hen_mono : ∀ m n, m ≤ n → en m * en n = en m := by
    intro m n hmn
    have hle_ann : leftAnnihilator {c | GoodC n c} ≤ leftAnnihilator {c | GoodC m c} := by
      intro r hr c ⟨hc, hcc, hce⟩
      exact hr c ⟨hc, hcc, hce.trans (CopiesEmbeds.of_le_same hmn hg)⟩
    have hfn_le : fn n * fn m = fn n := (hfn_mem m (fn n)).mp (hle_ann ((hfn_mem n (fn n)).mpr (hfn n).eq))
    have hfn_comm : fn m * fn n = fn n := (Semigroup.mem_center_iff.mp (hfnc m) (fn n)).symm.trans hfn_le
    change (1 - fn m) * (1 - fn n) = 1 - fn m
    simp only [sub_mul, mul_sub, one_mul, mul_one, hfn_comm]
    abel
  -- Every `en n` itself satisfies `CopiesEmbeds 1 (en n) n g` (by central gluing).
  have hen_cov : ∀ n, CopiesEmbeds 1 (en n) n g := by
    intro n
    let Qp : R → Prop := fun v =>
      (IsIdempotentElem v ∧ v ∈ Set.center R ∧ v ≠ 0 ∧ v * fn n = v) ∨
      (GoodC n v ∧ v ≠ 0 ∧ v * en n = v)
    obtain ⟨F, hF1, hF2, hFfaith⟩ := exists_orthogonal_central_family hsemi hns hcs (Q := Qp)
      (by
        rintro v (⟨-, hvc, hv0, -⟩ | ⟨⟨-, hvc, -⟩, hv0, -⟩)
        · exact ⟨hvc, hv0⟩
        · exact ⟨hvc, hv0⟩)
      (by
        intro h hh hhc hh0
        by_cases hhf : h * fn n = 0
        · have hnot : h ∉ leftAnnihilator {c | GoodC n c} := fun hL =>
            hh0 (by rw [← (hfn_mem n h).mp hL, hhf])
          rw [mem_leftAnnihilator] at hnot
          push Not at hnot
          obtain ⟨c, ⟨hc, hcc, hcov⟩, hhc0⟩ := hnot
          have hv : IsIdempotentElem (h * c) := isIdempotentElem_central_mul hhc hh hc
          have hvc : h * c ∈ Set.center R := Semigroup.mem_center_iff.mpr fun t => by
            rw [← mul_assoc, Semigroup.mem_center_iff.mp hhc t, mul_assoc,
              Semigroup.mem_center_iff.mp hcc t, ← mul_assoc]
          have hvcov : CopiesEmbeds 1 (h * c) n g := by
            obtain ⟨A, B, hA, hB, hAB⟩ := hcov
            refine ⟨Matrix.of fun i j => h * A i j, Matrix.of fun j i => h * B j i, ?_, ?_, ?_⟩
            · intro i j; simp only [Matrix.of_apply]
              exact ⟨by rw [central_mul_mul hhc hh, (hA i j).1], by rw [mul_assoc, (hA i j).2]⟩
            · intro j i; simp only [Matrix.of_apply]
              exact ⟨by rw [← mul_assoc, Semigroup.mem_center_iff.mp hhc g, mul_assoc, (hB j i).1],
                by rw [central_mul_mul hhc hh, (hB j i).2]⟩
            · ext i₁ i₂; rw [Matrix.mul_apply, Matrix.diagonal_apply]
              simp only [Matrix.of_apply]
              have hsum : (∑ j : Fin n, h * A i₁ j * (h * B j i₂)) = h * (A * B) i₁ i₂ := by
                rw [Matrix.mul_apply, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => central_mul_mul hhc hh
              rw [hsum, hAB, Matrix.diagonal_apply]
              split_ifs <;> simp
          refine ⟨h * c, Or.inr ⟨⟨hv, hvc, hvcov⟩, hhc0, ?_⟩, ?_⟩
          · rw [mul_assoc, hen_ge n c ⟨hc, hcc, hcov⟩]
          · rw [mul_assoc, Semigroup.mem_center_iff.mp hhc c, ← mul_assoc, hh.eq]
        · refine ⟨h * fn n, Or.inl ⟨isIdempotentElem_central_mul hhc hh (hfn n),
              Semigroup.mem_center_iff.mpr fun t => by
                rw [← mul_assoc, Semigroup.mem_center_iff.mp hhc t, mul_assoc,
                  Semigroup.mem_center_iff.mp (hfnc n) t, ← mul_assoc],
              hhf, by rw [mul_assoc, (hfn n).eq]⟩,
            by rw [mul_assoc, Semigroup.mem_center_iff.mp hhc (fn n), ← mul_assoc, hh.eq]⟩)
    have hloc : ∀ v : ↥F, ∃ (a b : Fin n → R),
        (∀ j, v.val * a j = a j ∧ a j * g = a j ∧ v.val * b j = b j ∧ g * b j = b j) ∧
        ∑ j : Fin n, a j * b j = v.val * en n := by
      intro v
      rcases hF1 v.val v.property with ⟨-, -, -, hvfn⟩ | ⟨⟨hvi, hvc, A, B, hA, hB, hAB⟩, -, hven⟩
      · refine ⟨fun _ => 0, fun _ => 0, fun _ => by simp, ?_⟩
        simp only [mul_zero, Finset.sum_const_zero]
        symm
        change v.val * (1 - fn n) = 0
        rw [mul_sub, mul_one, hvfn, sub_self]
      · refine ⟨fun j => A 0 j, fun j => B j 0, fun j => ⟨(hA 0 j).1, (hA 0 j).2, ?_, (hB j 0).1⟩, ?_⟩
        · rw [← Semigroup.mem_center_iff.mp hvc (B j 0), (hB j 0).2]
        · have h1 := congrFun (congrFun hAB 0) 0
          rw [Matrix.mul_apply, Matrix.diagonal_apply_eq] at h1
          rw [h1, hven]
    choose aF bF hloc_eq hloc_sum using hloc
    have hForth : ∀ v₁ v₂ : ↥F, v₁ ≠ v₂ → v₁.val * v₂.val = 0 := fun v₁ v₂ hne =>
      hF2 v₁.val v₁.property v₂.val v₂.property fun h => hne (Subtype.ext h)
    have hA_ex : ∀ j : Fin n, ∃ A : R, ∀ v : ↥F, v.val * A = aF v j := fun j =>
      exists_mul_eq_of_orthogonal' hbaer hForth fun v => (hloc_eq v j).1
    have hB_ex : ∀ j : Fin n, ∃ B : R, ∀ v : ↥F, v.val * B = bF v j := fun j =>
      exists_mul_eq_of_orthogonal' hbaer hForth fun v => (hloc_eq v j).2.2.1
    choose A hA using hA_ex
    choose B hB using hB_ex
    refine ⟨Matrix.of fun _ j => en n * A j * g, Matrix.of fun j _ => g * B j * en n, ?_, ?_, ?_⟩
    · intro _ j; simp only [Matrix.of_apply]
      exact ⟨by rw [← mul_assoc, ← mul_assoc, (hen n).eq], by rw [mul_assoc, hg.eq]⟩
    · intro j _; simp only [Matrix.of_apply]
      exact ⟨by rw [← mul_assoc, ← mul_assoc, hg.eq], by rw [mul_assoc, (hen n).eq]⟩
    · ext i₁ i₂
      have hi1 : i₁ = 0 := Subsingleton.elim _ _
      have hi2 : i₂ = 0 := Subsingleton.elim _ _
      subst hi1; subst hi2
      rw [Matrix.mul_apply, Matrix.diagonal_apply_eq]
      simp only [Matrix.of_apply]
      refine sub_eq_zero.mp (hFfaith _ fun v hv => ?_)
      have hv_idem : IsIdempotentElem v ∧ v ∈ Set.center R := by
        rcases hF1 v hv with ⟨hvi, hvc, -, -⟩ | ⟨⟨hvi, hvc, -⟩, -, -⟩
        · exact ⟨hvi, hvc⟩
        · exact ⟨hvi, hvc⟩
      have hvcomm := Semigroup.mem_center_iff.mp hv_idem.2
      rw [sub_mul, Finset.sum_mul]
      rcases hF1 v hv with ⟨-, -, -, hvfn⟩ | ⟨-, -, hven⟩
      · have hven0 : en n * v = 0 := by
          change (1 - fn n) * v = 0
          rw [sub_mul, one_mul, ← Semigroup.mem_center_iff.mp (hfnc n) v, hvfn, sub_self]
        rw [hven0, sub_zero]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [mul_assoc, mul_assoc (g * B j), hven0, mul_zero, mul_zero]
      · rw [hvcomm (en n)]
        have hterm : ∀ j : Fin n, (en n * A j * g) * (g * B j * en n) * v =
            aF ⟨v, hv⟩ j * bF ⟨v, hv⟩ j := fun j => by
          have hvc1 : v * (en n * A j * g) = aF ⟨v, hv⟩ j * en n := by
            calc v * (en n * A j * g) = en n * (v * A j) * g := by
                  rw [← mul_assoc, ← mul_assoc, ← hvcomm (en n)]; noncomm_ring
              _ = (aF ⟨v, hv⟩ j * g) * en n := by
                  rw [hA j ⟨v, hv⟩, mul_assoc, Semigroup.mem_center_iff.mp (henc n)]
              _ = aF ⟨v, hv⟩ j * en n := by rw [(hloc_eq ⟨v, hv⟩ j).2.1]
          have hvc2 : v * (g * B j * en n) = bF ⟨v, hv⟩ j * en n := by
            calc v * (g * B j * en n) = g * (v * B j) * en n := by
                  rw [← mul_assoc, ← mul_assoc, ← hvcomm g]; noncomm_ring
              _ = bF ⟨v, hv⟩ j * en n := by rw [hB j ⟨v, hv⟩, (hloc_eq ⟨v, hv⟩ j).2.2.2]
          have hen_en : en n * en n = en n := (hen n).eq
          calc (en n * A j * g) * (g * B j * en n) * v
              = (v * (en n * A j * g)) * (v * (g * B j * en n)) := by
                rw [hvcomm, ← central_mul_mul hv_idem.2 hv_idem.1]
            _ = (aF ⟨v, hv⟩ j * en n) * (bF ⟨v, hv⟩ j * en n) := by rw [hvc1, hvc2]
            _ = aF ⟨v, hv⟩ j * bF ⟨v, hv⟩ j * en n := by
                rw [mul_assoc (aF ⟨v, hv⟩ j), ← mul_assoc (en n),
                  ← Semigroup.mem_center_iff.mp (henc n) (bF ⟨v, hv⟩ j), mul_assoc, mul_assoc, hen_en]
            _ = aF ⟨v, hv⟩ j * (v * bF ⟨v, hv⟩ j) * en n := by
                rw [(hloc_eq ⟨v, hv⟩ j).2.2.1]
            _ = aF ⟨v, hv⟩ j * (v * en n) * bF ⟨v, hv⟩ j := by
                rw [mul_assoc (aF ⟨v, hv⟩ j), mul_assoc v,
                  Semigroup.mem_center_iff.mp (henc n), ← mul_assoc v, ← mul_assoc]
            _ = aF ⟨v, hv⟩ j * bF ⟨v, hv⟩ j := by
                rw [hven, mul_assoc, (hloc_eq ⟨v, hv⟩ j).2.2.1]
        simp_rw [hterm]
        rw [hloc_sum ⟨v, hv⟩, sub_self]
  -- Step 4: Case split on whether `en N = 1` for some `N`.
  by_cases hbound : ∃ N : ℕ, en N = 1
  · -- Case A: `en N = 1`, so `1` is a sum of `N` abelian idempotents; every prime quotient has
    -- finite left length `≤ N`, hence is Artinian and strongly π-regular.
    obtain ⟨N, hN⟩ := hbound
    have hcov1 : CopiesEmbeds 1 (1 : R) N g := hN ▸ hen_cov N
    obtain ⟨A, B, hA, -, hAB⟩ := hcov1
    have hfull : ∑ j : Fin N, A 0 j * g * B j 0 = 1 := by
      have h1 := congrFun (congrFun hAB 0) 0
      rw [Matrix.mul_apply, Matrix.diagonal_apply_eq] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => by rw [(hA 0 j).2]
    obtain ⟨h, hhi, hhab, -, -, hsum⟩ :=
      exists_orthogonal_abelian_sum_of_full hreg hg hgab hfull IsIdempotentElem.one
    refine FisherSnider.P_45_of_forall_isPrimeIdeal fun P hP => ?_
    obtain ⟨-, hprimeQ⟩ := MarkovMaxPI.quotient_of_isPrimeIdeal hP
    let Q := P.ringCon.Quotient
    let π := P.ringCon.mk'
    have hπ := P.ringCon.mk'_surjective
    have hregQ : IsVonNeumannRegular Q := fun q => by
      obtain ⟨r, rfl⟩ := hπ q
      obtain ⟨y, hy⟩ := hreg r
      exact ⟨π y, by rw [← map_mul, ← map_mul, ← hy]⟩
    have hlen : Module.length Q Q ≤ N := by
      refine FPFBoundedIndex.length_le_of_sum_eq_one (fun i => π (h i)) ?_ ?_
      · rw [← map_sum, hsum, map_one]
      · intro i hi0
        exact isSimpleModule_span_of_isAbelianIdem hprimeQ hregQ ((hhi i).map π)
          (isAbelianIdem_map_of_surjective hreg π hπ (hhi i) (hhab i)) hi0
    have hfin : IsFiniteLength Q Q :=
      Module.length_ne_top_iff.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top N) hlen)
    have : IsArtinianRing Q := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).2
    exact P_45_of_isArtinianRing
  · -- Case B: `en n ≠ 1` for all `n`. Form the proper two-sided ideal `I = ⋃_n R e_n` and
    -- extend to a maximal two-sided ideal `M`.
    push Not at hbound
    let I : TwoSidedIdeal R := TwoSidedIdeal.mk' {x : R | ∃ n : ℕ, x * en n = x}
      ⟨0, zero_mul _⟩
      (by
        rintro x y ⟨n, hx⟩ ⟨m, hy⟩
        refine ⟨max n m, ?_⟩
        rw [add_mul, ← hx, mul_assoc, hen_mono n (max n m) (le_max_left n m), hx,
          ← hy, mul_assoc, hen_mono m (max n m) (le_max_right n m), hy])
      (by rintro x ⟨n, hx⟩; exact ⟨n, by rw [neg_mul, hx]⟩)
      (by rintro a x ⟨n, hx⟩; exact ⟨n, by rw [mul_assoc, hx]⟩)
      (by
        rintro x b ⟨n, hx⟩
        exact ⟨n, by rw [mul_assoc, Semigroup.mem_center_iff.mp (henc n) b, ← mul_assoc, hx]⟩)
    have hItop : I ≠ ⊤ := fun htop => by
      have h1 : (1 : R) ∈ I := htop ▸ TwoSidedIdeal.mem_top R
      rw [TwoSidedIdeal.mem_mk'] at h1
      obtain ⟨n, hn⟩ := h1
      rw [one_mul] at hn
      exact hbound n hn
    obtain ⟨M, hM, hIM⟩ := TwoSidedIdeal.exists_le_coatom hItop
    let Q := M.ringCon.Quotient
    let π := M.ringCon.mk'
    have hπe_zero : ∀ n, π (en n) = 0 := fun n =>
      (MarkovMaxPI.mk'_eq_zero_iff M _).mpr (hIM ((TwoSidedIdeal.mem_mk' ..).mpr ⟨n, (hen n).eq⟩))
    have hπ1e : ∀ n, π (1 - en n) = 1 := fun n => by
      rw [map_sub, map_one, hπe_zero n, sub_zero]
    -- Produce `k` nonzero pairwise orthogonal idempotents in `Q` for every `k > 0`.
    exfalso
    refine not_isArtinianRing_of_forall_orthogonal (S := Q) (fun k hk => ?_) (hart M hM)
    set u : R := 1 - en k with hudef
    have hu : IsIdempotentElem u := (hen k).one_sub
    have huc : u ∈ Set.center R := one_sub_mem_center (henc k)
    have hucomm := Semigroup.mem_center_iff.mp huc
    -- No nonzero central idempotent under `u` embeds in `k` copies of `g`.
    have hu_no : ∀ c : R, IsIdempotentElem c → c ∈ Set.center R → c * u = c →
        CopiesEmbeds 1 c k g → c = 0 := by
      intro c hc hcc hcu hcov
      have hce : c * en k = c := hen_ge k c ⟨hc, hcc, hcov⟩
      calc c = c * (1 - en k) := hcu.symm
        _ = c - c * en k := by rw [mul_sub, mul_one]
        _ = 0 := by rw [hce, sub_self]
    -- Maximal `k`-tuple decomposition `u = ∑ h j + w`.
    obtain ⟨h, w, hhi, hhu, hho, hhiso, hw, huw, hwu, -, hsum, hmax⟩ :=
      exists_maximal_iso_tuple_decomp hreg hinj hdf hk hu
    let j₀ : Fin k := ⟨0, hk⟩
    -- Peel `h j₀` out of `w` `k` times.
    obtain ⟨v, q, hv, hvc, hvu, hcov_w, hqi, hqvw, hqo, hqiso⟩ :=
      exists_peeling_central hreg hinj hu huc hw (hhi j₀) k
    have hvcomm := Semigroup.mem_center_iff.mp hvc
    -- `v * h j₀ = 0` by maximality of `w`!
    have hvh0 : v * h j₀ = 0 := by
      by_contra hne
      have hq0_ne : q j₀ ≠ 0 := by
        intro h0
        obtain ⟨α, β, hα1, -, -, -, -, hβα⟩ := hqiso j₀
        apply hne
        calc v * h j₀ = β * α := hβα.symm
          _ = β * (q j₀ * α) := by rw [hα1]
          _ = 0 := by rw [h0, zero_mul, mul_zero]
      refine hmax ⟨q, hqi, fun j => ?_, hqo, fun i j => (hqiso i).trans (hqiso j).symm, hq0_ne⟩
      calc q j * w = q j * (v * w) * w := by rw [(hqvw j).2]
        _ = q j * (v * (w * w)) := by rw [mul_assoc, mul_assoc]
        _ = q j := by rw [hw.eq, (hqvw j).2]
    -- Hence `v * h j = 0` for all `j`, so `v * w = v`, and peeling `g` out of `v` gives `v = 0`!
    have hvh_all : ∀ j : Fin k, v * h j = 0 := fun j => by
      obtain ⟨α, β, -, hα2, -, -, hαβ, -⟩ := hhiso j j₀
      calc v * h j = v * (α * h j₀ * β) := by rw [hα2, hαβ]
        _ = α * (v * h j₀) * β := by rw [← mul_assoc, ← mul_assoc, ← hvcomm α]; noncomm_ring
        _ = 0 := by rw [hvh0, mul_zero, zero_mul]
    have hvw_eq : v * w = v := by
      have hv_sum : v * ∑ j : Fin k, h j = 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun j _ => hvh_all j
      calc v * w = v * ((∑ j : Fin k, h j) + w) - v * ∑ j : Fin k, h j := by noncomm_ring
        _ = v * u - 0 := by rw [hsum, hv_sum]
        _ = v := by rw [sub_zero, hvu]
    have hv0 : v = 0 := by
      have hvg : IsIdempotentElem (v * g) := isIdempotentElem_central_mul hvc hv hg
      obtain ⟨v', q', hv', hv'c, hv'v, hcov_v, hq'i, hq'v', hq'o, hq'iso⟩ :=
        exists_peeling_central hreg hinj hv hvc hv hvg k
      have hvv' : IsIdempotentElem (v - v') := by
        change (v - v') * (v - v') = v - v'
        have hv'v2 : v * v' = v' := (hvcomm v').symm.trans hv'v
        rw [sub_mul, mul_sub, mul_sub, hv.eq, hv'v2, hv'v, hv'.eq]; abel
      have hvv'c : v - v' ∈ Set.center R := Semigroup.mem_center_iff.mpr fun t => by
        rw [mul_sub, sub_mul, hvcomm t, Semigroup.mem_center_iff.mp hv'c t]
      have hvv'u : (v - v') * u = v - v' := by rw [sub_mul, hvu, ← hv'v, mul_assoc, hvu]
      have hvv'_cov : CopiesEmbeds 1 (v - v') k g := by
        have hmul : (v - v') * v = v - v' := by rw [sub_mul, hv.eq, hv'v]
        rw [hmul] at hcov_v
        have hstep : CopiesEmbeds k (v * g) k g := by
          simpa only [mul_one] using
            (CopiesEmbeds.one_iff_embeds.mpr (Embeds.of_mul_eq hvg hg (by rw [mul_assoc, hg.eq]))).mul_nat k
        exact hcov_v.trans hstep
      have hvv'0 : v - v' = 0 := hu_no (v - v') hvv' hvv'c hvv'u hvv'_cov
      have hv'eq : v' = v := (sub_eq_zero.mp hvv'0).symm
      rw [hv'eq] at hq'v' hq'iso
      have hvg0 : v * g = 0 := by
        by_contra hvg_ne
        have hq'0_ne : q' j₀ ≠ 0 := by
          intro h0
          obtain ⟨α, β, hα1, -, -, -, -, hβα⟩ := hq'iso j₀
          apply hvg_ne
          calc v * g = v * (v * g) := by rw [← mul_assoc, hv.eq]
            _ = β * α := hβα.symm
            _ = β * (q' j₀ * α) := by rw [hα1]
            _ = 0 := by rw [h0, zero_mul, mul_zero]
        refine hmax ⟨q', hq'i, fun j => ?_, hq'o, fun i j => (hq'iso i).trans (hq'iso j).symm, hq'0_ne⟩
        calc q' j * w = q' j * (v * v) * w := by rw [(hq'v' j).2]
          _ = q' j * (v * w) := by rw [hv.eq, mul_assoc]
          _ = q' j := by rw [hvw_eq, ← hv.eq, (hq'v' j).2]
      exact hgfaith v fun s => by
        calc v * s * g = s * v * g := by rw [← hvcomm s]
          _ = s * (v * g) := by rw [mul_assoc]
          _ = 0 := by rw [hvg0, mul_zero]
    rw [hv0, sub_zero, huw] at hcov_w
    have hw_mem : w ∈ TwoSidedIdeal.span ({h j₀} : Set R) :=
      mem_twoSidedIdeal_span_of_copiesEmbeds hcov_w
    have hh_mem : ∀ j : Fin k, h j ∈ TwoSidedIdeal.span ({h j₀} : Set R) := fun j => by
      obtain ⟨α, β, -, hα2, -, -, hαβ, -⟩ := hhiso j j₀
      rw [← hαβ, ← hα2]
      exact (TwoSidedIdeal.span ({h j₀} : Set R)).mul_mem_right _ β
        ((TwoSidedIdeal.span ({h j₀} : Set R)).mul_mem_left α (h j₀)
          (TwoSidedIdeal.subset_span (Set.mem_singleton _)))
    have hu_mem : u ∈ TwoSidedIdeal.span ({h j₀} : Set R) := by
      rw [← hsum]
      exact (TwoSidedIdeal.span ({h j₀} : Set R)).add_mem
        (Submodule.sum_mem (TwoSidedIdeal.span ({h j₀} : Set R)).asIdeal fun j _ => hh_mem j)
        hw_mem
    have hπh0 : π (h j₀) ≠ 0 := by
      intro h0
      have hle : TwoSidedIdeal.span ({h j₀} : Set R) ≤ M :=
        TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr
          ((MarkovMaxPI.mk'_eq_zero_iff M _).mp h0))
      have hu0 : π u = 0 := (MarkovMaxPI.mk'_eq_zero_iff M u).mpr (hle hu_mem)
      have : IsSimpleRing Q := TwoSidedIdeal.isSimpleRing_ringCon_quotient_of_isCoatom hM
      have hntQ : Nontrivial Q := inferInstance
      exact one_ne_zero ((hπ1e k).symm.trans hu0)
    refine ⟨fun j => π (h j), fun j => (hhi j).map π,
      fun i j hij => by rw [← map_mul, hho i j hij, map_zero], fun j hj0 => hπh0 ?_⟩
    dsimp only at hj0
    obtain ⟨α, β, -, hα2, -, -, hαβ, -⟩ := hhiso j₀ j
    rw [← hαβ, ← hα2, map_mul, map_mul, hj0, mul_zero, zero_mul]

end MainTheorem

end DartLean.DFRegularSIQuotient
