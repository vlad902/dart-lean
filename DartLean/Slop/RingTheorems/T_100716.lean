module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_174.Def
public import DartLean.Slop.RingProperties.P_117.Def
public import DartLean.Slop.CommutativeAlgebra.CohenMacaulayLowDim
public import DartLean.Slop.RingTheorems.T_292
public import DartLean.Slop.Completion.LinearCompact

@[expose] public section

universe u v w

namespace DartLean

/-! # `T_100716` — commutative ∧ almost maximal ∧ countable ⟹ Cohen–Macaulay

**Proof.**  This project's own argument.

1. *A countable linearly compact module is Artinian* (`CountableAlmostMaximal.isArtinian`).  A
   strictly descending chain `N₀ > N₁ > ⋯` with `yₖ ∈ Nₖ ∖ Nₖ₊₁` gives, for every `S ⊆ ℕ`, the
   finitely solvable system `x ≡ Σ_{k<n, k∈S} yₖ (mod Nₙ)`; distinct `S` have distinct solutions
   (at the first index `j` where they differ the partial sums differ by `±y_j ∉ N_{j+1}`), so
   `Set ℕ` would inject into the countable module.
2. Hence `R ⧸ I` is an Artinian ring for every ideal `I ≠ 0`.
3. If `R` is a domain: every nonzero ideal `I ∋ a ≠ 0` is finitely generated (its image in the
   Noetherian ring `R ⧸ (a)` is), and every nonzero prime is maximal (its image in the Artinian ring
   `R ⧸ (a)` is), so `R` is a reduced Noetherian ring of dimension `≤ 1`, hence Cohen–Macaulay
   (`isCohenMacaulayRing_of_isReduced_of_ringKrullDim_le_one`).
4. Otherwise `ab = 0` with `a, b ≠ 0`: `R ⧸ (a)` is Artinian and `(a)` is an image of the Artinian
   module `R ⧸ (b)` (`r ↦ ra`), so `R` is Artinian, hence Cohen–Macaulay (`T_292`).

**Statement vs. entry.**  Same as the entry; `commutative` is listed explicitly although `P_174`
already implies it. -/

namespace CountableAlmostMaximal

/-- **A countable linearly compact module is Artinian.** -/
theorem isArtinian {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    [Countable M] (h : IsLinearlyCompact R M) : IsArtinian R M := by
  classical
  refine (RelEmbedding.wellFounded_iff_isEmpty
    (r := ((· < ·) : Submodule R M → Submodule R M → Prop))).mpr ⟨fun f ↦ ?_⟩
  have hlt : ∀ {n m : ℕ}, n < m → f m < f n := fun hnm ↦ f.map_rel_iff.mpr hnm
  have hanti : ∀ {n m : ℕ}, n ≤ m → f m ≤ f n := fun hnm ↦
    (lt_or_eq_of_le hnm).elim (fun h ↦ (hlt h).le) (fun h ↦ h ▸ le_rfl)
  have hex : ∀ n, ∃ y ∈ f n, y ∉ f (n + 1) := fun n ↦ IsConcreteLE.exists_of_lt (hlt n.lt_succ_self)
  choose y hy hy' using hex
  set a : Set ℕ → ℕ → M := fun S n ↦ ∑ k ∈ Finset.range n, if k ∈ S then y k else 0 with ha
  have hcoh : ∀ (S : Set ℕ) {n m : ℕ}, n ≤ m → a S m - a S n ∈ f n := by
    intro S n m hnm
    rw [ha, ← Finset.sum_Ico_eq_sub _ hnm]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hnk : n ≤ k := (Finset.mem_Ico.mp hk).1
    by_cases hkS : k ∈ S
    · simp only [hkS, ite_true]
      exact hanti hnk (hy k)
    · simp [hkS]
  have hsol : ∀ S : Set ℕ, ∃ x : M, ∀ n, x - a S n ∈ f n := by
    intro S
    refine h.system (fun n : ℕ ↦ f n) (a S) fun s ↦ ?_
    refine ⟨a S (s.sup id + 1), fun n hn ↦ hcoh S ?_⟩
    exact le_trans (Finset.le_sup (f := id) hn) (Nat.le_succ _)
  choose F hF using hsol
  have hinj : Function.Injective F := by
    intro S S' hSS'
    by_contra hne
    have hex : ∃ j, (j ∈ S) ≠ (j ∈ S') := by
      by_contra hall
      push Not at hall
      exact hne (Set.ext fun j ↦ by rw [hall j])
    set j := Nat.find hex with hj
    have hjne : (j ∈ S) ≠ (j ∈ S') := Nat.find_spec hex
    have hlt' : ∀ k < j, (k ∈ S) = (k ∈ S') := fun k hk ↦
      not_not.mp (Nat.find_min hex (hj ▸ hk))
    have hdiff : a S (j + 1) - a S' (j + 1) = (if j ∈ S then y j else 0)
        - (if j ∈ S' then y j else 0) := by
      rw [ha]
      simp only [Finset.sum_range_succ]
      rw [Finset.sum_congr rfl (fun k hk ↦ by rw [hlt' k (Finset.mem_range.mp hk)])]
      abel
    have hmem : a S (j + 1) - a S' (j + 1) ∈ f (j + 1) := by
      have h1 := hF S (j + 1)
      have h2 := hF S' (j + 1)
      rw [hSS'] at h1
      have : a S (j + 1) - a S' (j + 1) = -(F S' - a S (j + 1)) + (F S' - a S' (j + 1)) := by
        abel
      rw [this]
      exact add_mem (neg_mem h1) h2
    rw [hdiff] at hmem
    refine hy' j ?_
    by_cases hS : j ∈ S
    · have hS' : j ∉ S' := by simpa [hS] using hjne
      simpa [hS, hS'] using hmem
    · have hS' : j ∈ S' := by simpa [hS] using Ne.symm hjne
      simpa [hS, hS'] using neg_mem hmem
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat M
  exact Function.cantor_injective (g ∘ F) (hg.comp hinj)

variable {A : Type u} [CommRing A] [Countable A]

/-- Under the hypotheses of T_100716, every proper-by-a-nonzero-ideal quotient is Artinian. -/
theorem isArtinianRing_quotient (h : ∀ I : Ideal A, I ≠ ⊥ → IsLinearlyCompact (A ⧸ I) (A ⧸ I))
    {I : Ideal A} (hI : I ≠ ⊥) : IsArtinianRing (A ⧸ I) := by
  have : Countable (A ⧸ I) := Ideal.Quotient.mk_surjective.countable
  exact isArtinian (h I hI)

/-- **T_100716, core**: a countable commutative ring all of whose quotients by nonzero ideals are
linearly compact is Noetherian and Cohen–Macaulay. -/
theorem isCohenMacaulayRing (h : ∀ I : Ideal A, I ≠ ⊥ → IsLinearlyCompact (A ⧸ I) (A ⧸ I)) :
    IsNoetherianRing A ∧ IsCohenMacaulayRing A := by
  have hq := fun {I : Ideal A} (hI : I ≠ ⊥) ↦ isArtinianRing_quotient h hI
  by_cases hdom : IsDomain A
  · -- every nonzero ideal is finitely generated
    have hspan : ∀ {a : A}, a ≠ 0 → Ideal.span {a} ≠ ⊥ := fun ha h0 ↦
      ha (Ideal.span_singleton_eq_bot.mp h0)
    have hnoeth : IsNoetherianRing A := by
      refine ⟨fun I ↦ ?_⟩
      by_cases hI : I = ⊥
      · rw [hI]; exact Submodule.fg_bot
      obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      have := hq (hspan ha0)
      have hfg' : ((Ideal.map (Ideal.Quotient.mk (Ideal.span {a})) I).restrictScalars A).FG :=
        (IsNoetherian.noetherian _).restrictScalars_of_surjective Ideal.Quotient.mk_surjective
      have heq : (Ideal.map (Ideal.Quotient.mk (Ideal.span {a})) I).restrictScalars A =
          I.map (Ideal.span {a}).mkQ := by
        ext x
        simp only [Submodule.restrictScalars_mem, Submodule.mem_map, Submodule.mkQ_apply]
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
        rfl
      refine Submodule.fg_of_fg_map_of_fg_inf_ker (Ideal.span {a}).mkQ (heq ▸ hfg') ?_
      rw [Submodule.ker_mkQ, inf_eq_right.mpr ((Ideal.span_singleton_le_iff_mem I).mpr haI)]
      exact ⟨{a}, by simp⟩
    have hdim : Ring.KrullDimLE 1 A := by
      refine Ring.krullDimLE_one_iff_of_noZeroDivisors.mpr fun P hP hprime ↦ ?_
      obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
      have := hq (hspan ha0)
      have hle : Ideal.span {a} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr haP
      have hmap : (P.map (Ideal.Quotient.mk (Ideal.span {a}))).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (by rwa [Ideal.mk_ker])
      have hmax := hmap.isMaximal'
      have := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk (Ideal.span {a}))
        Ideal.Quotient.mk_surjective (K := P.map (Ideal.Quotient.mk (Ideal.span {a})))
      rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        sup_eq_left.mpr hle] at this
    exact ⟨hnoeth, isCohenMacaulayRing_of_isReduced_of_ringKrullDim_le_one A
      (Ring.krullDimLE_iff.mp hdim)⟩
  · -- otherwise `A` is Artinian
    have hart : IsArtinianRing A := by
      cases subsingleton_or_nontrivial A
      · infer_instance
      obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : A, a * b = 0 ∧ a ≠ 0 ∧ b ≠ 0 := by
        by_contra hne
        push Not at hne
        have : NoZeroDivisors A := ⟨fun {x y} hxy ↦ or_iff_not_imp_left.mpr (hne x y hxy)⟩
        exact hdom (NoZeroDivisors.to_isDomain A)
      have hspan : ∀ {c : A}, c ≠ 0 → Ideal.span {c} ≠ ⊥ := fun hc h0 ↦
        hc (Ideal.span_singleton_eq_bot.mp h0)
      have := hq (hspan ha)
      have := hq (hspan hb)
      have hQa : IsArtinian A (A ⧸ Ideal.span {a}) :=
        isArtinian_of_surjective_algebraMap (R := A ⧸ Ideal.span {a}) Ideal.Quotient.mk_surjective
      have hQb : IsArtinian A (A ⧸ Ideal.span {b}) :=
        isArtinian_of_surjective_algebraMap (R := A ⧸ Ideal.span {b}) Ideal.Quotient.mk_surjective
      set g : A →ₗ[A] A := LinearMap.toSpanSingleton A A a
      have hker : Ideal.span {b} ≤ LinearMap.ker g := by
        rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
        simp [g, mul_comm b a, hab]
      set g' := (Ideal.span {b}).liftQ g hker
      have hrange : LinearMap.range g' = Ideal.span {a} := by
        rw [Submodule.range_liftQ]
        exact (LinearMap.span_singleton_eq_range A A a).symm
      have hK : IsArtinian A (LinearMap.range g') :=
        isArtinian_of_surjective _ g'.rangeRestrict g'.surjective_rangeRestrict
      rw [hrange] at hK
      exact (isArtinian_iff_submodule_quotient (Ideal.span {a})).mpr ⟨hK, hQa⟩
    exact ⟨inferInstance, ⟨fun p hp ↦ isCohenMacaulayLocalRing_of_isArtinianRing
      (Localization.AtPrime p)⟩⟩

end CountableAlmostMaximal

variable {R : Type u} [Ring R]

/-- **T_100716** (matching `T_100716/LOG.yaml`, side codes `0:1 ∧ 0:174 ∧ 0:149 ⟹ 0:117`):
*commutative ∧ almost maximal ring ∧ countable ⟹ Cohen–Macaulay.* -/
@[dart_ring_theorem]
theorem T_100716 : P_1 R ∧ P_174 R ∧ P_149 R → P_117 R := by
  rintro ⟨_, ⟨hc, h174⟩, h149⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : Countable R := h149
  refine ⟨hc, CountableAlmostMaximal.isCohenMacaulayRing fun I hI ↦ ?_⟩
  obtain ⟨_, h⟩ := h174 I hI
  exact (p170_left_iff_isLinearlyCompact (R ⧸ I)).mp h

end DartLean
