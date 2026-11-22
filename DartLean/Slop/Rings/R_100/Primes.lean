module

public import DartLean.Slop.Rings.R_100.Def
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.CharZero.Infinite

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # The prime ideals `P_i` of `RING_000100` and the ideals of `R_100 prm`

The combinatorial core of Nagata's example:

* every part `I_i` is finite (`R_100.finite_I`) and `i ≤ |I_i|` (`R_100.natCast_le_card`);
* a nonzero polynomial lies in only finitely many `P_i` (`R_100.finite_setOf_mem_P`): it
  involves finitely many variables, and a polynomial in `P_i = (x_j ∣ j ∈ I_i)` whose variables
  avoid `I_i` is zero (`R_100.eq_zero_of_mem_span_X_image`);
* **infinite prime avoidance for the `P_i`** (`R_100.exists_le_P`): an ideal contained in
  `⋃ i, P_i` is contained in a single `P_i`.  Take `0 ≠ f ∈ J`; for `g ∈ J` the infinitely many
  `f + t g` (`t ∈ ℚ`) lie in finitely many `P_i`, so two of them share a `P_i`, which then contains
  `f` and `g`; hence `J ⊆ ⋃_{f ∈ P_i} P_i`, a finite union, and finite prime avoidance applies.

Consequently every proper ideal of `R_100 prm` lies in some `P_i R_100` (`R_100.exists_le_Q`),
and the maximal ideals of `R_100 prm` are exactly the `P_i R_100` with `I_i ≠ ∅`.
-/

namespace R_100

/-- A polynomial in `(x_j ∣ j ∈ s)` none of whose variables lies in `s` is zero. -/
theorem eq_zero_of_mem_span_X_image {σ R : Type*} [CommRing R] {s : Set σ}
    {f : MvPolynomial σ R} (hf : f ∈ Ideal.span (X '' s : Set (MvPolynomial σ R)))
    (hv : ∀ j ∈ f.vars, j ∉ s) : f = 0 := by
  classical
  have hs : ((f.vars : Set σ)) ⊆ sᶜ := fun j hj => hv j hj
  rw [← aeval_ite_mem_eq_self f hs]
  have hle : Ideal.span (X '' s : Set (MvPolynomial σ R)) ≤
      RingHom.ker (aeval (R := R) (fun i ↦ if i ∈ sᶜ then (X i : MvPolynomial σ R) else 0)) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    simp [hj]
  exact hle hf

/-- `X j ∈ (x_k ∣ k ∈ s)` only if `j ∈ s`. -/
theorem mem_of_X_mem_span_X_image {σ R : Type*} [CommRing R] [Nontrivial R] {s : Set σ} {j : σ}
    (h : (X j : MvPolynomial σ R) ∈ Ideal.span (X '' s : Set (MvPolynomial σ R))) : j ∈ s := by
  by_contra hj
  exact X_ne_zero j (eq_zero_of_mem_span_X_image h (by simpa [vars_X] using hj))

variable (prm : R_100.Param)

theorem index_eq {a b j : ℕ} (ha : j ∈ prm.I a) (hb : j ∈ prm.I b) : a = b :=
  (prm.partition j).unique ha hb

/-- Every part is finite: `|I_i| < |I_{i+1}| ≤ ℵ₀`. -/
theorem finite_I (i : ℕ) : (prm.I i).Finite :=
  Cardinal.lt_aleph0_iff_set_finite.mp
    ((prm.card_lt i).trans_le (Cardinal.mk_le_aleph0 (α := prm.I (i + 1))))

/-- `i ≤ |I_i|`. -/
theorem natCast_le_card (i : ℕ) : (i : Cardinal) ≤ Cardinal.mk (prm.I i) := by
  induction i with
  | zero => simp
  | succ n ih =>
    have h := ih.trans_lt (prm.card_lt n)
    rw [Nat.cast_succ]
    exact Cardinal.add_one_le_of_lt h

theorem X_mem_P {i j : ℕ} (hj : j ∈ prm.I i) : (X j : R_100Poly) ∈ R_100P prm i :=
  Ideal.subset_span ⟨j, hj, rfl⟩

theorem mem_I_of_X_mem_P {i j : ℕ} (h : (X j : R_100Poly) ∈ R_100P prm i) : j ∈ prm.I i :=
  mem_of_X_mem_span_X_image h

/-- `P_i ≤ P_j` with `I_i ≠ ∅` forces `i = j`. -/
theorem eq_of_P_le {i j : ℕ} (hne : (prm.I i).Nonempty) (h : R_100P prm i ≤ R_100P prm j) :
    i = j := by
  obtain ⟨a, ha⟩ := hne
  exact index_eq prm ha (mem_I_of_X_mem_P prm (h (X_mem_P prm ha)))

/-- A nonzero polynomial in `P_i` involves a variable from `I_i`. -/
theorem exists_vars_mem_I {i : ℕ} {f : R_100Poly} (hf : f ∈ R_100P prm i) (h0 : f ≠ 0) :
    ∃ j ∈ f.vars, j ∈ prm.I i := by
  by_contra h
  push Not at h
  exact h0 (eq_zero_of_mem_span_X_image hf h)

/-- A nonzero polynomial lies in only finitely many `P_i`. -/
theorem finite_setOf_mem_P {f : R_100Poly} (h0 : f ≠ 0) : {i | f ∈ R_100P prm i}.Finite := by
  have hsub : {i | f ∈ R_100P prm i} ⊆ ⋃ j ∈ (f.vars : Set ℕ), {i | j ∈ prm.I i} := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := exists_vars_mem_I prm hi h0
    exact Set.mem_biUnion (x := j) hj hji
  refine Set.Finite.subset (Set.Finite.biUnion f.vars.finite_toSet fun j _ => ?_) hsub
  exact Set.Subsingleton.finite fun a ha b hb => index_eq prm ha hb

/-- **Infinite prime avoidance for the `P_i`.**  An ideal of `ℚ[x]` contained in `⋃ i, P_i` is
contained in a single `P_i`. -/
theorem exists_le_P (J : Ideal R_100Poly) (hJ : (J : Set R_100Poly) ⊆ ⋃ i, (R_100P prm i : Set _)) :
    ∃ i, J ≤ R_100P prm i := by
  classical
  by_cases hbot : J = ⊥
  · exact ⟨0, hbot ▸ bot_le⟩
  obtain ⟨f, hfJ, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  set F := (finite_setOf_mem_P prm hf0).toFinset with hF
  have hmemF : ∀ i, i ∈ F ↔ f ∈ R_100P prm i := fun i => by simp [hF]
  -- `J ⊆ ⋃_{i ∈ F} P_i`
  have hcov : (J : Set R_100Poly) ⊆ ⋃ i ∈ (↑F : Set ℕ), (R_100P prm i : Set _) := by
    intro g hgJ
    -- the finitely many indices whose part meets the variables of `f` or `g`
    set G : Set ℕ := ⋃ j ∈ ((f.vars ∪ g.vars : Finset ℕ) : Set ℕ), {i | j ∈ prm.I i} with hG
    have hGfin : G.Finite :=
      Set.Finite.biUnion (Finset.finite_toSet _) fun j _ =>
        Set.Subsingleton.finite fun a ha b hb => index_eq prm ha hb
    -- for `t` outside a subsingleton, `f + C t * g ≠ 0`, and then it lies in some `P_i`, `i ∈ G`
    have hidx : ∀ t : ℚ, f + C t * g ≠ 0 → ∃ i ∈ G, f + C t * g ∈ R_100P prm i := by
      intro t ht
      have hmem : f + C t * g ∈ J := J.add_mem hfJ (J.mul_mem_left _ hgJ)
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hJ hmem)
      obtain ⟨j, hjv, hji⟩ := exists_vars_mem_I prm hi ht
      have hjv' : j ∈ f.vars ∪ g.vars := by
        have h1 := vars_add_subset f (C t * g) hjv
        rcases Finset.mem_union.mp h1 with h1 | h1
        · exact Finset.mem_union_left _ h1
        · rcases Finset.mem_union.mp (vars_mul (C t) g h1) with h2 | h2
          · simp [vars_C] at h2
          · exact Finset.mem_union_right _ h2
      exact ⟨i, Set.mem_biUnion (x := j) (by simpa using hjv') hji, hi⟩
    -- the set of good `t` is infinite
    have hbad : {t : ℚ | f + C t * g = 0}.Subsingleton := by
      intro s hs t ht
      by_contra hst
      have hs' : f + C s * g = 0 := hs
      have ht' : f + C t * g = 0 := ht
      have hg : C (s - t) * g = 0 := by
        rw [map_sub, sub_mul, sub_eq_zero]; exact add_left_cancel (hs'.trans ht'.symm)
      have hg0 : g = 0 := by
        rcases mul_eq_zero.mp hg with h | h
        · exact absurd (C_injective _ _ (h.trans (map_zero C).symm)) (sub_ne_zero.mpr hst)
        · exact h
      rw [hg0, mul_zero, add_zero] at hs'
      exact hf0 hs'
    have hinf : {t : ℚ | f + C t * g ≠ 0}.Infinite := by
      have : {t : ℚ | f + C t * g ≠ 0} = {t : ℚ | f + C t * g = 0}ᶜ := rfl
      rw [this]
      exact Set.Finite.infinite_compl hbad.finite
    choose! k hkG hkP using hidx
    obtain ⟨s, hs, t, ht, hst, hk⟩ :=
      Set.Infinite.exists_ne_map_eq_of_mapsTo hinf (f := k) (fun t ht => hkG t ht) hGfin
    have hs' := hkP s hs
    have ht' := hkP t ht
    rw [hk] at hs'
    set i := k t
    have hgi : g ∈ R_100P prm i := by
      have hdiff : C (s - t) * g ∈ R_100P prm i := by
        have := (R_100P prm i).sub_mem hs' ht'
        rwa [map_sub, sub_mul, ← add_sub_add_left_eq_sub (C s * g) (C t * g) f]
      have hg : g = C (s - t)⁻¹ * (C (s - t) * g) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hst), map_one, one_mul]
      rw [hg]
      exact (R_100P prm i).mul_mem_left _ hdiff
    have hfi : f ∈ R_100P prm i := by
      have := (R_100P prm i).sub_mem ht' ((R_100P prm i).mul_mem_left (C t) hgi)
      simpa using this
    exact Set.mem_biUnion (x := i) (by simpa [hmemF] using hfi) hgi
  obtain ⟨i, hiF, hi⟩ := (Ideal.subset_union_prime 0 0
    (fun i _ _ _ => R_100P_isPrime prm i)).mp hcov
  exact ⟨i, hi⟩

/-! ### Ideals of `R_100 prm` -/

theorem disjoint_S_P (i : ℕ) : Disjoint (S_100 prm : Set R_100Poly) (R_100P prm i) := by
  rw [coe_S_100, Set.disjoint_left]
  intro x hx hxi
  exact (Set.mem_iInter.mp hx i) hxi

/-- The prime `P_i R_100` of `R_100 prm`. -/
noncomputable def Q (i : ℕ) : Ideal (R_100 prm) := (R_100P prm i).map (algebraMap R_100Poly _)

instance Q_isPrime (i : ℕ) : (Q prm i).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint (S_100 prm) _ _ (R_100P_isPrime prm i)
    (disjoint_S_P prm i)

theorem comap_Q (i : ℕ) : (Q prm i).comap (algebraMap R_100Poly (R_100 prm)) = R_100P prm i :=
  IsLocalization.under_map_of_isPrime_disjoint (S_100 prm) _ (R_100P_isPrime prm i)
    (disjoint_S_P prm i)

/-- The contraction of a proper ideal of `R_100 prm` lies in some `P_i`. -/
theorem exists_comap_le_P (J : Ideal (R_100 prm)) (hJ : J ≠ ⊤) :
    ∃ i, J.comap (algebraMap R_100Poly (R_100 prm)) ≤ R_100P prm i := by
  refine exists_le_P prm _ fun x hx => ?_
  by_contra hne
  have hS : x ∈ S_100 prm := by
    rw [← SetLike.mem_coe, coe_S_100, ← Set.compl_iUnion]; exact hne
  exact hJ (J.eq_top_of_isUnit_mem hx (IsLocalization.map_units (R_100 prm) ⟨x, hS⟩))

/-- Every proper ideal of `R_100 prm` lies in some `P_i R_100`. -/
theorem exists_le_Q (J : Ideal (R_100 prm)) (hJ : J ≠ ⊤) : ∃ i, J ≤ Q prm i := by
  obtain ⟨i, hi⟩ := exists_comap_le_P prm J hJ
  refine ⟨i, ?_⟩
  rw [← IsLocalization.map_under (S_100 prm) (R_100 prm) J]
  exact Ideal.map_mono hi

theorem Q_ne_top (i : ℕ) : Q prm i ≠ ⊤ := (Q_isPrime prm i).ne_top

/-- The maximal ideals of `R_100 prm` are among the `P_i R_100`. -/
theorem exists_eq_Q_of_isMaximal (m : Ideal (R_100 prm)) [hm : m.IsMaximal] : ∃ i, m = Q prm i := by
  obtain ⟨i, hi⟩ := exists_le_Q prm m hm.ne_top
  exact ⟨i, hm.eq_of_le (Q_ne_top prm i) hi⟩

theorem P_le_of_Q_le {i j : ℕ} (h : Q prm i ≤ Q prm j) : R_100P prm i ≤ R_100P prm j := by
  rw [← comap_Q prm i, ← comap_Q prm j]; exact Ideal.comap_mono h

/-- `P_i R_100` is maximal whenever `I_i ≠ ∅`. -/
theorem Q_isMaximal {i : ℕ} (hne : (prm.I i).Nonempty) : (Q prm i).IsMaximal := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ (Q_ne_top prm i)
  obtain ⟨j, rfl⟩ := exists_eq_Q_of_isMaximal prm m
  obtain rfl := eq_of_P_le prm hne (P_le_of_Q_le prm hle)
  exact hm

/-- `I_i ≠ ∅` for `i ≥ 1`. -/
theorem nonempty_I {i : ℕ} (hi : 1 ≤ i) : (prm.I i).Nonempty := by
  rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff]
  intro h
  have := natCast_le_card prm i
  rw [h, ← Nat.cast_zero, Nat.cast_le] at this
  omega

theorem Q_injective_of_pos {i j : ℕ} (hi : 1 ≤ i) (h : Q prm i = Q prm j) : i = j :=
  eq_of_P_le prm (nonempty_I prm hi) (P_le_of_Q_le prm h.le)

/-- `R_100 prm` has infinitely many maximal ideals. -/
theorem infinite_maximal : {m : Ideal (R_100 prm) | m.IsMaximal}.Infinite := by
  have hinj : Set.InjOn (Q prm) {i | 1 ≤ i} := fun i hi j _ h => Q_injective_of_pos prm hi h
  refine Set.Infinite.mono ?_ ((Set.infinite_of_forall_exists_gt fun a => ⟨a + 1, by simp, by omega⟩).image hinj)
  rintro _ ⟨i, hi, rfl⟩
  exact Q_isMaximal prm (nonempty_I prm hi)

/-- **Finite character**: a nonzero element of `R_100 prm` lies in finitely many maximal ideals. -/
theorem finite_maximal_mem (a : R_100 prm) (ha : a ≠ 0) :
    {m : Ideal (R_100 prm) | m.IsMaximal ∧ a ∈ m}.Finite := by
  obtain ⟨⟨f, s⟩, hfs⟩ := IsLocalization.mk'_surjective (S_100 prm) a
  change IsLocalization.mk' (R_100 prm) f s = a at hfs
  have hf0 : f ≠ 0 := by
    rintro rfl; exact ha (by rw [← hfs, IsLocalization.mk'_zero])
  refine ((finite_setOf_mem_P prm hf0).image (Q prm)).subset ?_
  rintro m ⟨hm, ham⟩
  obtain ⟨i, rfl⟩ := exists_eq_Q_of_isMaximal prm m
  refine ⟨i, show f ∈ R_100P prm i from ?_, rfl⟩
  have : algebraMap R_100Poly (R_100 prm) f ∈ Q prm i := by
    have h := (Q prm i).mul_mem_right (algebraMap R_100Poly (R_100 prm) s) ham
    rwa [← hfs, IsLocalization.mk'_spec] at h
  rw [← comap_Q prm i]
  exact this

end R_100

end DartLean
