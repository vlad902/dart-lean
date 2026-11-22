module

public import DartLean.Slop.CommutativeAlgebra.GoldmanNotDimTwo
public import DartLean.Slop.RingTheorems.T_100186
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Combinatorics.Matroid.Init

@[expose] public section

universe u

namespace DartLean

/-! # Goldman domains, semilocality and dimension one

Kaplansky (*Commutative Rings*, Theorems 146–147) and Cahen–Chabert (*Integer-Valued
Polynomials*, §VII.4): a Noetherian domain is a Goldman domain (G-domain, `PROP_000145`) iff it
is semilocal of Krull dimension `≤ 1`; and (Block, Adv. Math. 39 (1981), Remark 4.5) a Krull
G-domain is a semilocal PID.

* `GoldmanSemilocal.isMaximal_of_P_145` / `krullDimLE_one_of_P_145`: in a Noetherian Goldman
  domain every nonzero prime is maximal (from `not_P_145_of_lt_of_lt`).
* `GoldmanSemilocal.finite_maximal_of_P_145`: a Noetherian Goldman domain has finitely many
  maximal ideals — each nonzero maximal ideal is minimal over `(u)`, `u` the Goldman witness.
* `GoldmanSemilocal.P_145_of_finite_maximal`: conversely, *any* domain of dimension `≤ 1` with
  finitely many maximal ideals is Goldman (no Noetherian hypothesis; fields included).
* `GoldmanSemilocal.isDedekindDomain_and_finite_maximal_of_krull`: a Krull Goldman domain is a
  Dedekind domain with finitely many maximal ideals (hence a PID).
-/

namespace GoldmanSemilocal

variable {R : Type u} [CommRing R] [IsDomain R]

/-- **In a Noetherian Goldman domain every nonzero prime is maximal.** -/
theorem isMaximal_of_P_145 [IsNoetherianRing R] (h : P_145 R) {p : Ideal R} (hp : p.IsPrime)
    (hp0 : p ≠ ⊥) : p.IsMaximal := by
  obtain ⟨m, hm, hpm⟩ := p.exists_le_maximal hp.ne_top
  rcases eq_or_lt_of_le hpm with rfl | hlt
  · exact hm
  · have := hm.isPrime
    exact absurd h (not_P_145_of_lt_of_lt (p := p) (q := m) hp0 hlt)

/-- **A Noetherian Goldman domain has Krull dimension `≤ 1`.** -/
theorem krullDimLE_one_of_P_145 [IsNoetherianRing R] (h : P_145 R) : Ring.KrullDimLE 1 R :=
  Ring.krullDimLE_one_iff_of_noZeroDivisors.mpr fun _ hp0 hp => isMaximal_of_P_145 h hp hp0

/-- **A Noetherian Goldman domain has finitely many maximal ideals**: every nonzero maximal ideal
contains the Goldman witness `u` and is minimal over `(u)`. -/
theorem finite_maximal_of_P_145 [IsNoetherianRing R] (h : P_145 R) :
    {I : Ideal R | I.IsMaximal}.Finite := by
  obtain ⟨u, hu, hdvd⟩ := exists_forall_dvd_pow_of_P_145 h
  refine ((Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {u})).union
    (Set.finite_singleton ⊥)).subset ?_
  intro m (hm : m.IsMaximal)
  by_cases hm0 : m = ⊥
  · exact Or.inr hm0
  left
  have hum : u ∈ m := mem_of_isPrime_of_ne_bot_of_forall_dvd_pow hdvd hm.isPrime hm0
  refine ⟨⟨hm.isPrime, (Ideal.span_singleton_le_iff_mem m).mpr hum⟩, fun q ⟨hq, huq⟩ hqm => ?_⟩
  have hq0 : q ≠ ⊥ := fun h0 => hu (by
    have := (Ideal.span_singleton_le_iff_mem q).mp huq
    rwa [h0, Ideal.mem_bot] at this)
  exact ((isMaximal_of_P_145 h hq hq0).eq_of_le hm.ne_top hqm).ge

/-- **A domain of Krull dimension `≤ 1` with finitely many maximal ideals is a Goldman domain**
(Kaplansky, *Commutative Rings*, Thm 146).  If `R` is a field take `u = 1`; otherwise every
maximal ideal `m` is nonzero, so pick `0 ≠ x_m ∈ m`; the product of the `x_m` is a nonzero
element of the Jacobson radical (`P_145_of_dimensionLEOne_of_mem_jacobson`). -/
theorem P_145_of_finite_maximal [Ring.DimensionLEOne R]
    (hfin : {I : Ideal R | I.IsMaximal}.Finite) : P_145 R := by
  classical
  by_cases hf : IsField R
  · refine P_145_of_forall_dvd_pow 1 one_ne_zero fun b hb => ?_
    obtain ⟨c, hc⟩ := hf.mul_inv_cancel hb
    exact ⟨0, c, by rw [pow_zero, hc]⟩
  have hne : ∀ m : Ideal R, m.IsMaximal → ∃ x ∈ m, x ≠ 0 := fun m hm =>
    Submodule.exists_mem_ne_zero_of_ne_bot fun h0 =>
      hf (Ring.isField_iff_maximal_bot.mpr (h0 ▸ hm))
  let x : Ideal R → R := fun m => if hm : m.IsMaximal then (hne m hm).choose else 1
  have hx : ∀ m : Ideal R, m.IsMaximal → x m ∈ m ∧ x m ≠ 0 := fun m hm => by
    simp only [x, hm, ↓reduceDIte]
    exact (hne m hm).choose_spec
  let u : R := ∏ m ∈ hfin.toFinset, x m
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm =>
    (hx m (hfin.mem_toFinset.mp hm)).2
  refine P_145_of_dimensionLEOne_of_mem_jacobson u hu ?_
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro m (hm : Ideal.IsMaximal m)
  exact (hm.isPrime.prod_mem_iff).mpr ⟨m, hfin.mem_toFinset.mpr hm, (hx m hm).1⟩

/-- **A Krull Goldman domain is a Dedekind domain with finitely many maximal ideals**
(Block 1981, Remark 4.5).  Let `u` be the Goldman witness: every nonzero prime contains `u`, so
the height-one primes are among the finitely many height-one primes containing `u`.  A nonzero
maximal ideal `m` of height `≠ 1` would avoid all of them and `⊥` (prime avoidance), giving a
nonzero nonunit `t ∈ m` in no height-one prime — impossible in a Krull domain.  So nonzero
maximal ideals have height one, the Krull dimension is `≤ 1`, and `R` is Dedekind (`T_100186`). -/
theorem isDedekindDomain_and_finite_maximal_of_krull (hK : IsKrullDomainPred R) (h : P_145 R) :
    IsDedekindDomain R ∧ {I : Ideal R | I.IsMaximal}.Finite := by
  classical
  obtain ⟨u, hu, hdvd⟩ := exists_forall_dvd_pow_of_P_145 h
  set H : Set (Ideal R) := {P : Ideal R | P.IsPrime ∧ P.height = 1 ∧ u ∈ P} with hH
  have hHfin : H.Finite := hK.2.2 u hu
  have key : ∀ m : Ideal R, m.IsMaximal → m ≠ ⊥ → m.height = 1 := by
    intro m hm hm0
    by_contra hne
    let s : Finset (Ideal R) := insert ⊥ hHfin.toFinset
    have hprime : ∀ i ∈ s, i.IsPrime := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Ideal.isPrime_bot
      · exact (hHfin.mem_toFinset.mp hi).1
    have hnotsub : ¬ ((m : Set R) ⊆ ⋃ i ∈ (↑s : Set (Ideal R)), (i : Set R)) := by
      rw [Ideal.subset_union_prime (f := fun i : Ideal R => i) (⊥ : Ideal R) ⊥
        (fun i hi _ _ => hprime i hi)]
      rintro ⟨P, hPs, hmP⟩
      rcases Finset.mem_insert.mp hPs with rfl | hP
      · exact hm0 (le_bot_iff.mp hmP)
      · have hP' := hHfin.mem_toFinset.mp hP
        exact hne ((hm.eq_of_le hP'.1.ne_top hmP) ▸ hP'.2.1)
    obtain ⟨t, htm, htn⟩ := Set.not_subset.mp hnotsub
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact htn (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        (Submodule.zero_mem _))
    have htu : ¬ IsUnit t := fun ht => hm.ne_top (Ideal.eq_top_of_isUnit_mem _ htm ht)
    obtain ⟨Q, hQ, hQh, htQ⟩ := KrullLoc.exists_height_one_mem hK ht0 htu
    have huQ : u ∈ Q :=
      mem_of_isPrime_of_ne_bot_of_forall_dvd_pow hdvd hQ (Ideal.ne_bot_of_height_eq_one hQh)
    exact htn (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
      (hHfin.mem_toFinset.mpr ⟨hQ, hQh, huQ⟩))) htQ)
  have hdim : Ring.KrullDimLE 1 R := by
    refine Ring.krullDimLE_one_iff_of_noZeroDivisors.mpr fun p hp0 hp => ?_
    obtain ⟨m, hm, hpm⟩ := p.exists_le_maximal hp.ne_top
    have hm0 : m ≠ ⊥ := fun h0 => hp0 (le_bot_iff.mp (h0 ▸ hpm))
    rcases eq_or_lt_of_le hpm with rfl | hlt
    · exact hm
    · exfalso
      have := hm.isPrime
      have h1 : (1 : ℕ∞) ≤ p.height := by
        rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
        exact hp0
      have h2 : p.height + 1 ≤ m.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      rw [key m hm hm0] at h2
      have : (2 : ℕ∞) ≤ 1 :=
        calc (2 : ℕ∞) = 1 + 1 := by norm_num
          _ ≤ p.height + 1 := by gcongr
          _ ≤ 1 := h2
      exact absurd this (by decide)
  refine ⟨isDedekindDomain_of_isKrullDomainPred R hK ?_, ?_⟩
  · exact_mod_cast Ring.krullDimLE_iff.mp hdim
  · refine (hHfin.union (Set.finite_singleton ⊥)).subset ?_
    intro m (hm : m.IsMaximal)
    by_cases hm0 : m = ⊥
    · exact Or.inr hm0
    exact Or.inl ⟨hm.isPrime, key m hm hm0,
      mem_of_isPrime_of_ne_bot_of_forall_dvd_pow hdvd hm.isPrime hm0⟩

end GoldmanSemilocal

end DartLean
