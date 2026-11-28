module

public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.RingTheorems.T_195
public import DartLean.Slop.RingTheorems.T_147
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.DFinsupp

@[expose] public section

namespace DartLean

/-! # Armendariz Goldie rings are NI

Geometric polynomial truncations turn a failed essential annihilator intersection into an
infinite independent family. The intersections give semicommutativity modulo the left singular
ideal. The annihilator chain condition makes that ideal nil, so the NI property lifts.

Related radical comparisons are in Kwak–Lee–Özcan (2016), Corollary 1.4,
and Jin–Kim–Lee (2017), Proposition 2.4. The former uses the Wedderburn radical and the latter
assumes the upper nilradical quotient is a domain. The proof here uses finite uniform dimension
directly.
-/

namespace ArmendarizGoldie

open Polynomial Finset

variable {R : Type*} [Ring R]

private theorem geometric_truncation (a r c : R) (hac : a * c = 0) (n : ℕ) :
    C a * (∑ i ∈ range n, (C r * X : R[X]) ^ i) * ((1 - C r * X) * C c)
      = -C (a * r ^ n * c) * X ^ n := by
  have hpow : C a * (C r * X : R[X]) ^ n * C c = C (a * r ^ n * c) * X ^ n := by
    rw [(commute_X (C r)).symm.mul_pow, ← mul_assoc, ← map_pow, ← map_mul, mul_assoc,
      (commute_X_pow (C c) n).eq, ← mul_assoc, ← map_mul]
  calc
    _ = C a * (1 - (C r * X : R[X]) ^ n) * C c := by
      simp only [mul_assoc]
      rw [← geom_sum_mul_neg (C r * X : R[X]) n, mul_assoc]
    _ = _ := by rw [mul_sub, sub_mul, mul_one, ← map_mul, hac, map_zero, zero_sub, hpow, neg_mul]

private theorem coeff_zero_geometric (r : R) (n : ℕ) :
    (∑ i ∈ range (n + 1), (C r * X : R[X]) ^ i).coeff 0 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, coeff_add, ih, pow_succ, ← mul_assoc, coeff_mul_X_zero, add_zero]

private theorem last_mul_eq_zero (hA : P_155 R) (r c : R) (j : ℕ → R)
    (hj : ∀ i, j i * c = 0) (n : ℕ)
    (hsum : ∑ i ∈ range (n + 1), j i * r ^ (i + 1) * c = 0) :
    j n * (r * c) = 0 := by
  let B : R[X] := (1 - C r * X) * C c
  have hpoly (m : ℕ) : ∃ V : R[X],
      (V * B = -C (∑ i ∈ range m, j i * r ^ (i + 1) * c) * X ^ m) ∧
        (∀ k, m = k + 1 → V.coeff 0 = j k) := by
    induction m with
    | zero => exact ⟨0, by simp, fun k hk => by omega⟩
    | succ m ih =>
      obtain ⟨W, hW, _⟩ := ih
      refine ⟨W * X + C (j m) * ∑ i ∈ range (m + 1), (C r * X : R[X]) ^ i, ?_, ?_⟩
      · have hXB := (commute_X B).eq
        rw [add_mul, mul_assoc W, hXB, ← mul_assoc W, hW, mul_assoc, ← pow_succ,
          geometric_truncation _ _ _ (hj m), sum_range_succ, map_add, neg_add, add_mul]
      · intro k hk
        have : k = m := by omega
        subst k
        rw [coeff_add, mul_coeff_zero, coeff_X_zero, mul_zero, zero_add, mul_coeff_zero,
          coeff_C_zero, coeff_zero_geometric, mul_one]
  obtain ⟨V, hV, hV₀⟩ := hpoly (n + 1)
  have hz : V * B = 0 := by simp [hV, hsum]
  have hB₁ : B.coeff 1 = -(r * c) := by
    have heq : (C r * X : R[X]) * C c = C (r * c) * X := by
      rw [mul_assoc, (commute_X (C c)).eq, ← mul_assoc, ← map_mul]
    simp [B, sub_mul, heq, coeff_mul_X]
  have h := hA V B hz 0 1
  rw [hV₀ n rfl, hB₁, mul_neg, neg_eq_zero] at h
  exact h

/-- The left annihilator of `c` meets that of `r * c` essentially when the ring is Armendariz
and has finite left uniform dimension. -/
theorem annihilator_inf_essential (hA : P_155 R) (hD : P_85.left R) (r c : R) :
    IsEssentialIn (leftAnnihilator ({c} : Set R) ⊓ leftAnnihilator ({r * c} : Set R))
      (leftAnnihilator ({c} : Set R)) := by
  classical
  refine ⟨inf_le_left, fun J hJ hJ₀ hdis => ?_⟩
  have hcancel (x : R) (hx : x ∈ J) (h : x * (r * c) = 0) : x = 0 := by
    have hx' : x ∈ (leftAnnihilator ({c} : Set R) ⊓ leftAnnihilator ({r * c} : Set R)) ⊓ J :=
      ⟨⟨hJ hx, mem_leftAnnihilator_singleton.mpr h⟩, hx⟩
    rwa [hdis, Submodule.mem_bot] at hx'
  let f : ℕ → Submodule R R := fun n => J.map (LinearMap.mulRight R (r ^ (n + 1) * c))
  have hmem (n : ℕ) (x : R) : x ∈ f n ↔ ∃ a ∈ J, a * (r ^ (n + 1) * c) = x := Iff.rfl
  refine hD ⟨f, ?_, iSupIndep_nat_of_disjoint_sup_range f ?_⟩
  · intro n hn
    obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ₀
    have hxn : x * (r ^ (n + 1) * c) = 0 := by
      have hx' : x * (r ^ (n + 1) * c) ∈ f n := (hmem n _).mpr ⟨x, hx, rfl⟩
      rwa [hn, Submodule.mem_bot] at hx'
    let j : ℕ → R := fun i => if i = n then x else 0
    have hj (i : ℕ) : j i * c = 0 := by
      by_cases hi : i = n
      · simpa [j, hi] using mem_leftAnnihilator_singleton.mp (hJ hx)
      · simp [j, hi]
    have hsum : ∑ i ∈ range (n + 1), j i * r ^ (i + 1) * c = 0 := by
      rw [sum_range_succ]
      simp [j, mul_assoc, hxn]
    exact hx₀ (hcancel x hx (by simpa [j] using last_mul_eq_zero hA r c j hj n hsum))
  · intro n
    rw [disjoint_iff_inf_le]
    intro x hx
    obtain ⟨a, ha, hax⟩ := (hmem n x).mp hx.1
    have hx' := hx.2
    rw [Finset.sup_eq_iSup] at hx'
    obtain ⟨w, hw⟩ := (Submodule.mem_iSup_finset_iff_exists_sum f x).mp hx'
    choose v hv hvw using fun i : ↑(range n) => (hmem i.val (w i)).mp (w i).property
    let j : ℕ → R := fun i => if hi : i < n then v ⟨i, mem_range.mpr hi⟩
      else if i = n then -a else 0
    have hj (i : ℕ) : j i * c = 0 := by
      by_cases hi : i < n
      · simpa [j, hi] using mem_leftAnnihilator_singleton.mp (hJ (hv ⟨i, mem_range.mpr hi⟩))
      · by_cases hie : i = n
        · simp [j, hie, mem_leftAnnihilator_singleton.mp (hJ ha)]
        · simp [j, hi, hie]
    have hs : ∑ i ∈ range n, j i * r ^ (i + 1) * c = x := by
      rw [← hw]
      apply sum_congr rfl
      intro i hi
      simpa [j, mem_range.mp hi, mul_assoc] using hvw ⟨i, hi⟩
    have hs' : ∑ i ∈ range (n + 1), j i * r ^ (i + 1) * c = 0 := by
      rw [sum_range_succ, hs]
      simp [j, mul_assoc, hax]
    have ha' : a = 0 := hcancel a ha (by simpa [j] using last_mul_eq_zero hA r c j hj n hs')
    simpa [ha'] using hax.symm

private theorem mul_mid_mem_singularIdeal (hA : P_155 R) (hD : P_85.left R)
    {x c : R} (hxc : x * c ∈ singularIdeal R) (r : R) : x * r * c ∈ singularIdeal R := by
  rw [mem_singularIdeal] at hxc ⊢
  intro I hI
  obtain ⟨t, ht, ht₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hxc I hI)
  have htI : t ∈ I := ht.2
  have htxc : (t * x) * c = 0 := by
    rw [mul_assoc]
    exact mem_leftAnnihilator_singleton.mp ht.1
  by_cases htx : t * x = 0
  · refine fun hbot => ht₀ ((Submodule.mem_bot (R := R)).mp ?_)
    rw [← hbot]
    exact ⟨mem_leftAnnihilator_singleton.mpr (by simp [← mul_assoc, htx]), htI⟩
  · let J : Ideal R := Ideal.span {t * x}
    have hJ : J ≤ leftAnnihilator ({c} : Set R) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (mem_leftAnnihilator_singleton.mpr htxc))
    have hJ₀ : J ≠ ⊥ := by
      intro h
      exact htx ((Submodule.mem_bot (R := R)).mp (h ▸ Ideal.mem_span_singleton_self (t * x)))
    have hnonzero := (annihilator_inf_essential hA hD r c).2 J hJ hJ₀
    obtain ⟨y, hy, hy₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnonzero
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hy.2
    have huy : u * t ≠ 0 := by
      intro hut
      apply hy₀
      rw [← hu, ← mul_assoc, hut, zero_mul]
    refine fun hbot => huy ((Submodule.mem_bot (R := R)).mp ?_)
    rw [← hbot]
    refine ⟨mem_leftAnnihilator_singleton.mpr ?_, I.smul_mem u htI⟩
    calc
      u * t * (x * r * c) = (u * (t * x)) * (r * c) := by simp only [mul_assoc]
      _ = 0 := by rw [hu]; exact mem_leftAnnihilator_singleton.mp hy.1.2

/-- For an Armendariz ring of finite left uniform dimension, the quotient by the left singular
ideal is semicommutative. -/
theorem semicommutative_singular_quotient (hA : P_155 R) (hD : P_85.left R) :
    P_32 (R ⧸ (singularIdeal R).asIdeal) := by
  let π : R →+* R ⧸ (singularIdeal R).asIdeal := Ideal.Quotient.mk _
  have hπs : Function.Surjective π := Ideal.Quotient.mk_surjective
  intro a b hab t
  obtain ⟨x, rfl⟩ := hπs a
  obtain ⟨c, rfl⟩ := hπs b
  obtain ⟨r, rfl⟩ := hπs t
  rw [← map_mul] at hab
  rw [← map_mul, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mul_mid_mem_singularIdeal hA hD
    (Ideal.Quotient.eq_zero_iff_mem.mp hab) r)

/-- The ACC on annihilators is only used to make the left singular ideal nil. -/
theorem ni_of_nil_singularIdeal (hA : P_155 R) (hD : P_85.left R)
    (hnil : ∀ z ∈ singularIdeal R, IsNilpotent z) : P_33 R := by
  let π : R →+* R ⧸ (singularIdeal R).asIdeal := Ideal.Quotient.mk _
  have hq := T_147 (T_195 (semicommutative_singular_quotient hA hD))
  have hlift (z : R) (hz : IsNilpotent (π z)) : IsNilpotent z := by
    obtain ⟨n, hn⟩ := hz
    have hπz : π (z ^ n) = 0 := by rw [map_pow, hn]
    have hzn : z ^ n ∈ singularIdeal R := Ideal.Quotient.eq_zero_iff_mem.mp hπz
    obtain ⟨m, hm⟩ := hnil _ hzn
    exact ⟨n * m, by rw [pow_mul, hm]⟩
  obtain ⟨hadd, hleft, hright⟩ := hq
  exact ⟨fun a b ha hb => hlift _ (by simpa only [map_add] using hadd _ _ (ha.map π) (hb.map π)),
    fun a r ha => hlift _ (by simpa only [map_mul] using hleft _ (π r) (ha.map π)),
    fun a r ha => hlift _ (by simpa only [map_mul] using hright _ (π r) (ha.map π))⟩

end ArmendarizGoldie

/-- An Armendariz left Goldie ring is NI. -/
@[dart_ring_theorem]
theorem T_101463 {R : Type*} [Ring R] : P_155 R ∧ P_86.left R → P_33 R := by
  rintro ⟨hA, hG⟩
  let Z := (singularIdeal R).asIdeal
  obtain ⟨n, hn⟩ := isNilpotent_of_wellFoundedGT_leftAnnihilator hG.2 (I := Z)
    (fun _ hz r => Z.mul_mem_right r hz) (fun _ hz => mem_singularIdeal.mp hz)
  refine ArmendarizGoldie.ni_of_nil_singularIdeal hA hG.1 fun z hz => ⟨n, ?_⟩
  have hp := Ideal.pow_mem_pow (I := Z) hz n
  rwa [hn, Ideal.zero_eq_bot, Submodule.mem_bot] at hp

/-- An Armendariz right Goldie ring is NI. -/
theorem T_101463_right {R : Type*} [Ring R] : P_155 R ∧ P_86.right R → P_33 R := by
  rintro ⟨hA, hG⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_33).mpr
    (T_101463 (R := Rᵐᵒᵖ) ⟨P_155.symmetric hA, hG⟩)

end DartLean
