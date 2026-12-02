module

public import DartLean.Slop.PI.PIRowenCenter
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

@[expose] public section

namespace DartLean.PIDistribSI

/-! # Central cutoffs for PI chain domains

Formanek's central coordinates place a fixed central multiple of the domain
inside a module-finite subalgebra over its center.
-/

variable {D : Type*} [Ring D] [IsDomain D]

theorem exists_mul_isIntegral (hpi : P_51 D) :
    ∃ c : Subring.center D, c ≠ 0 ∧
      ∀ x : D, IsIntegral (Subring.center D) ((c : D) * x) := by
  classical
  have hsp : P_11 D := by
    intro x hx
    exact mul_self_eq_zero.mp (by simpa using hx 1)
  obtain ⟨n, c, v, f, hc, hcc, hf, heq⟩ := PIRowen.exists_central_coords hsp hpi
  let C := Subring.center D
  let S : Set D := insert 1 (Set.range fun i => c * v i)
  let L : Submodule C D := Submodule.span C S
  have hgen : ∀ i, c * v i ∈ L := fun i =>
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))
  have hone : (1 : D) ∈ L := Submodule.subset_span (Set.mem_insert _ _)
  have hc2 (x : D) : c * c * x ∈ L := by
    have H (i : Fin n) : f x i * (c * v i) ∈ L := L.smul_mem (⟨f x i, hf x i⟩ : C) (hgen i)
    convert L.sum_mem (fun i (_ : i ∈ Finset.univ) => H i) using 1
    rw [mul_assoc, heq x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← mul_assoc, ← mul_assoc, Subring.mem_center_iff.mp hcc]
  have hmul : ∀ {x y : D}, x ∈ L → y ∈ L → x * y ∈ L := by
    intro x y hx hy
    refine Submodule.span_induction (p := fun x _ => ∀ y ∈ L, x * y ∈ L) ?_ ?_ ?_ ?_ hx y hy
    · intro a ha b hb
      refine Submodule.span_induction (p := fun b _ => a * b ∈ L) ?_ ?_ ?_ ?_ hb
      · intro w hw
        rcases ha with rfl | ⟨i, rfl⟩
        · rw [one_mul]
          exact Submodule.subset_span hw
        rcases hw with rfl | ⟨j, rfl⟩
        · simpa only [mul_one] using hgen i
        · rw [show (c * v i) * (c * v j) = c * (v i * c) * v j by noncomm_ring,
            Subring.mem_center_iff.mp hcc, show c * (c * v i) * v j = c * c * (v i * v j) by noncomm_ring]
          exact hc2 (v i * v j)
      · simpa only [mul_zero] using L.zero_mem
      · intro z w _ _ hz hw
        rw [mul_add]
        exact L.add_mem hz hw
      · intro r z _ hz
        rw [Algebra.mul_smul_comm]
        exact L.smul_mem r hz
    · intro b hb
      simpa only [zero_mul] using L.zero_mem
    · intro a b _ _ ha hb z hz
      rw [add_mul]
      exact L.add_mem (ha z hz) (hb z hz)
    · intro r a _ ha z hz
      rw [Algebra.smul_mul_assoc]
      exact L.smul_mem r (ha z hz)
  let A : Subalgebra C D :=
    { carrier := L
      mul_mem' := hmul
      one_mem' := hone
      add_mem' := L.add_mem
      zero_mem' := L.zero_mem
      algebraMap_mem' := fun r => by
        change algebraMap C D r ∈ L
        simpa only [Algebra.smul_def, mul_one] using L.smul_mem r hone }
  have hfg : A.toSubmodule.FG := ⟨(Set.finite_range _).insert 1 |>.toFinset, by
    rw [Set.Finite.coe_toFinset]
    rfl⟩
  refine ⟨⟨c * c, (Subring.center D).mul_mem hcc hcc⟩, ?_, ?_⟩
  · exact fun hz => mul_ne_zero hc hc (congrArg Subtype.val hz)
  · intro x
    exact IsIntegral.of_mem_of_fg A hfg _ (hc2 x)

open Polynomial

private theorem isUnit_of_mul_eq_one_of_domain {a b : D} (h : a * b = 1) : IsUnit b := by
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have h' : b * a = 1 := mul_left_cancel₀ ha (by rw [← mul_assoc, h, one_mul, mul_one])
  exact ⟨⟨b, a, h', h⟩, rfl⟩

/-- An integral element can be moved to the right of any element in a right
chain domain. The reverse principal-ideal comparison supplies a relation
`t = x*t*q`. A monic polynomial for `x` then forces `q` to be invertible. -/
theorem exists_mul_eq_mul_of_isIntegral
    (hchain : ∀ a b : D, (∃ q, a = b * q) ∨ ∃ q, b = a * q)
    {x : D} (hx : IsIntegral (Subring.center D) x) (t : D) :
    ∃ r, x * t = t * r := by
  by_cases ht : t = 0
  · exact ⟨0, by simp [ht]⟩
  rcases hchain (x * t) t with H | ⟨q, hq⟩
  · exact H
  obtain ⟨p, hp, hp0⟩ := hx
  have hpow (i : ℕ) : x ^ i * t * q ^ i = t := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc x ^ (i + 1) * t * q ^ (i + 1) = x * (x ^ i * t * q ^ i) * q := by
            rw [pow_succ' x, pow_succ q]; noncomm_ring
        _ = t := by rw [ih, ← hq]
  have haux (i : ℕ) (hi : i ≤ p.natDegree) :
      ((p.coeff i : Subring.center D) : D) * x ^ i * t * q ^ p.natDegree =
        t * (((p.coeff i : Subring.center D) : D) * q ^ (p.natDegree - i)) := by
    have e : p.natDegree = i + (p.natDegree - i) := by omega
    conv_lhs => rw [e, pow_add]
    calc _ = (((p.coeff i : Subring.center D) : D) * (x ^ i * t * q ^ i)) *
          q ^ (p.natDegree - i) := by noncomm_ring
      _ = _ := by rw [hpow, ← Subring.mem_center_iff.mp (p.coeff i).property t, mul_assoc]
  have heval : ∑ i ∈ Finset.range (p.natDegree + 1),
      ((p.coeff i : Subring.center D) : D) * x ^ i = 0 := by
    rw [eval₂_eq_sum_range] at hp0
    exact hp0
  have hs : ∑ i ∈ Finset.range (p.natDegree + 1),
      ((p.coeff i : Subring.center D) : D) * q ^ (p.natDegree - i) = 0 := by
    apply mul_left_cancel₀ ht
    calc t * (∑ i ∈ Finset.range (p.natDegree + 1),
          ((p.coeff i : Subring.center D) : D) * q ^ (p.natDegree - i))
        = (∑ i ∈ Finset.range (p.natDegree + 1),
          ((p.coeff i : Subring.center D) : D) * x ^ i) * t * q ^ p.natDegree := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i hi => (haux i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).symm
      _ = t * 0 := by rw [heval, zero_mul, zero_mul, mul_zero]
  let s := ∑ i ∈ Finset.range p.natDegree,
      ((p.coeff i : Subring.center D) : D) * q ^ (p.natDegree - i - 1)
  have hsq : s * q + 1 = 0 := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, hp.coeff_natDegree, OneMemClass.coe_one,
      mul_one] at hs
    rw [Finset.sum_mul]
    convert hs using 2
    exact Finset.sum_congr rfl fun i hi => by
      rw [mul_assoc, ← pow_succ]
      congr 2
      have := Finset.mem_range.mp hi
      omega
  have hqUnit : IsUnit q := isUnit_of_mul_eq_one_of_domain (a := -s) (by
    rw [neg_mul, neg_eq_iff_add_eq_zero]
    simpa only [add_comm] using hsq)
  obtain ⟨u, rfl⟩ := hqUnit
  refine ⟨↑u⁻¹, ?_⟩
  calc x * t = (x * t * ↑u) * ↑u⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = t * ↑u⁻¹ := by rw [← hq]

/-- A nonzero integral element has a nonzero central multiple in its principal
right ideal. Remove factors of `X` from an integral relation until the constant
coefficient is nonzero. -/
theorem exists_central_mul_of_isIntegral {x : D} (hx : x ≠ 0)
    (hi : IsIntegral (Subring.center D) x) :
    ∃ c : Subring.center D, c ≠ 0 ∧ ∃ y : D, (c : D) = x * y := by
  obtain ⟨p, hp, hp0⟩ := hi
  change aeval x p = 0 at hp0
  have H (n : ℕ) : ∀ q : (Subring.center D)[X], q.natDegree = n → q ≠ 0 → aeval x q = 0 →
      ∃ c : Subring.center D, c ≠ 0 ∧ ∃ y : D, (c : D) = x * y := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro q hq hq0 hqx
      have he := congrArg (aeval x) (q.X_mul_divX_add)
      simp only [map_add, map_mul, aeval_X, aeval_C, hqx] at he
      by_cases h : q.coeff 0 = 0
      · have hδ : q.divX ≠ 0 := by
          intro H
          exact hq0 (by simpa [H, h] using q.X_mul_divX_add.symm)
        have hlt : q.divX.natDegree < n := by
          have hpos : q.natDegree ≠ 0 := by
            intro hz
            exact hq0 (by rw [eq_C_of_natDegree_eq_zero hz, h, C_0])
          rw [← hq, natDegree_divX_eq_natDegree_tsub_one]
          omega
        apply ih _ hlt _ rfl hδ
        rw [h, map_zero, add_zero] at he
        exact (mul_eq_zero.mp he).resolve_left hx
      · refine ⟨-q.coeff 0, neg_ne_zero.mpr h, aeval x q.divX, ?_⟩
        simp only [Subring.coe_neg]
        exact (eq_neg_of_add_eq_zero_left he).symm
  exact H _ p rfl hp.ne_zero hp0

/-- In a PI domain every nonzero principal right ideal contains a
nonzero central element. -/
theorem exists_central_multiple (hpi : P_51 D) {x : D} (hx : x ≠ 0) :
    ∃ c : Subring.center D, c ≠ 0 ∧ ∃ y : D, (c : D) = x * y := by
  obtain ⟨b, hb, hi⟩ := exists_mul_isIntegral hpi
  have hb' : (b : D) ≠ 0 := fun h => hb (Subtype.ext h)
  obtain ⟨c, hc, y, hy⟩ := exists_central_mul_of_isIntegral (mul_ne_zero hb' hx) (hi x)
  exact ⟨c, hc, b * y, by rw [hy, ← Subring.mem_center_iff.mp b.property x, mul_assoc]⟩

/-- Uniform central conjugation cutoff in a PI right chain domain. -/
theorem exists_central_cutoff
    (hchain : ∀ a b : D, (∃ q, a = b * q) ∨ ∃ q, b = a * q)
    (hpi : P_51 D) {d j : D} (hd : d ≠ 0) (hj : j ≠ 0) (hjJ : j ∈ Ring.jacobson D) :
    ∃ h : Subring.center D, h ≠ 0 ∧
      ∀ e t : D, ∃ k ∈ Ring.jacobson D, (h : D) * e * t = t * d * k := by
  obtain ⟨b, hb, hi⟩ := exists_mul_isIntegral hpi
  obtain ⟨c, hc, u, hu⟩ := exists_central_multiple hpi hd
  obtain ⟨a, ha, v, hv⟩ := exists_central_multiple hpi hj
  have haJ : (a : D) ∈ Ring.jacobson D := by
    rw [hv]
    exact (Ring.jacobson D).mul_mem_right _ hjJ
  refine ⟨c * a * b, mul_ne_zero (mul_ne_zero hc ha) hb, fun e t => ?_⟩
  obtain ⟨z, hz⟩ := exists_mul_eq_mul_of_isIntegral hchain (hi e) t
  refine ⟨(a : D) * (u * z), (Ring.jacobson D).mul_mem_right _ haJ, ?_⟩
  simp only [Subring.coe_mul]
  calc (c : D) * a * b * e * t = (c : D) * a * ((b : D) * e * t) := by noncomm_ring
    _ = (c : D) * a * (t * z) := by rw [hz]
    _ = t * c * a * z := by
      calc (c : D) * a * (t * z) = (c : D) * ((a : D) * t) * z := by noncomm_ring
        _ = (c : D) * (t * (a : D)) * z := by rw [← Subring.mem_center_iff.mp a.property t]
        _ = ((c : D) * t) * a * z := by noncomm_ring
        _ = _ := by rw [← Subring.mem_center_iff.mp c.property t]
    _ = t * d * ((a : D) * (u * z)) := by
      rw [hu]
      calc _ = t * d * ((u * a) * z) := by noncomm_ring
        _ = _ := by simp only [Subring.mem_center_iff.mp a.property u, mul_assoc]

end DartLean.PIDistribSI
