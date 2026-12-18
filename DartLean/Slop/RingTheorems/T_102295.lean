module

public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public section

/-! # Left principal injectivity and right quasi-duo imply left McCoy

Choose a nonzero left scalar multiple of the first polynomial with minimum support.
Principal injectivity makes every coefficient a right multiple of a chosen nonzero
coefficient. The resulting factorization has a coefficient equal to one in the
normalized factor, so reduction modulo any maximal right ideal containing the
current scalar's right annihilator puts all coefficients of the second polynomial
in that ideal. Principal injectivity then lets us clear one coefficient at a time
by further left multiplication while keeping the scalar nonzero.

The annihilator obtained is a left multiple of one coefficient of the original
first polynomial. No published source for the implication is known; the proof is this project's
own. The principal-injectivity criterion
used here is the opposite-ring form of Nicholson–Yousif, *Principally injective
rings*, Lemma 1.1.
-/

namespace DartLean

open Polynomial MulOpposite

variable {R : Type*} [Ring R]

private theorem exists_minSupport_leftScalar {f : R[X]} (hf : f ≠ 0) :
    ∃ a : R, C a * f ≠ 0 ∧
      ∀ b : R, C b * f ≠ 0 → (C a * f).support.card ≤ (C b * f).support.card := by
  let admits (n : ℕ) := ∃ a : R, C a * f ≠ 0 ∧ (C a * f).support.card = n
  have hex : ∃ n, admits n := ⟨f.support.card, 1, by simpa, by simp⟩
  classical
  obtain ⟨a, ha, heq⟩ := Nat.find_spec hex
  refine ⟨a, ha, fun b hb => ?_⟩
  rw [heq]
  exact Nat.find_min' hex ⟨b, hb, rfl⟩

private theorem factor_of_minSupport
    (hinj : P_95.left R) {f : R[X]} {a : R} {i : ℕ}
    (hi : (C a * f).coeff i ≠ 0)
    (hmin : ∀ b : R, C b * f ≠ 0 → (C a * f).support.card ≤ (C b * f).support.card) :
    ∃ p : R[X], p.coeff i = 1 ∧ C ((C a * f).coeff i) * p = C a * f := by
  classical
  let F := C a * f
  have kill {j : ℕ} (hj : F.coeff j ≠ 0) {b : R} (hb : b * F.coeff j = 0) :
      C b * F = 0 := by
    by_contra hn
    have hsub : (C b * F).support ⊂ F.support := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro k hk
        rw [mem_support_iff, coeff_C_mul] at hk
        exact mem_support_iff.mpr (fun h => hk (by rw [h, mul_zero]))
      · intro he
        have hj' : j ∈ (C b * F).support := he ▸ mem_support_iff.mpr hj
        exact (mem_support_iff.mp hj') (by rwa [coeff_C_mul])
    have hprod : C b * F = C (b * a) * f := by simp [F, mul_assoc]
    exact (not_lt_of_ge (hmin (b * a) (hprod ▸ hn)))
      (hprod ▸ Finset.card_lt_card hsub)
  have hdiv (j : ℕ) : ∃ s : R, F.coeff j = F.coeff i * s := by
    apply (P_95_iff R).mp hinj
    intro b hb
    simpa only [coeff_C_mul, coeff_zero] using congrArg (fun q : R[X] => q.coeff j)
      (kill hi hb)
  choose s hs using hdiv
  let t (j : ℕ) := if j = i then 1 else s j
  have ht (j : ℕ) : F.coeff j = F.coeff i * t j := by
    by_cases h : j = i
    · simp [t, h]
    · simpa [t, h] using hs j
  let p := ∑ j ∈ F.support, monomial j (t j)
  have hp (j : ℕ) : p.coeff j = if j ∈ F.support then t j else 0 := by
    simp only [p, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
  have hiF : i ∈ F.support := mem_support_iff.mpr hi
  refine ⟨p, by simp [hp, hiF, t], ?_⟩
  ext j
  rw [coeff_C_mul, hp]
  by_cases hj : j ∈ F.support
  · rw [ite_eq_left hj, ← ht]
  · rw [ite_eq_right hj, mul_zero]
    exact (not_ne_iff.mp (mem_support_iff.not.mp hj)).symm

private theorem exists_leftScalar_kill_coeff
    (hinj : P_95.left R) (hqd : P_96.right R) {p g : R[X]} {i : ℕ}
    (hp : p.coeff i = 1) {w : R} (hw : w ≠ 0) (hprod : C w * (p * g) = 0)
    (j : ℕ) : ∃ y : R, y * w ≠ 0 ∧ (y * w) * g.coeff j = 0 := by
  classical
  let A : Ideal Rᵐᵒᵖ := LinearMap.ker (LinearMap.mulRight Rᵐᵒᵖ (op w))
  have hA (r : R) : op r ∈ A ↔ w * r = 0 := by
    change op (w * r) = 0 ↔ _
    exact op_eq_zero_iff _
  have hAproper : A ≠ ⊤ := by
    intro he
    have hone : op (1 : R) ∈ A := he ▸ Submodule.mem_top
    exact hw (by simpa using (hA 1).mp hone)
  obtain ⟨K, hK, hAK⟩ := Ideal.exists_le_maximal A hAproper
  let : K.IsMaximal := hK
  let : K.IsTwoSided := ⟨fun r hx => hqd K hK _ hx r⟩
  let : DivisionRing (Rᵐᵒᵖ ⧸ K) := Ideal.Quotient.divisionRing K
  let π := (Ideal.Quotient.mk K).op.comp (RingEquiv.opOp R).toRingHom
  have hπ (r : R) : π r = 0 ↔ op r ∈ K := by
    change op (Ideal.Quotient.mk K (op r)) = 0 ↔ _
    rw [op_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hmap : (p * g).map π = 0 := by
    ext k
    rw [coeff_map, coeff_zero, hπ]
    exact hAK ((hA _).mpr (by
      simpa only [coeff_C_mul, coeff_zero] using congrArg (fun q : R[X] => q.coeff k) hprod))
  have hpmap : p.map π ≠ 0 := by
    intro h
    have hc := congrArg (fun q : Polynomial ((Rᵐᵒᵖ ⧸ K)ᵐᵒᵖ) => q.coeff i) h
    simp [hp] at hc
  rw [Polynomial.map_mul] at hmap
  have hgmap := (mul_eq_zero.mp hmap).resolve_left hpmap
  have hgK : op (g.coeff j) ∈ K := by
    rw [← hπ, ← coeff_map, hgmap, coeff_zero]
  have hsep : ¬ ∀ y : R, y * (w * g.coeff j) = 0 → y * w = 0 := by
    intro hy
    obtain ⟨b, hb⟩ := (P_95_iff R).mp hinj _ _ hy
    have hmem : op (g.coeff j * b) ∈ K := K.mul_mem_left (op b) hgK
    have hann : op (1 - g.coeff j * b) ∈ K :=
      hAK ((hA _).mpr (by rw [mul_sub, mul_one, ← mul_assoc, ← hb, sub_self]))
    have hone : (1 : Rᵐᵒᵖ) ∈ K := by simpa using K.add_mem hann hmem
    exact hK.ne_top ((K.eq_top_iff_one).mpr hone)
  push Not at hsep
  obtain ⟨y, hy, hyw⟩ := hsep
  exact ⟨y, hyw, by simpa only [mul_assoc] using hy⟩

/-- The nonzero scalar annihilating the second polynomial can be taken from a principal
left ideal generated by a single coefficient of the first polynomial. -/
theorem exists_leftScalar_mul_coeff_annihilator_of_P_95_of_P_96
    (hinj : P_95.left R) (hqd : P_96.right R) {f g : R[X]} (hf : f ≠ 0)
    (hfg : f * g = 0) :
    ∃ (i : ℕ) (b : R), b * f.coeff i ≠ 0 ∧ C (b * f.coeff i) * g = 0 := by
  obtain ⟨a, ha, hmin⟩ := exists_minSupport_leftScalar hf
  let i := (C a * f).natDegree
  have hi : (C a * f).coeff i ≠ 0 := leadingCoeff_ne_zero.mpr ha
  obtain ⟨p, hp, hfactor⟩ := factor_of_minSupport hinj hi hmin
  let z := (C a * f).coeff i
  have hz : C z * (p * g) = 0 := by
    rw [← mul_assoc, hfactor, mul_assoc, hfg, mul_zero]
  have clear (n : ℕ) : ∃ c : R, c * z ≠ 0 ∧ C (c * z) * (p * g) = 0 ∧
      ∀ j < n, (c * z) * g.coeff j = 0 := by
    induction n with
    | zero => exact ⟨1, by simpa only [one_mul] using (show z ≠ 0 from hi), by simpa using hz, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc, hcz, hprev⟩ := ih
      obtain ⟨y, hy, hkill⟩ := exists_leftScalar_kill_coeff hinj hqd hp hc hcz n
      refine ⟨y * c, by simpa only [mul_assoc] using hy, ?_, ?_⟩
      · rw [mul_assoc y c z, map_mul, mul_assoc, hcz, mul_zero]
      · intro j hj
        rw [mul_assoc y c z]
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
        · rw [mul_assoc y, hprev j hj', mul_zero]
        · exact hkill
  obtain ⟨c, hc, -, hkill⟩ := clear (g.natDegree + 1)
  have hzero : C (c * z) * g = 0 := by
    ext j
    rw [coeff_C_mul, coeff_zero]
    by_cases hj : j ≤ g.natDegree
    · exact hkill j (Nat.lt_succ_of_le hj)
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hj), mul_zero]
  exact ⟨i, c * a, by simpa [z, coeff_C_mul, mul_assoc] using hc,
    by simpa [z, coeff_C_mul, mul_assoc] using hzero⟩

/-- Left principally injective right quasi-duo rings are left McCoy. -/
@[dart_ring_theorem]
theorem T_102295 : P_95.left R ∧ P_96.right R → P_156.left R := by
  rintro ⟨hinj, hqd⟩ f g hf - hfg
  obtain ⟨i, b, hb, hzero⟩ :=
    exists_leftScalar_mul_coeff_annihilator_of_P_95_of_P_96 hinj hqd hf hfg
  exact ⟨b * f.coeff i, hb, hzero⟩

/-- Right principally injective left quasi-duo rings are right McCoy. -/
theorem T_102295_right : P_95.right R ∧ P_96.left R → P_156.right R := by
  rintro ⟨hinj, hqd⟩
  exact T_102295 (R := Rᵐᵒᵖ) ⟨hinj, P_96.well_defined (RingEquiv.opOp R) hqd⟩

end DartLean
