module

public import DartLean.Slop.Distributive.DistributiveHelpers
public import DartLean.Slop.ChainConditions.GoldieDimension
public import DartLean.Slop.RingTheorems.T_120
public import DartLean.Slop.Distributive.SymmetricDistributiveACCP
public import DartLean.Slop.RingTheorems.T_101612.Saturation
public import DartLean.Slop.Distributive.DistributiveNilpotents
public import DartLean.Slop.RingTheorems.T_195
public import DartLean.Slop.RingTheorems.T_147
public import Mathlib.Algebra.Polynomial.EraseLead
public import Mathlib.Algebra.Polynomial.Eval.Coeff

@[expose] public section

/-! # Annihilators in distributive rings with ACC on principal left ideals

The polynomial argument proves semicommutativity by testing one polynomial in a finite family
of uniform quotients. A power divisibility argument then proves that the minimal completely
prime ideals are finite. Decomposing each point-annihilator quotient along these primes
reduces DCC to the primary case. We use Stephenson's distributivity criterion
and the principal-ideal comparison for a completely prime ideal in the Jacobson radical
(Mazurek, *Distributive rings with Goldie dimension one*, Lemma 3.1).
-/

namespace DartLean.DistributiveACCPAnnihilator

universe u

variable {R : Type u} [Ring R]

open DistributiveHelpers

/-! ## Uniform quotients -/

private theorem uniformSum_finset {n : ℕ} {E : Ideal R} (hE : IsUniformSum n E) :
    ∃ F : Finset (Ideal R), (∀ U ∈ F, IsUniformSubmodule U) ∧ F.sup id = E := by
  classical
  induction n generalizing E with
  | zero => exact ⟨∅, by simp, by simp [isUniformSum_zero_iff.mp hE]⟩
  | succ n ih =>
    obtain ⟨U, A, hU, hA, _, rfl⟩ := hE
    obtain ⟨F, hF, hsup⟩ := ih hA
    refine ⟨insert U F, ?_, by rw [Finset.sup_insert, hsup]; rfl⟩
    intro V hV
    rcases Finset.mem_insert.mp hV with rfl | hV
    · exact hU
    · exact hF V hV

private theorem exists_uniform_cover (hd : P_104.left R) (hacc : P_88.left R) :
    ∃ F : Finset (Ideal R), (∀ U ∈ F, IsUniformSubmodule U) ∧
      ∀ x : R, (∀ U ∈ F, x ∈ disjointCompl hd U) → x = 0 := by
  obtain ⟨n, E, hE, he⟩ := exists_isUniformSum_isEssential
    (DistributiveUniform.P_85_left_of_P_88_left hd hacc)
  obtain ⟨F, hF, rfl⟩ := uniformSum_finset hE
  refine ⟨F, hF, fun x hx => ?_⟩
  have disjoint_sup (G : Finset (Ideal R))
      (hG : ∀ U ∈ G, x ∈ disjointCompl hd U) :
      (Ideal.span {x} : Ideal R) ⊓ G.sup id = ⊥ := by
    classical
    induction G using Finset.induction_on with
    | empty => simp
    | insert U G hUG ih =>
      rw [Finset.sup_insert, id_eq, hd, (mem_disjointCompl.mp (hG U (Finset.mem_insert_self _ _))).eq_bot,
        ih (fun V hV => hG V (Finset.mem_insert_of_mem hV)), bot_sup_eq]
  have hn := disjoint_sup F hx
  have hbot : (Ideal.span {x} : Ideal R) = ⊥ := by
    by_contra hne
    exact he _ hne (by rwa [inf_comm])
  simpa [hbot] using (Ideal.subset_span (by simp : x ∈ ({x} : Set R)))

private theorem P_104_left_quotient (hd : P_104.left R) (C : Ideal R) [C.IsTwoSided] :
    P_104.left (R ⧸ C) := by
  let q := Ideal.Quotient.mk C
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  intro I J K
  rw [← Ideal.map_inf_comap_of_surjective q hq I (J ⊔ K)]
  have hsup : Ideal.comap q (J ⊔ K) = Ideal.comap q J ⊔ Ideal.comap q K := by
    have h := Ideal.comap_map_of_surjective q hq (I := J.comap q ⊔ K.comap q)
    rw [Ideal.map_sup_comap_of_surjective q hq] at h
    simpa only [← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr ((Ideal.ker_le_comap q (K := J)).trans le_sup_left)] using h
  rw [hsup, hd, Ideal.map_sup, Ideal.map_inf_comap_of_surjective _ hq,
    Ideal.map_inf_comap_of_surjective _ hq]

private theorem uniform_compl_quotient (hd : P_104.left R) {U : Ideal R}
    (hu : IsUniformSubmodule U) :
    letI := disjointCompl_isTwoSided hd U
    P_105.left (R ⧸ disjointCompl hd U) := by
  let C := disjointCompl hd U
  let : C.IsTwoSided := disjointCompl_isTwoSided hd U
  let q := Ideal.Quotient.mk C
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hc : Disjoint C U := disjoint_disjointCompl hd U
  refine ⟨Ideal.Quotient.nontrivial_iff.mpr (fun h => hu.1 ?_), ?_⟩
  · change C = ⊤ at h
    simpa [h] using hc
  intro I J hi hj him
  have hstrict (K : Ideal (R ⧸ C)) (hK : K ≠ ⊥) : ¬ K.comap q ≤ C := by
    intro h
    apply hK
    rw [← Ideal.map_comap_of_surjective q hq K, Ideal.map_eq_bot_iff_le_ker]
    simpa only [q, Ideal.mk_ker] using h
  have huI : I.comap q ⊓ U ≠ ⊥ :=
    fun h => hstrict I hi ((le_disjointCompl_iff hd).mpr (disjoint_iff.mpr h))
  have huJ : J.comap q ⊓ U ≠ ⊥ :=
    fun h => hstrict J hj ((le_disjointCompl_iff hd).mpr (disjoint_iff.mpr h))
  have hIJ : I.comap q ⊓ J.comap q = C := by
    rw [← Ideal.comap_inf, him, ← RingHom.ker_eq_comap_bot]
    exact Ideal.mk_ker
  apply hu.2 _ _ inf_le_right inf_le_right huI huJ
  rw [inf_inf_inf_comm (Ideal.comap q I) U (Ideal.comap q J) U, inf_idem, hIJ]
  exact hc.eq_bot


/-! ## Semicommutativity from cyclic ACC -/

/-- A left-linear map from a left ideal onto a larger left ideal is injective under
distributivity and ACC on cyclic left ideals. -/
private theorem injective_of_le_range (hd : P_104.left R) (hacc : P_88.left R)
    {H : Ideal R} (f : H →ₗ[R] R) (hH : H ≤ LinearMap.range f) :
    Function.Injective f := by
  classical
  by_contra hf
  have hk : LinearMap.ker f ≠ ⊥ := fun h => hf (LinearMap.ker_eq_bot.mp h)
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  choose p hp using fun y : H => hH y.property
  let x : ℕ → H := fun n => Nat.casesOn n 0 fun m => p^[m] z
  have hstep (n : ℕ) : f (x (n + 1)) = (x n).val := by
    cases n with
    | zero => exact hz
    | succ n =>
      change f (p^[n + 1] z) = (p^[n] z : H).val
      rw [Function.iterate_succ_apply']
      exact hp _
  have hx (n k : ℕ) : f (x (n - k)) = (x (n - (k + 1))).val := by
    by_cases h : k < n
    · simpa only [show n - k = (n - (k + 1)) + 1 by omega] using hstep (n - (k + 1))
    · rw [show n - k = 0 by omega, show n - (k + 1) = 0 by omega]
      exact map_zero f
  have shift (a b : R) (i j k : ℕ) (h : a * (x i).val = b * (x j).val) :
      a * (x (i - k)).val = b * (x (j - k)).val := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have heq : a • x (i - k) = b • x (j - k) := Subtype.ext ih
      simpa only [map_smul, smul_eq_mul, hx] using congrArg f heq
  have hmono (i : ℕ) : ∀ j, i ≤ j → (x i).val ∈ (Ideal.span {(x j).val} : Ideal R) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro j hij
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact Ideal.zero_mem _
      obtain rfl | hlt := eq_or_lt_of_le hij
      · exact Ideal.subset_span rfl
      obtain ⟨a, c, d, h₁, h₂⟩ := exists_stephenson hd (x i).val (x j).val
      have h₃ := shift (1 - a) d j i (j - i) h₂
      rw [show j - (j - i) = i by omega] at h₃
      have ha : a * (x i).val ∈ (Ideal.span {(x j).val} : Ideal R) :=
        Ideal.mem_span_singleton'.mpr ⟨c, h₁.symm⟩
      have hb : (1 - a) * (x i).val ∈ (Ideal.span {(x j).val} : Ideal R) := by
        rw [h₃]
        exact Ideal.mul_mem_left _ _ (ih _ (by omega) _ (by omega))
      simpa [sub_mul] using (Ideal.add_mem _ hb ha)
  refine not_wellFoundedGT_isPrincipal_of_span_chain (fun n => (x n).val)
    (fun n => hmono n (n + 1) n.le_succ) (fun n hn => hz0 ?_) hacc
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hn
  have hh := shift a 1 n (n + 1) n (ha.trans (one_mul _).symm)
  simp only [Nat.sub_self, Nat.add_sub_cancel_left, one_mul] at hh
  change a * (0 : R) = z.val at hh
  exact Subtype.ext (by simpa using hh.symm)

private def pointAnn (x : R) : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R R x)

@[simp] private theorem mem_pointAnn {x a : R} : a ∈ pointAnn x ↔ a * x = 0 := Iff.rfl

private theorem pointAnn_le_or_le (hd : P_104.left R) (hu : P_105.left R) (x y : R) :
    pointAnn x ≤ pointAnn y ∨ pointAnn y ≤ pointAnn x := by
  by_contra hc
  push Not at hc
  obtain ⟨a, ha, hay⟩ := Set.not_subset.mp hc.1
  obtain ⟨b, hb, hbx⟩ := Set.not_subset.mp hc.2
  obtain ⟨c, d, heq, hn⟩ :=
    exists_mul_eq_mul_ne_zero_of_P_105_left hu
      (show a * y ≠ 0 from fun e => hay (mem_pointAnn.mpr e))
      (show b * x ≠ 0 from fun e => hbx (mem_pointAnn.mpr e))
  have A : (c * a) * x = 0 := by rw [mul_assoc, mem_pointAnn.mp ha, mul_zero]
  have B : (d * b) * y = 0 := by rw [mul_assoc, mem_pointAnn.mp hb, mul_zero]
  have eq : (c * a) * y = (d * b) * x := by simpa only [mul_assoc] using heq
  obtain ⟨t, r, s, h₁, h₂⟩ := exists_stephenson hd (c * a) (d * b)
  have hz₁ : t * ((d * b) * x) = 0 := by
    rw [← eq, ← mul_assoc, h₁, mul_assoc, B, mul_zero]
  have hz₂ : (1 - t) * ((d * b) * x) = 0 := by
    rw [← mul_assoc, h₂, mul_assoc, A, mul_zero]
  have hf : (d * b) * x = 0 := by
    simpa [sub_mul, hz₁] using hz₂
  apply hn
  simpa only [mul_assoc, heq] using hf


private theorem pointAnn_pow_strictAnti (hu : P_105.left R) {s b : R}
    (h : pointAnn (s * b) < pointAnn b) :
    StrictAnti (fun n : ℕ => pointAnn (s ^ n * b)) := by
  have h₀ : pointAnn (s * b) ≤ pointAnn b := h.le
  have step (n : ℕ) : pointAnn (s ^ (n + 1) * b) ≤ pointAnn (s ^ n * b) := by
    intro x hx
    apply mem_pointAnn.mpr
    have hm : x * s ^ n ∈ pointAnn (s * b) := by
      simpa only [mem_pointAnn, pow_succ, mul_assoc] using hx
    simpa only [mul_assoc] using mem_pointAnn.mp (h₀ hm)
  have anti : Antitone (fun n : ℕ => pointAnn (s ^ n * b)) := antitone_nat_of_succ_le step
  have hb : b ≠ 0 := by
    rintro rfl
    simp only [mul_zero, lt_self_iff_false] at h
  have hpow (n : ℕ) : s ^ n * b ≠ 0 := by
    intro hz
    have hm : (1 : R) ∈ pointAnn (s ^ n * b) := by simp [hz]
    have := anti (Nat.zero_le n) hm
    simp [hb] at this
  obtain ⟨x, hx, hxs⟩ := Set.not_subset.mp h.not_ge
  refine strictAnti_nat_of_succ_lt fun n => lt_of_le_not_ge (step n) ?_
  intro hn
  have hxb : x * (s * b) ≠ 0 := fun h => hxs (mem_pointAnn.mpr h)
  obtain ⟨u, v, huv, hne⟩ :=
    exists_mul_eq_mul_ne_zero_of_P_105_left hu (hpow (n + 1)) hxb
  have hk : u * s ^ n - v * x ∈ pointAnn (s * b) := by
    simp only [mem_pointAnn, sub_mul, mul_assoc, sub_eq_zero]
    simpa only [pow_succ, mul_assoc] using huv
  have huc : u ∈ pointAnn (s ^ n * b) := by
    have := h₀ hk
    simpa only [mem_pointAnn, sub_mul, mul_assoc, mem_pointAnn.mp hx, mul_zero, sub_zero] using this
  exact hne (mem_pointAnn.mp (hn huc))

private theorem pointAnn_add_eq_of_lt (hd : P_104.left R) (hu : P_105.left R)
    {x y : R} (h : pointAnn x < pointAnn y) : pointAnn (x + y) = pointAnn x := by
  have hle : pointAnn x ≤ pointAnn (x + y) := by
    intro a ha
    simp only [mem_pointAnn, mul_add, mem_pointAnn.mp ha, mem_pointAnn.mp (h.le ha), add_zero]
  have hnot : ¬ pointAnn y ≤ pointAnn (x + y) := by
    intro hy
    apply h.not_ge
    intro a ha
    simpa only [mem_pointAnn, mul_add, mem_pointAnn.mp ha, add_zero] using hy ha
  have hs := (pointAnn_le_or_le hd hu (x + y) y).resolve_right hnot
  exact le_antisymm (fun a ha => by
    simpa only [mem_pointAnn, mul_add, mem_pointAnn.mp (hs ha), add_zero] using ha) hle

open Polynomial

private noncomputable def intEval (s : R) : Polynomial ℤ →+* R :=
  eval₂RingHom' (Int.castRingHom R) s (fun a => Int.cast_commute a s)

@[simp] private theorem intEval_X (s : R) : intEval s X = s := eval₂_X _ _

private theorem mul_intEval_mul_eq_zero {s b x : R} {P : Polynomial ℤ}
    (h : ∀ i ∈ P.support, x * (s ^ i * b) = 0) : x * (intEval s P * b) = 0 := by
  change x * (P.eval₂ (Int.castRingHom R) s * b) = 0
  rw [eval₂_eq_sum]
  simp only [Polynomial.sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro i hi
  change x * ((P.coeff i : R) * s ^ i * b) = 0
  rw [← mul_assoc x, ← mul_assoc x, (Int.cast_commute (P.coeff i) x).eq.symm, mul_assoc,
    mul_assoc, h i hi, mul_zero]

private theorem pointAnn_intEval_of_lt (hd : P_104.left R) (hu : P_105.left R)
    {s b : R} (h : pointAnn (s * b) < pointAnn b)
    {P : Polynomial ℤ} (hm : P.Monic) (hn : 0 < P.natDegree) :
    pointAnn (intEval s P * b) = pointAnn (s ^ P.natDegree * b) := by
  have hstrict := pointAnn_pow_strictAnti hu h
  have hlower : pointAnn (s ^ (P.natDegree - 1) * b) ≤
      pointAnn (intEval s P.eraseLead * b) := by
    intro x hx
    refine mem_pointAnn.mpr (mul_intEval_mul_eq_zero fun i hi => ?_)
    rw [eraseLead_support, Finset.mem_erase] at hi
    have hi' : i ≤ P.natDegree - 1 := by
      have := le_natDegree_of_mem_supp i hi.2
      omega
    exact mem_pointAnn.mp (hstrict.antitone hi' hx)
  have hlt : pointAnn (s ^ P.natDegree * b) < pointAnn (intEval s P.eraseLead * b) :=
    (hstrict (show P.natDegree - 1 < P.natDegree by omega)).trans_le hlower
  have heval : intEval s P * b = (s ^ P.natDegree * b) + intEval s P.eraseLead * b := by
    have hp := congrArg (intEval s) P.eraseLead_add_C_mul_X_pow
    rw [map_add, map_mul, map_pow, intEval_X, hm.leadingCoeff] at hp
    have hone : intEval s (C 1) = 1 := by simp
    rw [hone, one_mul] at hp
    rw [← hp, add_mul, add_comm]
  rw [heval, pointAnn_add_eq_of_lt hd hu hlt]


private theorem pointAnn_le_intEval_of_le {s b : R} (h : pointAnn b ≤ pointAnn (s * b))
    (P : Polynomial ℤ) : pointAnn b ≤ pointAnn (intEval s P * b) := by
  intro x hx
  refine mem_pointAnn.mpr (mul_intEval_mul_eq_zero fun i _ => ?_)
  have step (i : ℕ) : x * s ^ i ∈ pointAnn b := by
    induction i with
    | zero => simpa using hx
    | succ i ih => simpa only [mem_pointAnn, pow_succ, mul_assoc] using h ih
  simpa only [mul_assoc] using mem_pointAnn.mp (step i)

/-- The polynomials whose induced action on a nonzero uniform cyclic ideal has nonzero kernel. -/
private def badPolynomials (hu : P_105.left R) (s b : R) (hb : b ≠ 0)
    (h : pointAnn b ≤ pointAnn (s * b)) : Ideal (Polynomial ℤ) where
  carrier := {P | ∃ x : R, x * b ≠ 0 ∧ x * (intEval s P * b) = 0}
  zero_mem' := ⟨1, by simpa using hb, by simp⟩
  add_mem' {P Q} := by
    rintro ⟨x, hx, hxP⟩ ⟨y, hy, hyQ⟩
    obtain ⟨u, v, huv, hne⟩ := exists_mul_eq_mul_ne_zero_of_P_105_left hu hx hy
    refine ⟨u * x, by simpa only [mul_assoc] using hne, ?_⟩
    have huP : (u * x) * (intEval s P * b) = 0 := by
      rw [mul_assoc, hxP, mul_zero]
    have hvQ : (u * x) * (intEval s Q * b) = 0 := by
      have hh := pointAnn_le_intEval_of_le h Q
        (show u * x - v * y ∈ pointAnn b by
          simpa only [mem_pointAnn, sub_mul, mul_assoc, sub_eq_zero] using huv)
      simpa only [mem_pointAnn, sub_mul, mul_assoc, hyQ, mul_zero, sub_zero] using hh
    rw [map_add, add_mul, mul_add, huP, hvQ, add_zero]
  smul_mem' A P := by
    rintro ⟨x, hx, hxP⟩
    refine ⟨x, hx, ?_⟩
    have hh := mem_pointAnn.mp (pointAnn_le_intEval_of_le h A
      (show x * intEval s P ∈ pointAnn b from mem_pointAnn.mpr (by
        simpa only [mul_assoc] using hxP)))
    simpa only [smul_eq_mul, mul_comm A P, map_mul, mul_assoc] using hh

private theorem badPolynomials_ne_top (hu : P_105.left R) (s b : R) (hb : b ≠ 0)
    (h : pointAnn b ≤ pointAnn (s * b)) : badPolynomials hu s b hb h ≠ ⊤ := by
  intro ht
  have hm : (1 : Polynomial ℤ) ∈ badPolynomials hu s b hb h := by simp [ht]
  obtain ⟨x, hx, h₁⟩ := hm
  exact hx (by simpa using h₁)

private noncomputable def testProduct : ℕ → Polynomial ℤ
  | 0 => X
  | n + 1 => testProduct n * (1 + testProduct n)

private noncomputable def testPolynomial : ℕ → Polynomial ℤ
  | 0 => X
  | n + 1 => 1 + testProduct n

private theorem testProduct_dvd (i j : ℕ) (h : i ≤ j) :
    testPolynomial i ∣ testProduct j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact dvd_rfl
  | succ j ih =>
    obtain hlt | rfl := lt_or_eq_of_le h
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (dvd_mul_right _ _)
    · exact dvd_mul_left _ _

private theorem testProduct_spec (n : ℕ) :
    (testProduct n).Monic ∧ 0 < (testProduct n).natDegree := by
  induction n with
  | zero => exact ⟨monic_X, by simp [testProduct]⟩
  | succ n ih =>
    have hp : (1 + testProduct n).Monic :=
      ih.1.add_of_right (by apply degree_lt_degree; simpa using ih.2)
    refine ⟨ih.1.mul hp, ?_⟩
    rw [testProduct, ih.1.natDegree_mul hp, natDegree_one_add]
    omega

private theorem testPolynomial_spec (n : ℕ) :
    (testPolynomial n).Monic ∧ 0 < (testPolynomial n).natDegree := by
  cases n with
  | zero => exact ⟨monic_X, by simp [testPolynomial]⟩
  | succ n =>
    have hn := testProduct_spec n
    exact ⟨hn.1.add_of_right (by apply degree_lt_degree; simpa using hn.2), by
      simpa only [testPolynomial, natDegree_one_add] using hn.2⟩

private theorem testPolynomial_subsingleton (J : Ideal (Polynomial ℤ)) (hJ : J ≠ ⊤) :
    {n : ℕ | testPolynomial n ∈ J}.Subsingleton := by
  suffices hh : ∀ i j : ℕ, i < j → testPolynomial i ∈ J → testPolynomial j ∈ J → False by
    intro i hi j hj
    rcases lt_trichotomy i j with h | h | h
    · exact (hh i j h hi hj).elim
    · exact h
    · exact (hh j i h hj hi).elim
  intro i j hij hi hj
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨a, ha⟩ := testProduct_dvd i j (Nat.lt_succ_iff.mp hij)
    have hprod : testProduct j ∈ J := by
      rw [ha, mul_comm]
      exact J.mul_mem_left _ hi
    have h₁ : (1 : Polynomial ℤ) ∈ J := by
      simpa only [testPolynomial, add_sub_cancel_right] using J.sub_mem hj hprod
    exact hJ (Ideal.eq_top_of_isUnit_mem J h₁ isUnit_one)

private theorem exists_monic_avoiding {ι : Type*} (F : Finset ι)
    (J : ι → Ideal (Polynomial ℤ)) (hJ : ∀ i ∈ F, J i ≠ ⊤) :
    ∃ P : Polynomial ℤ, P.Monic ∧ 0 < P.natDegree ∧ ∀ i ∈ F, P ∉ J i := by
  have hfin : (⋃ i ∈ (F : Set ι), {n : ℕ | testPolynomial n ∈ J i}).Finite :=
    F.finite_toSet.biUnion fun i hi => (testPolynomial_subsingleton (J i) (hJ i hi)).finite
  obtain ⟨n, hn⟩ := hfin.exists_notMem
  exact ⟨testPolynomial n, (testPolynomial_spec n).1, (testPolynomial_spec n).2,
    fun i hi h => hn (Set.mem_iUnion₂.mpr ⟨i, hi, h⟩)⟩


private theorem hom_intEval {S : Type*} [Ring S] (f : R →+* S) (s : R)
    (P : Polynomial ℤ) : f (intEval s P) = intEval (f s) P := by
  change f (P.eval₂ (Int.castRingHom R) s) = P.eval₂ (Int.castRingHom S) (f s)
  rw [hom_eval₂, RingHom.ext_int (f.comp (Int.castRingHom R)) (Int.castRingHom S)]

private theorem pointAnn_ge_mul_of_distrib_accp (hd : P_104.left R) (hacc : P_88.left R)
    {t b : R} (h : pointAnn (t * b) ≤ pointAnn b) : pointAnn b ≤ pointAnn (t * b) := by
  let g := LinearMap.toSpanSingleton R R (t * b)
  let k := LinearMap.toSpanSingleton R R b
  let f := ((LinearMap.ker g).liftQ k h).comp g.quotKerEquivRange.symm.toLinearMap
  have hf (x : R) : f (g.rangeRestrict x) = k x := by
    change (LinearMap.ker g).liftQ k h (g.quotKerEquivRange.symm ⟨g x, _⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hH : LinearMap.range g ≤ LinearMap.range f := by
    rintro z ⟨x, rfl⟩
    exact ⟨g.rangeRestrict (x * t), by simp only [hf, g, k, LinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_assoc]⟩
  have hinj := injective_of_le_range hd hacc f hH
  intro x hx
  have hzero : g.rangeRestrict x = 0 := hinj (by
    simp only [hf, k, LinearMap.toSpanSingleton_apply, smul_eq_mul, mem_pointAnn.mp hx, map_zero])
  exact congrArg Subtype.val hzero

private theorem semicommutative_of_uniform_family (hd : P_104.left R) (hacc : P_88.left R)
    {ι : Type*} (F : Finset ι) (Q : ι → Type u) [∀ i, Ring (Q i)]
    (q : ∀ i, R →+* Q i)
    (hdu : ∀ i ∈ F, P_104.left (Q i)) (huu : ∀ i ∈ F, P_105.left (Q i))
    (hdetect : ∀ x : R, (∀ i ∈ F, q i x = 0) → x = 0) : P_32 R := by
  classical
  intro a b hab s
  let J (U : ι) : Ideal (Polynomial ℤ) :=
    if hU : U ∈ F then
      if hb : q U b ≠ 0 then
        if hle : pointAnn (q U b) ≤ pointAnn (q U s * q U b) then
          badPolynomials (huu U hU) (q U s) (q U b) hb hle
        else ⊥
      else ⊥
    else ⊥
  have hJ (U : ι) (hU : U ∈ F) : J U ≠ ⊤ := by
    dsimp only [J]
    rw [dite_eq_left hU]
    split_ifs with hb hle
    · exact badPolynomials_ne_top _ _ _ hb hle
    all_goals exact bot_ne_top
  obtain ⟨P, hm, hn, hP⟩ := exists_monic_avoiding F J hJ
  let t := intEval s P
  have htp (U : ι) : q U t = intEval (q U s) P := hom_intEval _ _ _
  have weak (U : ι) (hU : U ∈ F) (hle : pointAnn (q U b) ≤ pointAnn (q U s * q U b)) :
      pointAnn (q U t * q U b) ≤ pointAnn (q U b) := by
    intro x hx
    by_contra hb'
    have hb : q U b ≠ 0 := fun h => hb' (by simp [h])
    exact hP U hU (by
      simp only [J, dite_eq_left hU, dite_eq_left hb, dite_eq_left hle]
      exact ⟨x, fun h => hb' (mem_pointAnn.mpr h), by rwa [← htp]⟩)
  have strict (U : ι) (hU : U ∈ F) (hle : ¬ pointAnn (q U b) ≤ pointAnn (q U s * q U b)) :
      pointAnn (q U t * q U b) ≤ pointAnn (q U s * q U b) := by
    have hh := (pointAnn_le_or_le (hdu U hU) (huu U hU) _ _).resolve_left hle
    have hh' := lt_of_le_not_ge hh hle
    rw [htp, pointAnn_intEval_of_lt (hdu U hU) (huu U hU) hh' hm hn]
    have hanti := (pointAnn_pow_strictAnti (huu U hU) hh').antitone (show 1 ≤ P.natDegree by omega)
    simpa only [pow_one] using hanti
  have ht : pointAnn (t * b) ≤ pointAnn b := by
    intro x hx
    refine mem_pointAnn.mpr (hdetect (x * b) fun U hU => ?_)
    have hxq : q U x ∈ pointAnn (q U t * q U b) := by
      apply mem_pointAnn.mpr
      simpa only [map_mul, map_zero] using congrArg (q U) (mem_pointAnn.mp hx)
    rw [map_mul]
    by_cases hle : pointAnn (q U b) ≤ pointAnn (q U s * q U b)
    · exact mem_pointAnn.mp (weak U hU hle hxq)
    · have hrev := (pointAnn_le_or_le (hdu U hU) (huu U hU) _ _).resolve_left hle
      exact mem_pointAnn.mp (hrev (strict U hU hle hxq))
  have ha := pointAnn_ge_mul_of_distrib_accp hd hacc ht (mem_pointAnn.mpr hab)
  apply hdetect
  intro U hU
  rw [map_mul, map_mul, mul_assoc]
  by_cases hle : pointAnn (q U b) ≤ pointAnn (q U s * q U b)
  · apply mem_pointAnn.mp (hle (mem_pointAnn.mpr ?_))
    simpa only [map_mul, map_zero] using congrArg (q U) hab
  · apply mem_pointAnn.mp (strict U hU hle (mem_pointAnn.mpr ?_))
    simpa only [map_mul, map_zero] using congrArg (q U) (mem_pointAnn.mp ha)

/-- Left distributivity and ACC on principal left ideals imply semicommutativity.
Uniform quotients compare point annihilators, and one integer polynomial realizes the needed
comparisons simultaneously in the finite family of quotients. -/
theorem semicommutative (hd : P_104.left R) (hacc : P_88.left R) : P_32 R := by
  obtain ⟨F, huF, hdetect⟩ := exists_uniform_cover hd hacc
  let C (U : Ideal R) := disjointCompl hd U
  let iC (U : Ideal R) : (C U).IsTwoSided := disjointCompl_isTwoSided hd U
  let Q (U : Ideal R) : Type u := R ⧸ C U
  let instQ (U : Ideal R) : Ring (Q U) := inferInstanceAs (Ring (R ⧸ C U))
  let q (U : Ideal R) : R →+* Q U := Ideal.Quotient.mk (C U)
  exact semicommutative_of_uniform_family hd hacc F Q q
    (fun U _ => P_104_left_quotient hd (C U))
    (fun U hU => uniform_compl_quotient hd (huF U hU))
    (fun x hx => hdetect x fun U hU => Ideal.Quotient.eq_zero_iff_mem.mp (hx U hU))


/-! ## Chain condition from primary point annihilators -/

/-- If a completely prime ideal is contained in every maximal left ideal, each element outside
it acts injectively by right multiplication. -/
theorem eq_zero_of_mul_eq_zero_of_not_mem (hd : P_104.left R) (hacc : P_88.left R)
    {Q : Set R} (hQ : DistributiveUniformDim.IsCP Q)
    (hQM : ∀ M : Ideal R, M.IsMaximal → Q ⊆ M)
    {t x : R} (ht : t ∉ Q) (hx : x * t = 0) : x = 0 := by
  let L : Ideal R := {
    carrier := {z | ∃ n : ℕ, z * t ^ n = 0}
    zero_mem' := ⟨0, by simp⟩
    add_mem' := by
      rintro a b ⟨i, hi⟩ ⟨j, hj⟩
      refine ⟨i + j, ?_⟩
      rw [add_mul, pow_add, ← mul_assoc, hi, zero_mul, zero_add,
        ← pow_add, add_comm i j, pow_add, ← mul_assoc, hj, zero_mul]
    smul_mem' r := by
      rintro z ⟨n, hn⟩
      exact ⟨n, by rw [smul_eq_mul, mul_assoc, hn, mul_zero]⟩ }
  let f : L →ₗ[R] R := (LinearMap.mulRight R t).comp L.subtype
  have hL : L ≤ LinearMap.range f := by
    rintro z ⟨n, hn⟩
    have hz : z ∈ Q :=
      (hQ.mem_or_mem (hn.symm ▸ hQ.zero_mem)).resolve_right
        (fun h => ht (hQ.mem_of_pow_mem n h))
    obtain ⟨a, ha⟩ := SymDistACCP.exists_mul_eq_of_mem hd hQ hQM hz ht
    refine ⟨⟨a, show ∃ n : ℕ, a * t ^ n = 0 from ⟨n + 1, ?_⟩⟩, ha⟩
    rw [pow_succ', ← mul_assoc, ha, hn]
  have hinj := injective_of_le_range hd hacc f hL
  let l : L := ⟨x, ⟨1, by simpa using hx⟩⟩
  have hzero : f l = f 0 := by simpa [f, l]
  exact congrArg Subtype.val (hinj hzero)

/-- In a semicommutative ring, this is the condition that every left zero divisor in the quotient
by the left annihilator of `y` is nilpotent. -/
def IsPrimaryPoint (y : R) : Prop :=
  ∀ a x : R, x * y ≠ 0 → x * (a * y) = 0 → ∃ n : ℕ, a ^ n * y = 0

private theorem mul_mul_eq_zero_of_semicommutative (hsc : P_32 R) {x z a : R} (h : x * z = 0) :
    x * (a * z) = 0 := by
  simpa only [mul_assoc] using hsc x z h a

private theorem span_le_of_pointAnn_gt (hd : P_104.left R) (hsc : P_32 R)
    {x y : R} (hy : IsPrimaryPoint y) (h : pointAnn y < pointAnn x) :
    (Ideal.span {x} : Ideal R) < Ideal.span {y} := by
  obtain ⟨a, c, d, ha, hb⟩ := exists_stephenson hd x y
  let b := 1 - a
  obtain ⟨r, hr, hry⟩ := Set.not_subset.mp h.not_ge
  have hrby : r * (b * y) = 0 := by
    change r * ((1 - a) * y) = 0
    rw [hb]
    exact mul_mul_eq_zero_of_semicommutative hsc (mem_pointAnn.mp hr)
  obtain ⟨n, hbn⟩ := hy b r (fun h => hry (mem_pointAnn.mpr h)) hrby
  have hbnx : b ^ n * x = 0 := mem_pointAnn.mp (h.le (mem_pointAnn.mpr hbn))
  have hyx : x ∈ (Ideal.span {y} : Ideal R) := by
    have he (m : ℕ) : x - b ^ m * x ∈ (Ideal.span {y} : Ideal R) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have hbax : b ^ m * (a * x) ∈ (Ideal.span {y} : Ideal R) := by
          rw [ha]
          exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
        have h₀ : b * x = x - a * x := by rw [show b = 1 - a by rfl, sub_mul, one_mul]
        rw [pow_succ, mul_assoc, h₀, mul_sub, sub_sub_eq_add_sub]
        have e : x + b ^ m * (a * x) - b ^ m * x =
            (x - b ^ m * x) + b ^ m * (a * x) := by abel
        rw [e]
        exact Ideal.add_mem _ ih hbax
    simpa only [hbnx, sub_zero] using he n
  refine lt_of_le_not_ge ((Ideal.span_singleton_le_iff_mem _).mpr hyx) fun hle => h.not_ge ?_
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self y))
  intro z hz
  exact mem_pointAnn.mpr (by rw [← hr]; exact mul_mul_eq_zero_of_semicommutative hsc (mem_pointAnn.mp hz))

private theorem span_disjoint_of_pointAnn_incomparable (hd : P_104.left R) (hsc : P_32 R)
    {x y : R} (hx : IsPrimaryPoint x) (hy : IsPrimaryPoint y)
    (hxy : ¬ pointAnn x ≤ pointAnn y) (hyx : ¬ pointAnn y ≤ pointAnn x) :
    Disjoint (Ideal.span {x} : Ideal R) (Ideal.span {y}) := by
  obtain ⟨a, c, d, ha, hb⟩ := exists_stephenson hd x y
  let b := 1 - a
  obtain ⟨r, hr, hr'⟩ := Set.not_subset.mp hxy
  obtain ⟨s, hs, hs'⟩ := Set.not_subset.mp hyx
  have hax : s * (a * x) = 0 := by rw [ha]; exact mul_mul_eq_zero_of_semicommutative hsc (mem_pointAnn.mp hs)
  have hby : r * (b * y) = 0 := by
    change r * ((1 - a) * y) = 0
    rw [hb]
    exact mul_mul_eq_zero_of_semicommutative hsc (mem_pointAnn.mp hr)
  obtain ⟨m, hm⟩ := hx a s (fun h => hs' (mem_pointAnn.mpr h)) hax
  obtain ⟨n, hn⟩ := hy b r (fun h => hr' (mem_pointAnn.mpr h)) hby
  rw [Submodule.disjoint_def]
  intro z hzx hzy
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hzx
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hzy
  have hma : a ^ m * (t * x) = 0 := mul_mul_eq_zero_of_semicommutative hsc hm
  have hnb : b ^ n * (t * x) = 0 := hw ▸ mul_mul_eq_zero_of_semicommutative hsc hn
  have hab : Commute a b := by
    change a * (1 - a) = (1 - a) * a
    rw [mul_sub, sub_mul, one_mul, mul_one]
  have hone : a + b = 1 := by simp [b]
  have hh : (a + b) ^ (m + n) * (t * x) = 0 := by
    rw [hab.add_pow, Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : m ≤ i
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [pow_add, mul_assoc, mul_assoc, mul_assoc]
      have hh := mul_mul_eq_zero_of_semicommutative hsc (a := a ^ k * (b ^ (m + n - (m + k)) *
        ((m + n).choose (m + k) : R))) hma
      simpa only [mul_assoc] using hh
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show n ≤ m + n - i by omega)
      rw [hk, pow_add]
      have h := mul_mul_eq_zero_of_semicommutative hsc (a := b ^ k * ((m + n).choose i : R)) hnb
      simp only [mul_assoc] at h ⊢
      rw [h, mul_zero]
  simpa [hone] using hh


private theorem primary_wellFounded (hd : P_104.left R) (hacc : P_88.left R) (hsc : P_32 R) :
    WellFounded (fun x y : {x : R // IsPrimaryPoint x} => pointAnn x.val < pointAnn y.val) := by
  let f (x : {x : R // IsPrimaryPoint x}) : {I : Ideal R // I.IsPrincipal} :=
    ⟨Ideal.span {x.val}, ⟨x.val, rfl⟩⟩
  apply Subrelation.wf (r := InvImage (· > ·) f) _ (InvImage.wf f hacc)
  intro x y h
  exact span_le_of_pointAnn_gt hd hsc x.property h

private theorem disjoint_sup_range (hd : P_104.left R) {I : Ideal R}
    {f : ℕ → Ideal R} (n : ℕ) (h : ∀ i < n, Disjoint I (f i)) :
    Disjoint I ((Finset.range n).sup f) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.sup_insert, disjoint_iff, hd,
      (h n n.lt_succ_self).eq_bot, (ih (fun i hi => h i (hi.trans n.lt_succ_self))).eq_bot,
      bot_sup_eq]

private theorem no_primary_antichain (hd : P_104.left R) (hacc : P_88.left R) (hsc : P_32 R)
    (x : ℕ → {x : R // IsPrimaryPoint x}) (hx : ∀ i j, i ≠ j → ¬ pointAnn (x i).val ≤ pointAnn (x j).val) :
    False := by
  have hud := DistributiveUniform.P_85_left_of_P_88_left hd hacc
  let f (n : ℕ) : Ideal R := Ideal.span {(x n).val}
  refine hud ⟨f, fun n hn => ?_, iSupIndep_nat_of_disjoint_sup_range f fun n => ?_⟩
  · have hx0 : (x n).val = 0 := by
      have hh := Ideal.mem_span_singleton_self (x n).val
      change (x n).val ∈ f n at hh
      simpa only [hn, Submodule.mem_bot] using hh
    apply hx (n + 1) n (by omega)
    rw [hx0]
    intro a _
    exact mem_pointAnn.mpr (mul_zero a)
  · exact disjoint_sup_range hd n fun i hi =>
      span_disjoint_of_pointAnn_incomparable hd hsc (x n).property (x i).property
        (hx n i hi.ne.symm) (hx i n hi.ne)

private theorem primary_not_bad_seq (hd : P_104.left R) (hacc : P_88.left R) (hsc : P_32 R)
    (x : ℕ → {x : R // IsPrimaryPoint x}) (hx : ∀ i j, i < j → ¬ pointAnn (x i).val ≤ pointAnn (x j).val) :
    False := by
  classical
  let r (i j : ℕ) : Prop := pointAnn (x i).val < pointAnn (x j).val
  have hw : WellFounded r := InvImage.wf x (primary_wellFounded hd hacc hsc)
  have tail (n : ℕ) : ∃ i ≥ n, ∀ j > i, ¬ pointAnn (x j).val ≤ pointAnn (x i).val := by
    obtain ⟨i, hi, hmin⟩ := hw.has_min {k : ℕ | n ≤ k} ⟨n, show n ≤ n from le_rfl⟩
    refine ⟨i, hi, fun j hj hj' => hmin j (hi.trans hj.le) ?_⟩
    exact lt_of_le_not_ge hj' (hx i j hj)
  choose pick hge hpick using tail
  let f : ℕ → ℕ := Nat.rec (pick 0) fun _ i => pick (i + 1)
  have hf : StrictMono f := strictMono_nat_of_lt_succ fun n => (hge (f n + 1))
  apply no_primary_antichain hd hacc hsc (fun n => x (f n))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hx _ _ (hf h)
  · have h' : f j < f i := hf h
    cases j with
    | zero => exact hpick 0 _ h'
    | succ j => exact hpick (f j + 1) _ h'

/-- The order on primary point annihilators has finite width and satisfies DCC. Consequently any
family of left annihilators generated by intersections of these points also satisfies DCC. -/
theorem P_90_left_of_primary_points (hd : P_104.left R) (hacc : P_88.left R) (hsc : P_32 R)
    (hprimary : ∀ y : R, ∃ S : Set {z : R // IsPrimaryPoint z},
      ∀ a : R, a * y = 0 ↔ ∀ z ∈ S, a * z.val = 0) : P_90.left R := by
  classical
  intro f hann hmono
  by_contra! h
  choose X hX using hann
  choose S hS using hprimary
  have hrepr (n : ℕ) (a : R) : a ∈ f n ↔ ∀ y ∈ X n, ∀ z ∈ S y, a * z.val = 0 := by
    rw [hX]
    exact ⟨fun ha y hy => (hS y a).mp (ha y hy), fun ha y hy => (hS y a).mpr (ha y hy)⟩
  have hex (n : ℕ) : ∃ z : {z : R // IsPrimaryPoint z},
      f (n + 1) ⊆ (pointAnn z.val : Set R) ∧ ¬ f n ⊆ (pointAnn z.val : Set R) := by
    obtain ⟨a, ha, ha'⟩ := Set.not_subset.mp (h n)
    have hnot := mt (hrepr (n + 1) a).mpr ha'
    push Not at hnot
    obtain ⟨y, hy, z, hz, hne⟩ := hnot
    exact ⟨z, fun b hb => mem_pointAnn.mpr ((hrepr (n + 1) b).mp hb y hy z hz),
      fun hh => hne (mem_pointAnn.mp (hh ha))⟩
  choose z hz using hex
  refine primary_not_bad_seq hd hacc hsc z fun i j hij hle => (hz j).2 ?_
  have hanti : Antitone f := antitone_nat_of_succ_le hmono
  exact (hanti (Nat.succ_le_of_lt hij)).trans ((hz i).1.trans hle)


/-! ## Quotients by point annihilators -/

private theorem pointAnn_isTwoSided (hsc : P_32 R) (y : R) : (pointAnn y).IsTwoSided :=
  ⟨fun s hx => mem_pointAnn.mpr (by
    rw [mul_assoc]
    exact mul_mul_eq_zero_of_semicommutative hsc (mem_pointAnn.mp hx))⟩

private theorem semicommutative_pointQuotient (hsc : P_32 R) (y : R) :
    letI := pointAnn_isTwoSided hsc y
    P_32 (R ⧸ pointAnn y) := by
  let : (pointAnn y).IsTwoSided := pointAnn_isTwoSided hsc y
  let f := Ideal.Quotient.mk (pointAnn y)
  intro x z hx r
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
  change f a * f b = 0 at hx
  change f a * f c * f b = 0
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
  apply mem_pointAnn.mpr
  simpa only [mul_assoc] using
    mul_mul_eq_zero_of_semicommutative hsc (a := c) (by simpa only [mul_assoc] using mem_pointAnn.mp hx)

private theorem P_88_left_pointQuotient (hacc : P_88.left R) (y : R)
    [(pointAnn y).IsTwoSided] : P_88.left (R ⧸ pointAnn y) := by
  classical
  let q := Ideal.Quotient.mk (pointAnn y)
  change WellFoundedGT {I : Ideal (R ⧸ pointAnn y) // I.IsPrincipal}
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro F
  have hgen : ∀ n, ∃ a : R, (F n).val = Ideal.span {q a} := fun n => by
    have := (F n).property
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Submodule.IsPrincipal.generator (F n).val)
    refine ⟨a, ?_⟩
    rw [show q a = Submodule.IsPrincipal.generator (F n).val from ha]
    exact (Submodule.IsPrincipal.span_singleton_generator _).symm
  choose a ha using hgen
  have hsub (m n : ℕ) : (F m).val ≤ (F n).val ↔
      (Ideal.span {a m * y} : Ideal R) ≤ Ideal.span {a n * y} := by
    rw [ha m, ha n, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem,
      Ideal.mem_span_singleton', Ideal.mem_span_singleton']
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective t
      have hh : r * a n - a m ∈ pointAnn y := Ideal.Quotient.eq.mp
        (by simpa only [map_mul] using ht : q (r * a n) = q (a m))
      refine ⟨r, ?_⟩
      simpa only [mem_pointAnn, sub_mul, mul_assoc, sub_eq_zero] using hh
    · rintro ⟨r, hr⟩
      refine ⟨q r, ?_⟩
      rw [← map_mul]
      exact Ideal.Quotient.eq.mpr (by simpa only [mem_pointAnn, sub_mul, mul_assoc, sub_eq_zero] using hr)
  let G : ℕ →o {I : Ideal R // I.IsPrincipal} :=
    ⟨fun n => ⟨Ideal.span {a n * y}, ⟨a n * y, rfl⟩⟩, fun m n h =>
      (hsub m n).mp (F.monotone h)⟩
  obtain ⟨N, hN⟩ := hacc.monotone_chain_condition G
  refine ⟨N, fun n hn => Subtype.ext (le_antisymm (F.monotone hn) ((hsub n N).mpr ?_))⟩
  have hh : G n ≤ G N := (hN n hn).ge
  exact hh

private theorem IsPrimaryPoint_of_nilPrime (hd : P_104.left R) (hacc : P_88.left R) {y : R}
    [(pointAnn y).IsTwoSided] {I : Ideal (R ⧸ pointAnn y)} [I.IsTwoSided]
    (hI : I.IsPrime) (hnil : ∀ z ∈ I, IsNilpotent z) : IsPrimaryPoint y := by
  intro a x hxy hzero
  let q := Ideal.Quotient.mk (pointAnn y)
  have he : q x * q a = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_pointAnn.mpr (by simpa only [mul_assoc] using hzero)
  by_cases ha : q a ∈ I
  · obtain ⟨n, hn⟩ := hnil _ ha
    exact ⟨n, mem_pointAnn.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_pow] using hn))⟩
  · exfalso
    apply hxy
    have hc : DistributiveUniformDim.IsCP (I : Set (R ⧸ pointAnn y)) :=
      ⟨I.zero_mem, fun h₁ h₂ => I.add_mem h₁ h₂, fun a {_} h => I.mul_mem_left a h,
        fun b h => I.mul_mem_right b h, fun h => hI.ne_top' ((Ideal.eq_top_iff_one I).mpr h),
        fun h => hI.mem_or_mem h⟩
    have hQM : ∀ M : Ideal (R ⧸ pointAnn y), M.IsMaximal → (I : Set (R ⧸ pointAnn y)) ⊆ (M : Set (R ⧸ pointAnn y)) :=
      fun M hM => by
        let := hM
        intro x hx
        exact Ring.jacobson_le_of_isMaximal M (CenterTopRegular.le_jacobson_of_forall_isNilpotent hnil hx)
    have hxd := eq_zero_of_mul_eq_zero_of_not_mem (P_104_left_quotient hd (pointAnn y))
      (P_88_left_pointQuotient hacc y) hc hQM ha he
    exact mem_pointAnn.mp (Ideal.Quotient.eq_zero_iff_mem.mp hxd)


/-! ## Finiteness of the minimal completely prime ideals -/

open DistributiveUniformDim SymDistACCP DistributiveSemiNoetherian DistributiveArmendariz

private theorem isCP_of_prime {I : Ideal R} [I.IsTwoSided] (hI : I.IsPrime) :
    IsCP (I : Set R) :=
  ⟨I.zero_mem, fun h₁ h₂ => I.add_mem h₁ h₂, fun a {_} h => I.mul_mem_left a h,
    fun b h => I.mul_mem_right b h, fun h => hI.ne_top' ((Ideal.eq_top_iff_one I).mpr h),
    fun h => hI.mem_or_mem h⟩

private theorem cpIdeal_twoSided {P : Set R} (h : IsCP P) : (cpIdeal h).IsTwoSided :=
  ⟨fun b hx => h.mul_right b hx⟩

private theorem cpIdeal_prime {P : Set R} (h : IsCP P) : (cpIdeal h).IsPrime :=
  ⟨fun ht => h.one_not_mem ((Ideal.eq_top_iff_one _).mp ht), fun hxy => h.mem_or_mem hxy⟩

/-- Modulo the intersection of completely prime ideals, every element of a minimal
completely prime ideal has a right identity in that ideal. -/
private theorem exists_local_identity (hd : P_104.left R) {P : Set R} (hp : IsMinCP P)
    {x : R} (hx : x ∈ P) : ∃ y ∈ P, x * (1 - y) ∈ cpIntersection R := by
  let C := cpIntersection R
  let L : Ideal R := {
    carrier := {r | r * x ∈ C}
    zero_mem' := by simp
    add_mem' := fun {a b} ha hb => by change (a+b)*x ∈ C; rw [add_mul]; exact C.add_mem ha hb
    smul_mem' := fun a b hb => by change (a*b)*x ∈ C; rw [mul_assoc]; exact C.mul_mem_left a hb }
  have htop : cpIdeal hp.1 ⊔ L = ⊤ := by
    by_contra hn
    obtain ⟨M, hm, hle⟩ := Ideal.exists_le_maximal _ hn
    have hPM := le_sup_left.trans hle
    let h := satData hd hm
    let Q := saturate h C
    have hq : IsCP (Q : Set R) := isCP_of_prime (isPrime_saturate_cpIntersection h hm)
    have hQP : (Q : Set R) ⊆ P := by
      rintro a ⟨s, hs, hsa⟩
      exact (hp.1.mem_or_mem (mem_cpIntersection.mp hsa (cpIdeal hp.1)
        (cpIdeal_twoSided hp.1) (cpIdeal_prime hp.1))).resolve_left (fun h => hs (hPM h))
    have hxQ : x ∈ (Q : Set R) := by rwa [hp.2 _ hq hQP]
    obtain ⟨s, hs, hsx⟩ := hxQ
    exact hs ((le_sup_right.trans hle) (show s ∈ L from hsx))
  obtain ⟨y, hy, r, hr, hsum⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp htop)
  refine ⟨y, hy, reversible_cpIntersection ?_⟩
  rw [← hsum, add_sub_cancel_left]
  exact hr

private theorem nil_of_mem_intersection (hsc : P_32 R) {x : R} (hx : x ∈ cpIntersection R) :
    IsNilpotent x :=
  isNilpotent_of_P_34 (T_195 hsc) fun _ hp =>
    mem_cpIntersection.mp hx (cpIdeal hp.1) (cpIdeal_twoSided hp.1) (cpIdeal_prime hp.1)

private theorem pow_mul_zero (hsc : P_32 R) (u r : R) (n : ℕ) (a : R)
    (h : a * u ^ n = 0) : a * (u * r) ^ n = 0 := by
  induction n generalizing a with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', ← mul_assoc] at h
    rw [pow_succ', ← mul_assoc, ← mul_assoc]
    exact ih _ (hsc _ _ h r)

/-- A single power of x belongs to every principal left ideal generated by a power
of y. The exponent works for all m since the geometric sum is inserted into a fixed
zero product. Right multiplication by the resulting nilpotent preserves each left ideal. -/
private theorem pow_mem_all_powers (hd : P_104.left R) (hsc : P_32 R) {x y : R}
    (h : x * (1 - y) ∈ cpIntersection R) :
    ∃ n : ℕ, ∀ m : ℕ, x ^ n ∈ (Ideal.span {y ^ m} : Ideal R) := by
  obtain ⟨n, hn⟩ := nil_of_mem_intersection hsc h
  refine ⟨n, fun m => ?_⟩
  let v := x * (1 - y ^ m)
  have hv : v ^ n = 0 := by
    have hz := pow_mul_zero hsc (x * (1 - y)) (∑ i ∈ Finset.range m, y ^ i) n 1 (by simpa)
    simpa only [one_mul, mul_assoc, mul_neg_geom_sum] using hz
  let L : Ideal R := Ideal.span {y ^ m}
  have step (k : ℕ) : x ^ k - v ^ k ∈ L := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨s, hs⟩ := DistributiveNilpotents.exists_mul_eq_mul_of_isNilpotent hd
        (show IsNilpotent v from ⟨n, hv⟩) (x ^ k - v ^ k)
      have h₁ : (x ^ k - v ^ k) * v ∈ L := hs.symm ▸ L.mul_mem_left s ih
      have h₂ : x ^ (k + 1) * y ^ m ∈ L := L.mul_mem_left _ (Ideal.mem_span_singleton_self _)
      convert L.add_mem h₁ h₂ using 1
      rw [pow_succ, pow_succ, sub_mul, mul_assoc, show v = x * (1 - y ^ m) from rfl]
      noncomm_ring
  simpa only [hv, sub_zero] using step n

/-- Choose a maximal principal left ideal generated by an element divisible by all
powers of some member of P. For any other minimal prime Q we can replace that member
by one congruent to 1 modulo Q. Maximality forces the generator to avoid Q. -/
private theorem exists_isolating_element (hd : P_104.left R) (hacc : P_88.left R)
    (hsc : P_32 R) {P : Set R} (hp : IsMinCP P) :
    ∃ a : R, 1 - a ∈ P ∧ ∀ Q : Set R, IsMinCP Q → Q ≠ P → a ∈ Q := by
  let princ (x : R) : {I : Ideal R // I.IsPrincipal} := ⟨Ideal.span {x}, ⟨x, rfl⟩⟩
  let S := {I : {I : Ideal R // I.IsPrincipal} | ∃ x : R, I = princ x ∧
    ∃ y ∈ P, ∀ n : ℕ, x ∈ (Ideal.span {y ^ n} : Ideal R)}
  have hne : S.Nonempty := ⟨princ 0, 0, rfl, 0, hp.1.zero_mem, fun _ => Ideal.zero_mem _⟩
  obtain ⟨_, ⟨x, rfl, y, hy, hx⟩, hmax⟩ := (@wellFounded_gt _ _ hacc).has_min S hne
  obtain ⟨u, hu, hxu⟩ := exists_local_identity hd hp
    (show x ∈ P from (Ideal.span_singleton_le_iff_mem (cpIdeal hp.1)).mpr
      (show y ^ 1 ∈ cpIdeal hp.1 by rw [pow_one]; exact hy) (hx 1))
  refine ⟨1 - u, by simpa using hu, fun Q hq hne => ?_⟩
  apply (hq.1.mem_or_mem (mem_cpIntersection.mp hxu (cpIdeal hq.1)
    (cpIdeal_twoSided hq.1) (cpIdeal_prime hq.1))).resolve_left
  intro hxQ
  obtain ⟨w, hw, hwQ⟩ := exists_one_sub_mem hd hp.1 hq.1
    (hp.not_subset hq hne.symm) (hq.not_subset hp hne)
  obtain ⟨v, hv, hyv⟩ := exists_local_identity hd hp hy
  let z := 1 - (1 - v) * (1 - w)
  have hz : z ∈ P := by
    rw [show z = v + (1 - v) * w by dsimp [z]; noncomm_ring]
    exact hp.1.add_mem hv (hp.1.mul_left _ hw)
  have hyz : y * (1 - z) ∈ cpIntersection R := by
    dsimp [z]
    rw [sub_sub_cancel, ← mul_assoc]
    exact Ideal.mul_mem_right _ _ hyv
  obtain ⟨k, hk⟩ := pow_mem_all_powers hd hsc hyz
  obtain ⟨t, ht, hzt⟩ := exists_local_identity hd hp hz
  obtain ⟨m, hm⟩ := pow_mem_all_powers hd hsc hzt
  have hle : princ x ≤ princ (z ^ m) :=
    (Ideal.span_singleton_le_iff_mem _).mpr
      ((Ideal.span_singleton_le_iff_mem _).mpr (hk m) (hx k))
  have hrev : princ (z ^ m) ≤ princ x := by
    by_contra hn
    exact hmax _ ⟨z ^ m, rfl, t, ht, hm⟩ (lt_of_le_not_ge hle hn)
  have hzQ : z ∈ Q := hq.1.mem_of_pow_mem m
    ((Ideal.span_singleton_le_iff_mem (cpIdeal hq.1)).mpr hxQ
      (hrev (Ideal.mem_span_singleton_self _)))
  exact hq.1.one_not_mem (by simpa [z] using hq.1.add_mem hzQ (hq.1.mul_left (1 - v) hwQ))

/-- The isolating elements generate the unit ideal. A finite subfamily therefore
detects every minimal completely prime ideal. -/
theorem finite_minimal_cp (hd : P_104.left R) (hacc : P_88.left R) (hsc : P_32 R) :
    {P : Set R | IsMinCP P}.Finite := by
  classical
  let A := {P : Set R // IsMinCP P}
  choose a ha hother using fun P : A => exists_isolating_element hd hacc hsc P.property
  have htop : Ideal.span (Set.range a) = ⊤ := by
    by_contra hn
    obtain ⟨M, hm, hle⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨P, hp, hPM⟩ := exists_isMinCP_subset (isCP_of_isMaximal hd hm)
    let i : A := ⟨P, hp⟩
    exact (isCP_of_isMaximal hd hm).one_not_mem (by
      simpa using M.add_mem (hPM (ha i)) (hle (Ideal.subset_span (Set.mem_range_self i))))
  obtain ⟨T, ht, h1⟩ := Submodule.mem_span_finite_of_mem_span
    ((Ideal.eq_top_iff_one _).mp htop)
  have hmem (i : A) : a i ∈ T := by
    by_contra hn
    apply i.property.1.one_not_mem
    have hsub : (T : Set R) ⊆ (cpIdeal i.property.1 : Set R) := by
      intro x hx
      obtain ⟨j, rfl⟩ := ht hx
      exact hother j _ i.property (fun h => hn ((show j = i from Subtype.ext h.symm) ▸ hx))
    exact (Ideal.span_le.mpr hsub) h1
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun i : A => (⟨a i, hmem i⟩ : T))
  intro i j he
  have heq : a i = a j := congrArg Subtype.val he
  by_contra hn
  have hj : a j ∈ i.val := hother j _ i.property (fun h => hn (Subtype.ext h))
  exact i.property.1.one_not_mem (by simpa [heq] using i.property.1.add_mem (ha i) hj)


/-- Decompose every point into primary points using the central idempotents of the
quotient by its annihilator. The primary annihilators satisfy DCC and have no infinite
antichain, which gives DCC for arbitrary left annihilators. -/
theorem P_90_left (hd : P_104.left R) (hacc : P_88.left R) : P_90.left R := by
  classical
  have hsc := semicommutative hd hacc
  apply P_90_left_of_primary_points hd hacc hsc
  intro y
  let : (pointAnn y).IsTwoSided := pointAnn_isTwoSided hsc y
  let B := R ⧸ pointAnn y
  let q : R →+* B := Ideal.Quotient.mk (pointAnn y)
  have hdB : P_104.left B := P_104_left_quotient hd (pointAnn y)
  have haccB : P_88.left B := P_88_left_pointQuotient hacc y
  have hscB : P_32 B := semicommutative_pointQuotient hsc y
  have hnil := fun (x : B) => @isNilpotent_of_P_34 B _ (T_195 hscB) x
  obtain ⟨m, Q, e, hQ, hcover, he, _, h1eP, heP⟩ :=
    exists_decomposition hdB (finite_minimal_cp hdB haccB hscB) hnil
  let P (i : Fin m) := cpIdeal (hQ i).1
  let hP₂ (i : Fin m) : (P i).IsTwoSided := cpIdeal_twoSided (hQ i).1
  choose c hc using fun i : Fin m => Ideal.Quotient.mk_surjective (e i)
  let z (i : Fin m) := c i * y
  have hcoord (i : Fin m) (x : R) : x * z i = 0 ↔ q x * e i = 0 := by
    rw [show e i = q (c i) from (hc i).symm, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      mem_pointAnn, mul_assoc]
  have hprimary (i : Fin m) : IsPrimaryPoint (z i) := by
    let : (pointAnn (z i)).IsTwoSided := pointAnn_isTwoSided hsc (z i)
    let uq := Ideal.Quotient.mk (P i)
    let f := Ideal.Quotient.lift (pointAnn (z i)) (uq.comp q) (fun x hx => by
      change uq (q x) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have hh := (hcoord i x).mp (mem_pointAnn.mp hx)
      have := (P i).mul_mem_left (q x) (h1eP i)
      simpa only [mul_sub, mul_one, hh, sub_zero] using this)
    have : (P i).IsPrime := cpIdeal_prime (hQ i).1
    have := Ideal.Quotient.isDomain (P i)
    apply IsPrimaryPoint_of_nilPrime hd hacc (I := RingHom.ker f) (RingHom.ker_isPrime f)
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hap : q a ∈ P i := Ideal.Quotient.eq_zero_iff_mem.mp (show uq (q a) = 0 from ha)
    obtain ⟨n, hn⟩ := hnil (q a * e i) fun J hJ => by
      obtain ⟨j, rfl⟩ := hcover J hJ
      by_cases hj : i = j
      · subst hj
        exact (P i).mul_mem_right _ hap
      · exact (P j).mul_mem_left _ (heP i j hj)
    have hne : (q a * e i) ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
    have hcomm : Commute (q a) (e i) := (idem_comm hdB (he.idem i) _).symm
    rw [hcomm.mul_pow, (he.idem i).pow_succ_eq] at hne
    refine ⟨n + 1, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem_pointAnn, hcoord, map_pow]
    exact hne
  refine ⟨Set.range (fun i : Fin m => ⟨z i, hprimary i⟩), fun a => ?_⟩
  constructor
  · rintro ha _ ⟨i, rfl⟩
    have hq : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (mem_pointAnn.mpr ha)
    exact (hcoord i a).mpr (by rw [hq, zero_mul])
  · intro ha
    have hall (i : Fin m) : q a * e i = 0 := (hcoord i a).mp
      (ha ⟨z i, hprimary i⟩ (Set.mem_range_self i))
    have hzero : q a = 0 := by
      rw [← mul_one (q a), ← he.complete, Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => hall i
    exact mem_pointAnn.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)

end DartLean.DistributiveACCPAnnihilator
