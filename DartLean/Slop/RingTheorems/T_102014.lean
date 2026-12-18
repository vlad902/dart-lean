module

public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.RingProperties.P_24.Def
public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.Regular.StableRange
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Order.OrderIsoNat
public import Mathlib.LinearAlgebra.DFinsupp

@[expose] public section

/-! # `T_102014` — semilocal ∧ Armendariz ∧ left Goldie ⟹ semicommutative

**Statement.** *"ring is semilocal AND ring is Armendariz AND ring is Goldie on the left ===> ring
is semicommutative"* (`T_102014/LOG.yaml`, side codes `0:24 ∧ 0:155 ∧ 2:86 ⟹ 0:32`). The mirror
(right Goldie) is `T_102014_right`.

**Proof.** No published source is known; the proof is this project's own.
Huh–Lee–Smoktunowicz (*Armendariz rings and semicommutative
rings*, Comm. Algebra 30 (2002), Corollary 13) covers only the semiprime Goldie case.
Let `R` be Armendariz, left Goldie (no infinite direct sum of nonzero left ideals, ACC on left
annihilators) and semilocal (`R / J(R)` Artinian). Suppose `ab = 0` but `arb ≠ 0`.
Write `g = (r - X) b ∈ R[X]`, `I = l(b)`.

1. *Divided differences* (`exists_divDiff`). For a monic `p ∈ ℤ[X]` of degree `d ≥ 1` there is
   `D ∈ R[X]` with `D (r - X) = p(r) - p(X)`, `deg D ≤ d - 1` and `D_{d-1} = 1`. (Divide
   `p(X) - p(Y)` by `X - Y` in `ℤ[Y][X]`, then send `Y ↦ r`.)
2. *Nonvanishing* (`exists_mul_inv_ne_zero`). If `u = p(r)` is a unit then `I u⁻¹ b ≠ 0`.
   Otherwise `l(u⁻ᵏ b)` is an ascending chain of left annihilators; where it stops,
   `a u^{n+1} ∈ l(u^{-(n+1)} b) = l(u^{-n} b)`, so `a p(r) b = 0`. Then `(a D) g = 0`, and the
   Armendariz condition at the coefficients `X^{d-1}` and `X⁰` gives `a · r b = 0`.
3. *Independence* (`eq_zero_of_sum_eq_zero`). For pairwise coprime monic `p_i` with
   `u_i = p_i(r)` units, the left ideals `I u_i⁻¹ b` are independent. Given `x_i ∈ I` with
   `∑ x_i u_i⁻¹ b = 0`, the polynomial `F = ∑ x_i u_i⁻¹ D_i ∏_{j ≠ i} p_j(X)` satisfies `F g = 0`.
   The Armendariz condition against the coefficient `-b` of `g` gives
   `∑ (x_i u_i⁻¹ D_i b) ∏_{j≠i} p_j = 0`. A Bézout identity in `ℤ[X]` then makes the central
   monic `p_i(X)` divide `x_i u_i⁻¹ D_i b`, which has smaller degree, so it vanishes. Its
   `X^{d_i-1}` coefficient is `x_i u_i⁻¹ b`.
4. *Semilocal* (`finite_not_isUnit`). The monic integer polynomials `seq n = 1 + X ∏_{i<n} seq i`
   are pairwise coprime. In the Artinian ring `S = R/J`, a nonunit has a nonzero left annihilator,
   and the left annihilators `l(p_n(s))` of pairwise coprime `p_n` are independent. So only
   finitely many `seq n (r̄)` are nonunits. Units lift modulo `J`, so infinitely many `seq n (r)`
   are units, and step 3 gives an infinite independent family of nonzero left ideals.
   This contradicts finite left uniform dimension.

Only finite left uniform dimension and ACC on left annihilators of single elements are used
from the left Goldie hypothesis.
-/

namespace DartLean

namespace ArmendarizGoldie

open Polynomial

/-! ### A pairwise coprime sequence of monic integer polynomials -/

/-- `prodSeq n = ∏_{i<n} seq i`. -/
noncomputable def prodSeq : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => prodSeq n * (1 + X * prodSeq n)

/-- `seq n = 1 + X ∏_{i<n} seq i`, a Euclid-style sequence of pairwise coprime polynomials. -/
noncomputable def seq (n : ℕ) : ℤ[X] := 1 + X * prodSeq n

theorem prodSeq_succ (n : ℕ) : prodSeq (n + 1) = prodSeq n * seq n := rfl

theorem monic_one_add_X_mul {P : ℤ[X]} (hP : P.Monic) :
    (1 + X * P).Monic ∧ 1 ≤ (1 + X * P).natDegree := by
  have hXP : (X * P).Monic := monic_X.mul hP
  have hdeg : (X * P).natDegree = P.natDegree + 1 := natDegree_X_mul hP.ne_zero
  have hlt : (1 : ℤ[X]).natDegree < (X * P).natDegree := by rw [natDegree_one, hdeg]; omega
  refine ⟨hXP.add_of_right ?_, ?_⟩
  · rw [degree_one, degree_eq_natDegree hXP.ne_zero, hdeg]
    exact_mod_cast Nat.succ_pos _
  · rw [natDegree_add_eq_right_of_natDegree_lt hlt, hdeg]; omega

theorem monic_prodSeq (n : ℕ) : (prodSeq n).Monic := by
  induction n with
  | zero => exact monic_one
  | succ n ih => exact ih.mul (monic_one_add_X_mul ih).1

theorem monic_seq (n : ℕ) : (seq n).Monic := (monic_one_add_X_mul (monic_prodSeq n)).1

theorem one_le_natDegree_seq (n : ℕ) : 1 ≤ (seq n).natDegree :=
  (monic_one_add_X_mul (monic_prodSeq n)).2

theorem seq_dvd_prodSeq {i j : ℕ} (h : i < j) : seq i ∣ prodSeq j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_mul_left _ _
  | succ k _ ih => rw [prodSeq_succ]; exact ih.mul_right _

theorem isCoprime_seq_of_lt {i j : ℕ} (h : i < j) : IsCoprime (seq i) (seq j) := by
  obtain ⟨c, hc⟩ := seq_dvd_prodSeq h
  refine ⟨-(X * c), 1, ?_⟩
  change -(X * c) * seq i + 1 * (1 + X * prodSeq j) = 1
  rw [hc]; ring

theorem pairwise_isCoprime_seq : Pairwise fun i j => IsCoprime (seq i) (seq j) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact isCoprime_seq_of_lt h
  · exact (isCoprime_seq_of_lt h).symm

/-! ### Integer polynomials in `R[X]` are central -/

/-- The canonical ring map `ℤ → R`. -/
abbrev ιZ (R : Type*) [Ring R] : ℤ →+* R := Int.castRingHom R

variable {R : Type*} [Ring R]

theorem commute_map_int (p : ℤ[X]) (f : R[X]) : Commute (p.map (ιZ R)) f := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [map_C, eq_intCast, Polynomial.C_eq_intCast]
    exact Int.cast_commute a f
  | add p q hp hq => rw [Polynomial.map_add]; exact hp.add_left hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, Polynomial.map_mul, Polynomial.map_X]
    exact h.mul_left (commute_X f)

theorem aeval_commute (s : R) (p q : ℤ[X]) : aeval s p * aeval s q = aeval s q * aeval s p := by
  rw [← map_mul, mul_comm, map_mul]

/-! ### Divided differences -/

/-- For monic `p ∈ ℤ[X]` of positive degree `d` there is `D ∈ R[X]` with
`D (r - X) = p(r) - p(X)`, `deg D ≤ d - 1` and `D_{d-1} = 1`. -/
theorem exists_divDiff (p : ℤ[X]) (hp : p.Monic) (hd : 1 ≤ p.natDegree) (r : R) :
    ∃ D : R[X], D * (C r - X) = C (aeval r p) - p.map (ιZ R) ∧
      D.natDegree ≤ p.natDegree - 1 ∧ D.coeff (p.natDegree - 1) = 1 := by
  -- Work in the commutative ring `ℤ[Y][X]`, `Y = (X : ℤ[X])`.
  set Q : ℤ[X][X] := p.map C - C p with hQ
  have hroot : IsRoot Q (X : ℤ[X]) := by
    simp [hQ, IsRoot, eval_map, eval₂_C_X]
  set D0 : ℤ[X][X] := Q /ₘ (X - C (X : ℤ[X])) with hD0
  have hmul : (X - C (X : ℤ[X])) * D0 = Q := mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hQdeg : Q.natDegree = p.natDegree := by
    rw [hQ, natDegree_sub_C, natDegree_map_eq_of_injective (C_injective) p]
  have hQmonic : Q.Monic := by
    refine (hp.map C).sub_of_left ?_
    refine lt_of_le_of_lt degree_C_le ?_
    rw [degree_map_eq_of_injective C_injective, degree_eq_natDegree hp.ne_zero]
    exact_mod_cast hd
  have hD0deg : D0.natDegree = p.natDegree - 1 := by
    rw [hD0, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C, hQdeg]
  have hD0lc : D0.leadingCoeff = 1 := by
    have := congrArg leadingCoeff hmul
    rwa [leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul, hQmonic.leadingCoeff] at this
  -- Specialize `Y ↦ r`.
  let ψ : ℤ[X] →+* R := (aeval r).toRingHom
  have hψC : ψ.comp C = ιZ R := RingHom.ext_int _ _
  refine ⟨D0.map ψ, ?_, ?_, ?_⟩
  · have h1 : (D0 * (X - C (X : ℤ[X]))).map ψ = Q.map ψ := by rw [mul_comm, hmul]
    rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, hQ, Polynomial.map_sub,
      Polynomial.map_map, hψC, map_C] at h1
    have hψX : ψ X = r := by simp [ψ]
    have hψp : ψ p = aeval r p := rfl
    rw [hψX, hψp] at h1
    rw [show C r - X = -(X - C r) by abel, mul_neg, h1, neg_sub]
  · exact (natDegree_map_le).trans hD0deg.le
  · rw [coeff_map, ← hD0deg]
    change ψ D0.leadingCoeff = 1
    rw [hD0lc, map_one]

/-! ### The Armendariz consequences -/

/-- The Armendariz condition (`P_155`). -/
abbrev Armendariz (R : Type*) [Ring R] : Prop :=
  ∀ f g : R[X], f * g = 0 → ∀ i j : ℕ, f.coeff i * g.coeff j = 0

/-- In an Armendariz ring, `xb = 0` and `x p(r) b = 0` (`p` monic of positive degree) give
`xrb = 0`. -/
theorem mul_mul_eq_zero_of_aeval (h155 : Armendariz R) {p : ℤ[X]} (hp : p.Monic)
    (hd : 1 ≤ p.natDegree) {x r b : R} (hxb : x * b = 0) (hpb : x * aeval r p * b = 0) :
    x * r * b = 0 := by
  obtain ⟨D, hD, -, hc⟩ := exists_divDiff p hp hd r
  have hcomm := (commute_map_int p (C x)).eq
  have hfg : (C x * D) * ((C r - X) * C b) = 0 := by
    calc (C x * D) * ((C r - X) * C b) = C x * (D * (C r - X)) * C b := by noncomm_ring
      _ = C (x * aeval r p * b) - p.map (ιZ R) * C (x * b) := by
        rw [hD, mul_sub, sub_mul, ← hcomm, C_mul, C_mul, C_mul]; noncomm_ring
      _ = 0 := by rw [hpb, hxb, C_0, mul_zero, sub_zero]
  have := h155 _ _ hfg (p.natDegree - 1) 0
  simpa [coeff_C_mul, coeff_mul_C, hc, mul_assoc] using this

/-- With ACC on left annihilators, if `ab = 0 ≠ arb` and `u = p(r)` is a unit
(`p` monic of positive degree) then some `x ∈ l(b)` has `x u⁻¹ b ≠ 0`. -/
theorem exists_mul_inv_ne_zero (h155 : Armendariz R)
    (hacc : WellFoundedGT {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X})
    {p : ℤ[X]} (hp : p.Monic) (hd : 1 ≤ p.natDegree) {a r b : R} (hab : a * b = 0)
    (harb : a * r * b ≠ 0) (u : Rˣ) (hu : (u : R) = aeval r p) :
    ∃ x, x * b = 0 ∧ x * ((u⁻¹ : Rˣ) * b) ≠ 0 := by
  by_contra! hall
  apply harb
  refine mul_mul_eq_zero_of_aeval h155 hp hd hab ?_
  rw [← hu]
  let c : ℕ →o {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X} :=
    ⟨fun k => ⟨leftAnnihilator {((u⁻¹ ^ k : Rˣ) : R) * b}, _, rfl⟩,
      monotone_nat_of_le_succ fun k y hy => by
        simp only [mem_leftAnnihilator_singleton] at hy ⊢
        have := hall (y * ((u⁻¹ ^ k : Rˣ) : R)) (by rw [mul_assoc]; exact hy)
        rw [pow_succ, Units.val_mul]
        simpa [mul_assoc] using this⟩
  obtain ⟨n, hn⟩ := (wellFoundedGT_iff_monotone_chain_condition.mp hacc) c
  have heq := congrArg Subtype.val (hn (n + 1) (Nat.le_succ n))
  have hmem : a * ((u ^ (n + 1) : Rˣ) : R) ∈ (c (n + 1)).val := by
    change a * _ ∈ leftAnnihilator _
    rw [mem_leftAnnihilator_singleton, mul_assoc, ← mul_assoc _ _ b, ← Units.val_mul,
      inv_pow, mul_inv_cancel, Units.val_one, one_mul, hab]
  rw [← heq] at hmem
  change a * _ ∈ leftAnnihilator _ at hmem
  rw [mem_leftAnnihilator_singleton, mul_assoc, ← mul_assoc _ _ b, ← Units.val_mul,
    inv_pow, pow_succ', mul_inv_cancel_right] at hmem
  rwa [mul_assoc]

/-- In an Armendariz ring, for pairwise coprime monic `q_i` of positive degree
with `u_i = q_i(r)` units and `x_i b = 0`, a vanishing sum `∑ x_i u_i⁻¹ b = 0` has vanishing
terms. -/
theorem eq_zero_of_sum_eq_zero [Nontrivial R] (h155 : Armendariz R) {r b : R} (s : Finset ℕ)
    (q : ℕ → ℤ[X]) (hq : ∀ i, (q i).Monic) (hd : ∀ i, 1 ≤ (q i).natDegree)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (q i) (q j))
    (u : ℕ → Rˣ) (hu : ∀ i, (u i : R) = aeval r (q i)) (x : ℕ → R) (hx : ∀ i ∈ s, x i * b = 0)
    (hsum : ∑ i ∈ s, x i * ((u i)⁻¹ : Rˣ) * b = 0) :
    ∀ i ∈ s, x i * ((u i)⁻¹ : Rˣ) * b = 0 := by
  classical
  choose D hD hDdeg hDc using fun i => exists_divDiff (q i) (hq i) (hd i) r
  -- `P i = ∏_{j ∈ s, j ≠ i} q_j(X)`.
  set Pz : ℕ → ℤ[X] := fun i => ∏ j ∈ s.erase i, q j with hPz
  set xu : ℕ → R := fun i => x i * ((u i)⁻¹ : Rˣ) with hxu
  clear_value xu Pz
  have hterm : ∀ i ∈ s, C (xu i) * D i * (Pz i).map (ιZ R) * ((C r - X) * C b)
      = -((∏ j ∈ s, q j).map (ιZ R) * C (xu i * b)) := by
    intro i hi
    have hcP := (commute_map_int (Pz i) ((C r - X) * C b)).eq
    have hcq := (commute_map_int (q i) (C (xu i))).eq
    have hcPy := (commute_map_int (Pz i) (C (xu i * b))).eq
    have hxub : xu i * aeval r (q i) * b = 0 := by
      rw [hxu, ← hu, mul_assoc (x i), Units.inv_mul, mul_one, hx i hi]
    calc C (xu i) * D i * (Pz i).map (ιZ R) * ((C r - X) * C b)
        = C (xu i) * (D i * (C r - X)) * C b * (Pz i).map (ιZ R) := by
          rw [mul_assoc _ ((Pz i).map (ιZ R)), hcP]; noncomm_ring
      _ = (C (xu i) * C (aeval r (q i)) * C b - C (xu i) * (q i).map (ιZ R) * C b) *
            (Pz i).map (ιZ R) := by
          rw [hD]; noncomm_ring
      _ = (C (xu i * aeval r (q i) * b) - (q i).map (ιZ R) * C (xu i * b)) *
            (Pz i).map (ιZ R) := by
          rw [← hcq, C_mul, C_mul, C_mul]; noncomm_ring
      _ = -((q i).map (ιZ R) * (Pz i).map (ιZ R) * C (xu i * b)) := by
          rw [hxub, C_0, zero_sub, neg_mul, mul_assoc, ← hcPy, ← mul_assoc]
      _ = -((∏ j ∈ s, q j).map (ιZ R) * C (xu i * b)) := by
          rw [← Polynomial.map_mul, hPz, Finset.mul_prod_erase s q hi]
  have hsum' : ∑ i ∈ s, xu i * b = 0 := by simpa [hxu] using hsum
  set F : R[X] := ∑ i ∈ s, C (xu i) * D i * (Pz i).map (ιZ R) with hF
  have hFg : F * ((C r - X) * C b) = 0 := by
    rw [hF, Finset.sum_mul, Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← map_sum C, hsum', C_0, mul_zero, neg_zero]
  -- Armendariz against the coefficient `-b` of `g`.
  have hFb : F * C b = 0 := by
    ext k
    have := h155 _ _ hFg k 1
    simpa [coeff_mul_C] using this
  set H : ℕ → R[X] := fun i => C (xu i) * D i * C b with hH
  have hsumH : ∑ i ∈ s, H i * (Pz i).map (ιZ R) = 0 := by
    rw [← hFb, hF, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hH, mul_assoc _ ((Pz i).map (ιZ R)), (commute_map_int (Pz i) (C b)).eq, ← mul_assoc]
  intro i hi
  -- `q_i(X)` divides `H i`.
  have hcop' : IsCoprime (q i) (Pz i) := by
    rw [hPz]
    exact IsCoprime.prod_right fun j hj =>
      hcop i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  obtain ⟨α, β, hαβ⟩ := hcop'
  have hαβ' : α.map (ιZ R) * (q i).map (ιZ R) + β.map (ιZ R) * (Pz i).map (ιZ R) = 1 := by
    rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hαβ, Polynomial.map_one]
  -- elements divisible by the central `q_i(X)`
  have hdvd_left : ∀ (c t : R[X]), (q i).map (ιZ R) ∣ t → (q i).map (ιZ R) ∣ c * t := by
    rintro c t ⟨e, rfl⟩
    exact ⟨c * e, by rw [← mul_assoc, ← (commute_map_int (q i) c).eq, mul_assoc]⟩
  have hHPi : H i * (Pz i).map (ιZ R) = -∑ j ∈ s.erase i, H j * (Pz j).map (ιZ R) := by
    rw [← Finset.add_sum_erase s _ hi] at hsumH
    exact eq_neg_of_add_eq_zero_left hsumH
  have hdiv : (q i).map (ιZ R) ∣ H i := by
    have e1 : H i = (q i).map (ιZ R) * (H i * α.map (ιZ R)) +
        β.map (ιZ R) * (H i * (Pz i).map (ιZ R)) := by
      calc H i = H i * (α.map (ιZ R) * (q i).map (ιZ R) + β.map (ιZ R) * (Pz i).map (ιZ R)) := by
            rw [hαβ', mul_one]
        _ = H i * α.map (ιZ R) * (q i).map (ιZ R) + H i * β.map (ιZ R) * (Pz i).map (ιZ R) := by
            noncomm_ring
        _ = _ := by
            rw [← (commute_map_int (q i) (H i * _)).eq, ← (commute_map_int β (H i)).eq,
              mul_assoc (β.map (ιZ R))]
    rw [e1]
    refine dvd_add (dvd_mul_right _ _) (hdvd_left _ _ ?_)
    rw [hHPi]
    refine (Dvd.dvd.neg_right ?_)
    refine Finset.dvd_sum fun j hj => ?_
    have hij : i ∈ s.erase j :=
      Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm, hi⟩
    have : (Pz j).map (ιZ R) = (q i).map (ιZ R) * (∏ k ∈ (s.erase j).erase i, q k).map (ιZ R) := by
      rw [← Polynomial.map_mul, hPz, Finset.mul_prod_erase _ q hij]
    rw [this, ← mul_assoc]
    exact (hdvd_left _ _ (dvd_refl _)).mul_right _
  obtain ⟨e, he⟩ := hdiv
  have hdi : ((q i).map (ιZ R)).natDegree = (q i).natDegree := (hq i).natDegree_map (ιZ R)
  have hHdeg : (H i).natDegree ≤ (q i).natDegree - 1 :=
    ((natDegree_mul_C_le _ _).trans (natDegree_C_mul_le _ _)).trans (hDdeg i)
  have hH0 : H i = 0 := by
    by_contra hne
    have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; exact hne he
    have := ((hq i).map (ιZ R)).natDegree_mul' he0
    rw [← he, hdi] at this
    have := hd i
    omega
  have := congrArg (fun p : R[X] => p.coeff ((q i).natDegree - 1)) hH0
  simpa [hH, coeff_C_mul, coeff_mul_C, hDc, hxu, mul_assoc] using this

/-! ### The semilocal input -/

/-- In a left Artinian ring an element with zero left annihilator is a unit. -/
theorem isUnit_of_leftAnnihilator_trivial {S : Type*} [Ring S] [IsArtinianRing S] {x : S}
    (h : ∀ z, z * x = 0 → z = 0) : IsUnit x := by
  have hinj : Function.Injective (LinearMap.toSpanSingleton S S x) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact h z (by simpa using hz)
  obtain ⟨y, hy⟩ := IsArtinian.surjective_of_injective_endomorphism _ hinj 1
  simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hy
  have hinj' : Function.Injective (LinearMap.toSpanSingleton S S y) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hz
    rw [← mul_one z, ← hy, ← mul_assoc, hz, zero_mul]
  obtain ⟨w, hw⟩ := IsArtinian.surjective_of_injective_endomorphism _ hinj' 1
  simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hw
  have hwx : w = x := by rw [← mul_one w, ← hy, ← mul_assoc, hw, one_mul]
  exact ⟨⟨x, y, by rw [← hwx]; exact hw, hy⟩, rfl⟩

/-- In a left Artinian ring, at most finitely many values `q_n(s)` of pairwise coprime integer
polynomials are nonunits. -/
theorem finite_not_isUnit {S : Type*} [Ring S] [IsArtinianRing S] (s : S) (q : ℕ → ℤ[X])
    (hcop : Pairwise fun i j => IsCoprime (q i) (q j)) :
    {n | ¬ IsUnit (aeval s (q n))}.Finite := by
  classical
  let K : ℕ → Submodule S S := fun n => leftAnnihilator {aeval s (q n)}
  have hind : iSupIndep K := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro t v hv hsum i hi
    simp only [K, mem_leftAnnihilator_singleton] at hv
    obtain ⟨α, β, hαβ⟩ : IsCoprime (q i) (∏ j ∈ t.erase i, q j) :=
      IsCoprime.prod_right fun j hj => hcop (Finset.ne_of_mem_erase hj).symm
    set E := aeval s (∏ j ∈ t.erase i, q j) with hE
    have hEj : ∀ j ∈ t.erase i, v j * E = 0 := by
      intro j hj
      rw [hE, ← Finset.mul_prod_erase _ _ hj, map_mul, ← mul_assoc,
        hv j (Finset.mem_of_mem_erase hj), zero_mul]
    have hvi : v i * E = 0 := by
      have := congrArg (· * E) hsum
      simp only [Finset.sum_mul, zero_mul] at this
      rwa [← Finset.add_sum_erase _ _ hi, Finset.sum_eq_zero hEj, add_zero] at this
    have h1 := congrArg (aeval s) hαβ
    rw [map_add, map_mul, map_mul, map_one] at h1
    calc v i = v i * (aeval s α * aeval s (q i) + aeval s β * E) := by rw [h1, mul_one]
      _ = v i * aeval s (q i) * aeval s α + v i * E * aeval s β := by
          rw [mul_add, aeval_commute, hE, aeval_commute s β, ← mul_assoc, ← mul_assoc]
      _ = 0 := by rw [hv i hi, hvi, zero_mul, zero_mul, add_zero]
  refine (WellFoundedLT.finite_ne_bot_of_iSupIndep hind).subset fun n hn => ?_
  intro hK
  apply hn
  refine isUnit_of_leftAnnihilator_trivial fun z hz => ?_
  have : z ∈ K n := by simp only [K, mem_leftAnnihilator_singleton]; exact hz
  rw [hK] at this
  exact (Submodule.mem_bot S).mp this

end ArmendarizGoldie

open ArmendarizGoldie Polynomial

universe u

variable {R : Type u} [Ring R]

/-- **T_102014** (matching `T_102014/LOG.yaml`, side codes `0:155 ∧ 2:86 ∧ 0:24 ⟹ 0:32`):
*an Armendariz, left Goldie, semilocal ring is semicommutative.* -/
@[dart_ring_theorem]
theorem T_102014 : P_155 R ∧ P_86.left R ∧ P_24 R → P_32 R := by
  rintro ⟨h155, ⟨h85, hacc⟩, h24⟩ a b hab r
  by_contra harb
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact harb (Subsingleton.elim _ _)
  have h24' : IsArtinianRing (R ⧸ Ring.jacobson R) := h24
  have hfin := finite_not_isUnit (Ideal.Quotient.mk (Ring.jacobson R) r) seq pairwise_isCoprime_seq
  have hinf : {n | IsUnit (aeval r (seq n))}.Infinite := by
    refine hfin.infinite_compl.mono fun n hn => ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hn
    refine isUnit_of_isUnit_quotient_jacobson R ?_
    have h : aeval (Ideal.Quotient.mk (Ring.jacobson R) r) (seq n) =
        Ideal.Quotient.mk (Ring.jacobson R) (aeval r (seq n)) :=
      aeval_algHom_apply (Ideal.Quotient.mk (Ring.jacobson R)).toIntAlgHom r (seq n)
    rw [← h]
    exact hn
  set e := hinf.natEmbedding with he
  have hU : ∀ k, IsUnit (aeval r (seq (e k : ℕ))) := fun k => (e k).property
  set u : ℕ → Rˣ := fun k => (hU k).unit with hu
  have hu' : ∀ k, (u k : R) = aeval r (seq (e k : ℕ)) := fun k => (hU k).unit_spec
  set L : ℕ → Submodule R R := fun k =>
    Submodule.map (LinearMap.toSpanSingleton R R (((u k)⁻¹ : Rˣ) * b)) (leftAnnihilator {b})
    with hL
  apply h85
  refine ⟨L, fun k hk => ?_, ?_⟩
  · obtain ⟨z, hz, hz'⟩ := exists_mul_inv_ne_zero h155 hacc (monic_seq _)
      (one_le_natDegree_seq _) hab harb (u k) (hu' k)
    have hmem : z * (((u k)⁻¹ : Rˣ) * b) ∈ L k :=
      ⟨z, by simpa using hz, by simp⟩
    rw [hk] at hmem
    exact hz' ((Submodule.mem_bot R).mp hmem)
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro t v hv hsum
    choose! x hx hxv using fun i (hi : i ∈ t) => Submodule.mem_map.mp (hv i hi)
    simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul,
      mem_leftAnnihilator_singleton] at hx hxv
    have hinj : Function.Injective fun k => (e k : ℕ) :=
      Subtype.val_injective.comp e.injective
    have key := eq_zero_of_sum_eq_zero h155 t (fun k => seq (e k : ℕ))
      (fun _ => monic_seq _) (fun _ => one_le_natDegree_seq _)
      (fun i _ j _ hij => pairwise_isCoprime_seq (hinj.ne hij)) u hu' x hx
      (by rw [← hsum]; exact Finset.sum_congr rfl fun i hi => by rw [← hxv i hi, mul_assoc])
    intro i hi
    rw [← hxv i hi, ← mul_assoc]
    exact key i hi

/-- **T_102014, right-handed mirror**: an Armendariz, right Goldie, semilocal ring is
semicommutative. -/
theorem T_102014_right : P_155 R ∧ P_86.right R ∧ P_24 R → P_32 R := by
  rintro ⟨h155, h86, h24⟩
  have := T_102014 (R := Rᵐᵒᵖ)
    ⟨(SymmetricRingProperty.symmetric_iff R P_155).mp h155, h86,
      (SymmetricRingProperty.symmetric_iff R P_24).mp h24⟩
  exact (SymmetricRingProperty.symmetric_iff R P_32).mpr this

end DartLean
