module

public import Mathlib.Algebra.Ring.GeomSum

public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.Injectivity.Essential
public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.Socle.VRingAnnihilatorSplit

@[expose] public section

/-! # `T_101950` — Armendariz rings with ACC on right annihilators and finite left uniform
dimension are semicommutative

**Statement.** *"ring is Armendariz AND ring is ACC annihilator on the right AND ring has finite
uniform dimension on the left ===> ring is semicommutative"* (`T_101950/LOG.yaml`, side codes
`0:155 ∧ 3:89 ∧ 2:85 ⟹ 0:32`).  The mirror image (side codes `0:155 ∧ 2:89 ∧ 3:85 ⟹ 0:32`) is
obtained by passing to the opposite ring.

**Proof.**  No published source is known; the proof is this project's own.  Suppose `ab = 0` but
`arb ≠ 0`, and put `zᵢ = a rⁱ b` (`z₀ = 0`).

1. *Downward annihilators.*  For `i ≥ 1`, `zᵢ ≠ 0`, and `t zᵢ = 0 ⟹ t z_{i-1} = 0`.  More
   generally, a relation `∑_{i=1}^n cᵢ zᵢ = 0` implies `∑_{i>k} cᵢ z_{i-k} = 0` for `k < n`.
   This is the coefficient form of the down-shift endomorphism `z_{i+1} ↦ zᵢ`, `z₁ ↦ 0`:
   with `g = (1 - C r * X) C b` and `f_i = C a * ∑_{j<i}(C r * X)^j`, telescoping gives
   `f_i g = -C(z_i) X^i`; applying Armendariz to
   `P = ∑ c_i X^{n-i} f_i`, whose product with `g` vanishes, reads off the shifted relation from
   the degree-`n-k-1` coefficient times the degree-1 coefficient `-r b`.
2. *Stabilization.*  The left annihilators `l(zᵢ)` descend.  DCC on left annihilators (equivalent
   to ACC on right annihilators, `T_120`) gives `N ≥ 1` with `l(zₙ) = l(z_N)` for all `n ≥ N`.
3. *Independent ideals.*  If `m ≥ j + N`, then `R z_m ∩ ∑_{i≤j} R zᵢ = 0`: writing
   `t z_m = ∑_{i≤j} cᵢ zᵢ` and shifting by `j` gives `t z_{m-j} = 0`, so `t ∈ l(z_{m-j}) = l(z_m)`
   and therefore `t z_m = 0`.
4. Taking `m₀ = 1`, `m_{k+1} = m_k + N`, the nonzero left ideals `R z_{m_k}` are independent,
   contradicting finite left uniform dimension.

The only Armendariz input is the coefficient identity in step 1. -/

namespace DartLean

open Polynomial

variable {R : Type*} [Ring R]

/-- `(C r * X)^i = C (r^i) * X^i` in a possibly noncommutative polynomial ring. -/
private theorem pow_C_mul_X (r : R) (i : ℕ) :
    (C r * X : R[X]) ^ i = C (r ^ i) * X ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ih]
    calc
      (C (r ^ i) * X ^ i) * (C r * X)
          = C (r ^ i) * (X ^ i * C r) * X := by noncomm_ring
      _ = C (r ^ i) * (C r * X ^ i) * X := by rw [X_pow_mul_C]
      _ = (C (r ^ i) * C r) * (X ^ i * X) := by noncomm_ring
      _ = C (r ^ i) * C r * X ^ (i + 1) := by rw [← pow_succ]
      _ = C (r ^ i * r) * X ^ (i + 1) := by rw [← C_mul]
      _ = C (r ^ (i + 1)) * X ^ (i + 1) := by simp only [pow_succ]

/-- Telescoping identity for the down-shift polynomial. -/
private theorem telescoping (a b r : R) (hab : a * b = 0) (i : ℕ) :
    C a * (∑ t ∈ Finset.range i, (C r * X : R[X]) ^ t) * ((1 - C r * X) * C b)
      = -C (a * r ^ i * b) * X ^ i := by
  have hpow : C a * (C r * X : R[X]) ^ i * C b = C (a * r ^ i * b) * X ^ i := by
    rw [pow_C_mul_X, ← mul_assoc, ← C_mul, mul_assoc, (commute_X_pow (C b) i).eq, ← mul_assoc,
      ← C_mul]
  have key : C a * (1 - (C r * X : R[X]) ^ i) * C b
      = C (a * b) - C (a * r ^ i * b) * X ^ i := by
    calc
      C a * (1 - (C r * X : R[X]) ^ i) * C b
          = C a * C b - C a * (C r * X) ^ i * C b := by noncomm_ring
      _ = C (a * b) - C (a * r ^ i * b) * X ^ i := by
            rw [show C a * C b = C (a * b) by rw [← C_mul], hpow]
  calc
    C a * (∑ t ∈ Finset.range i, (C r * X : R[X]) ^ t) * ((1 - C r * X) * C b)
        = C a * (1 - (C r * X : R[X]) ^ i) * C b := by
          simp only [mul_assoc]
          rw [← geom_sum_mul_neg (C r * X : R[X]) i, mul_assoc]
    _ = C (a * b) - C (a * r ^ i * b) * X ^ i := key
    _ = -C (a * r ^ i * b) * X ^ i := by
          simp [hab]

/-- Coefficients of `f_i = C a * ∑_{j<i}(C r * X)^j`: the coefficient of `X^j` is `a r^j` for
`j < i` and `0` otherwise. -/
private theorem coeff_f (a r : R) (i j : ℕ) :
    (C a * (∑ t ∈ Finset.range i, (C r * X : R[X]) ^ t)).coeff j =
      if j < i then a * r ^ j else 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, mul_add, coeff_add, ih]
    have hpow : C a * (C r * X : R[X]) ^ i = C (a * r ^ i) * X ^ i := by
      rw [pow_C_mul_X, ← mul_assoc, ← C_mul]
    rw [hpow, coeff_C_mul, coeff_X_pow]
    by_cases hij : j < i
    · have hji : j ≠ i := ne_of_lt hij
      have hlt : j < i + 1 := Nat.lt_succ_of_lt hij
      simp [hij, hji, hlt]
    · by_cases hje : j = i
      · subst j
        simp
      · have hlt : ¬ j < i + 1 := by omega
        simp [hij, hje, hlt]

/-- **The coefficient shift lemma.**  If `∑_{i=1}^n cᵢ zᵢ = 0`, then for every `k ≤ n`,
`∑_{i=k+1}^n cᵢ z_{i-k} = 0` (with `zᵢ = a rⁱ b`). -/
private theorem shift_relation (h155 : P_155 R) {a b r : R} (hab : a * b = 0)
    (n k : ℕ) (c : ℕ → R) (hk : k ≤ n)
    (hsum : ∑ i ∈ Finset.Icc 1 n, c i * (a * r ^ i * b) = 0) :
    ∑ i ∈ Finset.Icc (k + 1) n, c i * (a * r ^ (i - k) * b) = 0 := by
  classical
  by_cases hkn : k = n
  · subst k
    simp
  have hklt : k < n := lt_of_le_of_ne hk hkn
  let A : R[X] := C r * X
  let f : ℕ → R[X] := fun i => C a * (∑ t ∈ Finset.range i, A ^ t)
  let g : R[X] := (1 - A) * C b
  let P : R[X] := ∑ i ∈ Finset.Icc 1 n, C (c i) * X ^ (n - i) * f i
  have hfg_term : ∀ i ∈ Finset.Icc 1 n,
      (C (c i) * X ^ (n - i) * f i) * g = -C (c i * (a * r ^ i * b)) * X ^ n := by
    intro i _
    have h := telescoping a b r hab i
    change C a * (∑ t ∈ Finset.range i, A ^ t) * g = -C (a * r ^ i * b) * X ^ i at h
    have hX : X ^ (n - i) * C (a * r ^ i * b) = C (a * r ^ i * b) * X ^ (n - i) := by
      rw [X_pow_mul_C]
    calc
      (C (c i) * X ^ (n - i) * f i) * g
          = C (c i) * X ^ (n - i) * (f i * g) := by rw [mul_assoc]
      _ = C (c i) * X ^ (n - i) * (-C (a * r ^ i * b) * X ^ i) := by rw [h]
      _ = -(C (c i) * (X ^ (n - i) * C (a * r ^ i * b)) * X ^ i) := by noncomm_ring
      _ = -(C (c i) * (C (a * r ^ i * b) * X ^ (n - i)) * X ^ i) := by rw [hX]
      _ = -C (c i * (a * r ^ i * b)) * X ^ n := by
            have hni : n - i + i = n := Nat.sub_add_cancel (Finset.mem_Icc.mp ‹_›).2
            rw [← mul_assoc, ← mul_assoc, ← C_mul, mul_assoc, ← pow_add, hni]
            simp [mul_assoc]
  have hfg : P * g = 0 := by
    calc
      P * g = ∑ i ∈ Finset.Icc 1 n, (C (c i) * X ^ (n - i) * f i) * g := by
        dsimp [P]
        rw [Finset.sum_mul]
      _ = ∑ i ∈ Finset.Icc 1 n, -C (c i * (a * r ^ i * b)) * X ^ n :=
        Finset.sum_congr rfl hfg_term
      _ = 0 := by
        rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← map_sum, hsum, map_zero, neg_zero,
          zero_mul]
  -- coefficient extraction
  have hg_coeff1 : g.coeff 1 = -(r * b) := by
    have hmul : (C r * X : R[X]) * C b = C (r * b) * X := by
      calc
        (C r * X) * C b = C r * (X * C b) := by rw [mul_assoc]
        _ = C r * (C b * X) := by rw [X_mul_C]
        _ = (C r * C b) * X := by rw [← mul_assoc]
        _ = C (r * b) * X := by rw [← C_mul]
    have hge : g = C b - C (r * b) * X := by
      dsimp [g, A]
      rw [sub_mul, one_mul, hmul]
    rw [hge]
    simp
  have hcoeff : ∀ m : ℕ, P.coeff m * (r * b) = 0 := by
    intro m
    have h := h155 P g hfg m 1
    rw [hg_coeff1] at h
    simpa [mul_neg, neg_eq_zero] using h
  -- compute the coefficient at m = n - k - 1
  set m : ℕ := n - k - 1 with hm
  have hm_eq : n - (k + 1) = m := by omega
  have hPcoeff : P.coeff m =
      ∑ i ∈ Finset.Icc (k + 1) n, c i * (a * r ^ (i - k - 1)) := by
    dsimp [P]
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.Icc 1 n,
        (C (c i) * X ^ (n - i) * f i).coeff m =
          if k + 1 ≤ i then c i * (a * r ^ (i - k - 1)) else 0 := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      dsimp [f, A]
      by_cases hki : k + 1 ≤ i
      · have hle : n - i ≤ m := by omega
        have hgeom : m - (n - i) = i - k - 1 := by omega
        have hlt' : i - k - 1 < i := by omega
        simp only [hle, ↓reduceIte, hki, coeff_f, hgeom, hlt']
      · have hle : ¬ n - i ≤ m := by omega
        simp only [hle, ↓reduceIte, hki, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    have hsubset : Finset.Icc (k + 1) n ⊆ Finset.Icc 1 n := by
      intro i hi
      simp only [Finset.mem_Icc] at hi ⊢
      omega
    rw [← Finset.sum_subset hsubset]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_Icc] at hi
      simp only [show k + 1 ≤ i by omega, ↓reduceIte]
    · intro i hi hi'
      simp only [Finset.mem_Icc] at hi hi'
      have hnot : ¬ k + 1 ≤ i := by omega
      simp [hnot]
  have hcoeff_m := hcoeff m
  rw [hPcoeff, Finset.sum_mul] at hcoeff_m
  have hrewrite : ∀ i ∈ Finset.Icc (k + 1) n,
      c i * (a * r ^ (i - k - 1)) * (r * b) = c i * (a * r ^ (i - k) * b) := by
    intro i hi
    have hi' : k + 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hpow : r ^ (i - k - 1) * r = r ^ (i - k) := by
      rw [← pow_succ]
      congr 1
      omega
    calc
      c i * (a * r ^ (i - k - 1)) * (r * b)
          = c i * a * (r ^ (i - k - 1) * r) * b := by noncomm_ring
      _ = c i * a * r ^ (i - k) * b := by rw [hpow]
      _ = c i * (a * r ^ (i - k) * b) := by noncomm_ring
  rw [Finset.sum_congr rfl hrewrite] at hcoeff_m
  exact hcoeff_m


/-- **Downward annihilator step.**  In an Armendariz ring with `a b = 0`, if
`t * (a * r ^ n * b) = 0` and `n ≥ 2`, then `t * (a * r ^ (n - 1) * b) = 0`. -/
private theorem shift_step (h155 : P_155 R) {a b r : R} (hab : a * b = 0)
    (n : ℕ) (hn : 2 ≤ n) (t : R) (ht : t * (a * r ^ n * b) = 0) :
    t * (a * r ^ (n - 1) * b) = 0 := by
  classical
  let c : ℕ → R := fun i => if i = n then t else 0
  have hsum : ∑ i ∈ Finset.Icc 1 n, c i * (a * r ^ i * b) = 0 := by
    rw [Finset.sum_eq_single n]
    · simpa [c] using ht
    · intro i _ hne
      simp [c, hne]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
  have h := shift_relation h155 hab n 1 c (by omega) hsum
  rw [Finset.sum_eq_single n] at h
  · simpa [c] using h
  · intro i hi hne
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have hne' : i ≠ n := hne
    simp [c, hne']
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot

/-- In an Armendariz ring, if `a b = 0` and `a r b ≠ 0`, then all `a r ^ n b` (`n ≥ 1`) are
nonzero. -/
private theorem z_ne_zero (h155 : P_155 R) {a b r : R} (hab : a * b = 0)
    (harb : a * r * b ≠ 0) : ∀ n, 1 ≤ n → a * r ^ n * b ≠ 0 := by
  classical
  intro n hn hzn
  let c : ℕ → R := fun i => if i = n then 1 else 0
  have hsum : ∑ i ∈ Finset.Icc 1 n, c i * (a * r ^ i * b) = 0 := by
    rw [Finset.sum_eq_single n]
    · simpa [c] using hzn
    · intro i _ hne
      simp [c, hne]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hnot
  have h := shift_relation h155 hab n (n - 1) c (by omega) hsum
  rw [Finset.sum_eq_single n] at h
  · have hidx : n - (n - 1) = 1 := by omega
    simp [c, hidx, harb] at h
  · intro i _ hne
    have hne' : i ≠ n := hne
    simp [c, hne']
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot

/-- **Key disjointness.**  If the left annihilators of `a r ^ n b` stabilize at `N` and
`N ≤ m - j`, then the principal left ideal generated by `a r ^ m b` meets the span of
`a r ^ i b` (`1 ≤ i ≤ j`) trivially. -/
private theorem disjoint_span_of_stabilize (h155 : P_155 R) {a b r : R} (hab : a * b = 0)
    {N : ℕ} (hN : 1 ≤ N)
    (hstab : ∀ n, N ≤ n →
      ∀ t : R, t * (a * r ^ n * b) = 0 ↔ t * (a * r ^ N * b) = 0)
    {j m : ℕ} (hj : 1 ≤ j) (hjm : N ≤ m - j) :
    Disjoint (Ideal.span {a * r ^ m * b})
      (Submodule.span R ((fun i => a * r ^ i * b) '' (Finset.Icc 1 j : Set ℕ))) := by
  classical
  rw [Submodule.disjoint_def]
  intro x hx hxC
  let z : ℕ → R := fun i => a * r ^ i * b
  change x ∈ Submodule.span R (z '' (Finset.Icc 1 j : Set ℕ)) at hxC
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hx
  change t * z m = x at ht
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun'
    (R := R) (M := R) (x := x) (v := z) (s := Finset.Icc 1 j)).mp hxC
  have hcx : ∑ i ∈ Finset.Icc 1 j, c i * z i = x := by
    simpa [smul_eq_mul] using hc
  let c' : ℕ → R := fun i =>
    if i = m then t else if i ∈ Finset.Icc 1 j then -c i else 0
  have hjm_lt : j < m := by omega
  have hm_pos : 1 ≤ m := by omega
  have hrel : ∑ i ∈ Finset.Icc 1 m, c' i * z i = 0 := by
    have hm_mem : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hm_pos, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hm_mem]
    have hcm : c' m * z m = x := by
      simp [c', ht]
    have hsub : Finset.Icc 1 j ⊆ (Finset.Icc 1 m).erase m := by
      intro i hi
      simp only [Finset.mem_Icc] at hi
      simp only [Finset.mem_erase, Finset.mem_Icc]
      exact ⟨by omega, hi.1, by omega⟩
    have hsum_erase : ∑ i ∈ (Finset.Icc 1 m).erase m, c' i * z i
        = ∑ i ∈ Finset.Icc 1 j, c' i * z i := by
      symm
      refine Finset.sum_subset hsub fun i hi hi' => ?_
      have hmem := Finset.mem_erase.mp hi
      have hneq : i ≠ m := hmem.1
      have hnot : i ∉ Finset.Icc 1 j := hi'
      change (if i = m then t else if i ∈ Finset.Icc 1 j then -c i else 0) * z i = 0
      simp only [hneq, hnot, ↓reduceIte, zero_mul]
    have hsum_j : ∑ i ∈ Finset.Icc 1 j, c' i * z i = -x := by
      have hval : ∀ i ∈ Finset.Icc 1 j, c' i * z i = -(c i * z i) := by
        intro i hi
        have hi' := Finset.mem_Icc.mp hi
        have hne : i ≠ m := by omega
        change (if i = m then t else if i ∈ Finset.Icc 1 j then -c i else 0) * z i
          = -(c i * z i)
        simp only [hne, hi, ↓reduceIte, neg_mul]
      rw [Finset.sum_congr rfl hval, Finset.sum_neg_distrib, hcx]
    rw [hcm, hsum_erase, hsum_j, add_neg_cancel]
  have hshift := shift_relation h155 hab m j c' (by omega) hrel
  have hsum_single : ∑ i ∈ Finset.Icc (j + 1) m, c' i * (a * r ^ (i - j) * b)
      = t * z (m - j) := by
    rw [Finset.sum_eq_single m]
    · simp [c', z]
    · intro i hi hne
      have hi1 : j + 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hnot : i ∉ Finset.Icc 1 j := by
        simp only [Finset.mem_Icc]
        omega
      change (if i = m then t else if i ∈ Finset.Icc 1 j then -c i else 0) *
        (a * r ^ (i - j) * b) = 0
      simp only [hne, hnot, ↓reduceIte, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
  have htz : t * z (m - j) = 0 := by
    rw [← hsum_single]
    exact hshift
  have hmjN : N ≤ m - j := hjm
  have hmN : N ≤ m := le_trans hmjN (Nat.sub_le m j)
  have htzN : t * z N = 0 := (hstab (m - j) hmjN t).mp htz
  have htzm : t * z m = 0 := (hstab m hmN t).mpr htzN
  rw [← ht]
  exact htzm

/-- **T_101950** (matching `T_101950/LOG.yaml`, side codes `0:155 ∧ 3:89 ∧ 2:85 ⟹ 0:32`):
*an Armendariz ring with ACC on right annihilators and finite left uniform dimension is
semicommutative.* -/
@[dart_ring_theorem]
theorem T_101950 {R : Type*} [Ring R] :
    P_155 R ∧ P_89.right R ∧ P_85.left R → P_32 R := by
  rintro ⟨h155, h89, h85⟩
  classical
  intro a b hab r
  by_contra harb
  let z : ℕ → R := fun n => a * r ^ n * b
  have hz1 : z 1 ≠ 0 := by simpa [z] using harb
  have hzne : ∀ n, 1 ≤ n → z n ≠ 0 := by
    intro n hn
    exact z_ne_zero h155 hab harb n hn
  -- L k is the left annihilator of z (k+1).
  let L : ℕ → Set R := fun k => {t : R | t * z (k + 1) = 0}
  have hLann : ∀ k, ∃ X : Set R, L k = {a : R | ∀ x ∈ X, a * x = 0} := by
    intro k
    refine ⟨{z (k + 1)}, ?_⟩
    ext t
    simp [L]
  obtain ⟨A, hA_range, hmin⟩ := VRingAnnihilatorSplit.dcc_exists_min h89 (Set.range L)
    (fun A hA => by
      obtain ⟨k, hk⟩ := hA
      obtain ⟨X, hX⟩ := hLann k
      exact ⟨X, by rw [← hk]; exact hX⟩)
    ⟨L 0, Set.mem_range_self 0⟩
  obtain ⟨k₀, hk₀⟩ := hA_range
  have hLmono : ∀ k, L (k + 1) ⊆ L k := by
    intro k t ht
    have h := shift_step h155 hab (k + 2) (by omega) t (by simpa [L, z] using ht)
    simpa [L, z] using h
  have hL_desc : ∀ k m, k ≤ m → L m ⊆ L k := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact fun _ ht => ht
    | succ m hkm ih => exact fun t ht => ih (hLmono m ht)
  let N : ℕ := k₀ + 1
  have hN : 1 ≤ N := by omega
  have hstab : ∀ n, N ≤ n →
      ∀ t : R, t * (a * r ^ n * b) = 0 ↔ t * (a * r ^ N * b) = 0 := by
    intro n hn t
    have hle : L (n - 1) ⊆ L k₀ := hL_desc k₀ (n - 1) (by omega)
    have hge : L k₀ ⊆ L (n - 1) := by
      have hA : A = L k₀ := hk₀.symm
      have := hmin (L (n - 1)) ⟨n - 1, rfl⟩ (by rw [hA]; exact hle)
      rwa [hA] at this
    have heq : L (n - 1) = L k₀ := le_antisymm hle hge
    have hmem : t ∈ L (n - 1) ↔ t ∈ L k₀ := by rw [heq]
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    have hk0eq : k₀ + 1 = N := rfl
    simpa [L, z, hn1, hk0eq] using hmem
  -- m k = 1 + kN, built recursively.
  let m : ℕ → ℕ := fun k => Nat.rec 1 (fun _ prev => prev + N) k
  have hm0 : m 0 = 1 := rfl
  have hmsucc : ∀ k, m (k + 1) = m k + N := fun k => rfl
  have hmpos : ∀ k, 1 ≤ m k := by
    intro k
    induction k with
    | zero => simp [m]
    | succ k ih => rw [hmsucc]; omega
  have hmmono : Monotone m :=
    monotone_nat_of_le_succ fun k => by rw [hmsucc]; exact Nat.le_add_right _ _
  let K : ℕ → Ideal R := fun k => Ideal.span {z (m k)}
  have hKne : ∀ k, K k ≠ ⊥ := by
    intro k hk
    have hmem : z (m k) ∈ K k := by
      change z (m k) ∈ Ideal.span {z (m k)}
      exact Ideal.mem_span_singleton_self _
    rw [hk] at hmem
    have hz0 : z (m k) = 0 := by simpa using hmem
    exact hzne (m k) (hmpos k) hz0
  apply h85
  refine ⟨K, hKne, ?_⟩
  refine iSupIndep_nat_of_disjoint_sup_range K fun k => ?_
  cases k with
  | zero =>
    rw [Finset.range_zero, Finset.sup_empty]
    exact disjoint_bot_right
  | succ n =>
    let Cj : Submodule R R :=
      Submodule.span R ((fun i => a * r ^ i * b) '' (Finset.Icc 1 (m n) : Set ℕ))
    have hdiff : m (n + 1) - m n = N := by
      rw [hmsucc]
      omega
    have hdisj : Disjoint (Ideal.span {a * r ^ m (n + 1) * b}) Cj :=
      disjoint_span_of_stabilize h155 hab hN hstab (hmpos n) (by rw [hdiff])
    have hsup_le : (Finset.range (n + 1)).sup K ≤ Cj := by
      refine Finset.sup_le fun i hi => ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hmi : m i ≤ m n := hmmono hin
      have hmem : z (m i) ∈ Cj := by
        refine Submodule.subset_span ?_
        exact ⟨m i, Finset.mem_Icc.mpr ⟨hmpos i, hmi⟩, rfl⟩
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
    have hKeq : K (n + 1) = Ideal.span {a * r ^ m (n + 1) * b} := rfl
    rw [hKeq]
    exact hdisj.mono_right hsup_le

end DartLean
