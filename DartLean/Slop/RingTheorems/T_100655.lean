module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_143.Def
public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.RingProperties.P_21.Def


@[expose] public section

universe u

open Finset

namespace DartLean

/-! # `T_100655` — complete local ∧ left T-nilpotent radical ⟹ nilpotent radical

**Proof** (`CompleteTNilpotent.isNilpotent`, for any ideal `I` of a commutative ring that is
`I`-adically complete and "T-nilpotent": every sequence in `I` has a vanishing initial product).
Uncited.  It is the Baire
category argument on `I^ℕ`, with the Baire theorem unrolled into a nested-balls construction.

* *Balls.*  A ball is `(N, K, h)`: the sequences `g` in `I` with `g k - h k ∈ I^N` for `k < K`.
* *If some ball lies in `{g : g₀ ⋯ g_K = 0}`, then `I` is nilpotent*
  (`isNilpotent_of_ball`).  Replace the constraint `g k ∈ h k + I^N` by `g k ∈ I^N` one
  coordinate at a time: `g_j Q = (h_j + g_j) Q - h_j Q`.  Then every product of `K` elements of
  `I^N` and one of `I` vanishes, so `I^(N K + 1) = 0`.
* *Shrinking* (`exists_ball`).  If `I` is not nilpotent, every ball contains `g` with
  `p = g₀ ⋯ g_K ≠ 0`; by separatedness `p ∉ I^L` for some `L`, and the smaller ball
  `(max N L + 1, K + 1, g)` misses `{g₀ ⋯ g_K = 0}` (products are constant mod `I^L` on it).
* *Limit.*  Iterating gives nested balls `(Nᵢ, i, hᵢ)` with `Nᵢ > i`; each coordinate
  `k ↦ hᵢ k` is `I`-adically Cauchy, so by completeness it has a limit `g k ∈ I`.  `g` lies in
  every ball, so no initial product of `g` vanishes, contradicting T-nilpotence.

`P_143` is commutative-only, so `commutative` is listed and the side of T-nilpotence is
immaterial.
-/

namespace CompleteTNilpotent

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- Products of `i` elements of `J`, premultiplied by `c`, vanish ⟹ `c J^i = 0`. -/
theorem mul_eq_zero_of_pow (J : Ideal R) :
    ∀ (i : ℕ) (c : R), (∀ g : ℕ → R, (∀ k < i, g k ∈ J) → c * ∏ k ∈ range i, g k = 0) →
      ∀ x ∈ J ^ i, c * x = 0 := by
  intro i
  induction i with
  | zero =>
    intro c hc x _
    have := hc (fun _ => 0) (fun k hk => absurd hk (Nat.not_lt_zero k))
    simp only [range_zero, prod_empty, mul_one] at this
    simp [this]
  | succ i ih =>
    intro c hc x hx
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [← mul_assoc]
      refine ih (c * a) (fun g hg => ?_) b hb
      have := hc (fun k => if k = 0 then a else g (k - 1)) (fun k hk => by
        rcases k with _ | k
        · simpa using ha
        · simpa using hg k (by omega))
      rw [prod_range_succ'] at this
      simp only [↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel] at this
      rw [← this]; ring
    · rw [mul_add, hx, hy, add_zero]

/-- **The core.**  If a whole ball `(N, K, h)` (with `N ≥ 1`, `h` in `I`) consists of sequences
with `g₀ ⋯ g_K = 0`, then `I` is nilpotent. -/
theorem isNilpotent_of_ball {N K : ℕ} (hN : 1 ≤ N) {h : ℕ → R} (hh : ∀ k, h k ∈ I)
    (H : ∀ g : ℕ → R, (∀ k, g k ∈ I) → (∀ k < K, g k - h k ∈ I ^ N) →
      ∏ k ∈ range (K + 1), g k = 0) : IsNilpotent I := by
  have hIN : I ^ N ≤ I := Ideal.pow_le_self (by omega)
  -- Remove the offsets `h` one coordinate at a time.
  have claim : ∀ j ≤ K, ∀ g : ℕ → R, (∀ k, g k ∈ I) →
      (∀ k < K, (k < j → g k ∈ I ^ N) ∧ (j ≤ k → g k - h k ∈ I ^ N)) →
      ∏ k ∈ range (K + 1), g k = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ g hg hc
      exact H g hg fun k hk => (hc k hk).2 (Nat.zero_le k)
    | succ j ih =>
      intro hj g hg hc
      have hjK : j < K := hj
      have hjmem : j ∈ range (K + 1) := mem_range.mpr (by omega)
      have hgj : g j ∈ I ^ N := (hc j hjK).1 (Nat.lt_succ_self j)
      have hupd : ∀ b : R, b ∈ I → b - h j ∈ I ^ N →
          ∏ k ∈ range (K + 1), Function.update g j b k = 0 := by
        intro b hb hbh
        refine ih (by omega) _ (fun k => ?_) (fun k hk => ?_)
        · by_cases hkj : k = j
          · subst hkj; simpa using hb
          · simpa [hkj] using hg k
        · by_cases hkj : k = j
          · subst hkj; exact ⟨fun h' => absurd h' (lt_irrefl k), fun _ => by simpa using hbh⟩
          · simp only [Function.update_of_ne hkj]
            refine ⟨fun h' => (hc k hk).1 (by omega), fun h' => (hc k hk).2 (by omega)⟩
      have h1 := hupd (h j + g j) (I.add_mem (hh j) (hg j)) (by simpa using hgj)
      have h0 := hupd (h j) (hh j) (by simp)
      rw [prod_update_of_mem hjmem, sdiff_singleton_eq_erase] at h1 h0
      rw [← mul_prod_erase _ _ hjmem]
      linear_combination h1 - h0
  have hfin := claim K le_rfl
  -- So `d · (product of K elements of I^N) = 0` for `d ∈ I`.
  have hmul : I * (I ^ N) ^ K = ⊥ := by
    rw [eq_bot_iff, Ideal.mul_le]
    intro d hd x hx
    rw [Submodule.mem_bot]
    refine mul_eq_zero_of_pow (I ^ N) K d (fun g hg => ?_) x hx
    have := hfin (fun k => if k < K then g k else d) (fun k => by
        by_cases hk : k < K
        · simpa [hk] using hIN (hg k hk)
        · simpa [hk] using hd)
      (fun k hk => ⟨fun _ => by simpa [hk] using hg k hk, fun h' => absurd hk (by omega)⟩)
    rw [prod_range_succ] at this
    simp only [lt_irrefl, ↓reduceIte] at this
    rw [← this, mul_comm]
    congr 1
    exact prod_congr rfl fun k hk => by simp [mem_range.mp hk]
  refine ⟨1 + N * K, ?_⟩
  rw [pow_add, pow_one, pow_mul, hmul]
  rfl

variable {I}

/-- `x ∈ I^n` as an `SModEq` to `0`. -/
theorem smodEq_iff {x y : R} {n : ℕ} :
    x ≡ y [SMOD (I ^ n • ⊤ : Submodule R R)] ↔ x - y ∈ I ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

/-- **Shrinking a ball.** -/
theorem exists_ball [IsHausdorff I R] (hnil : ¬ IsNilpotent I) {N K : ℕ} (hN : 1 ≤ N)
    {h : ℕ → R} (hh : ∀ k, h k ∈ I) :
    ∃ q : ℕ × (ℕ → R), N + 1 ≤ q.1 ∧ (∀ k, q.2 k ∈ I) ∧ (∀ k < K, q.2 k - h k ∈ I ^ N) ∧
      ∀ g : ℕ → R, (∀ k < K + 1, g k - q.2 k ∈ I ^ q.1) → ∏ k ∈ range (K + 1), g k ≠ 0 := by
  have : ¬ ∀ g : ℕ → R, (∀ k, g k ∈ I) → (∀ k < K, g k - h k ∈ I ^ N) →
      ∏ k ∈ range (K + 1), g k = 0 := fun H => hnil (isNilpotent_of_ball I hN hh H)
  push Not at this
  obtain ⟨g, hgI, hgh, hp⟩ := this
  have : ∃ L, ∏ k ∈ range (K + 1), g k ∉ I ^ L := by
    by_contra hall
    push Not at hall
    exact hp (IsHausdorff.haus ‹_› _ fun n => smodEq_iff.mpr (by simpa using hall n))
  obtain ⟨L, hL⟩ := this
  refine ⟨(max N L + 1, g), by simp, hgI, hgh, fun g' hg' h0 => hL ?_⟩
  have hle : I ^ (max N L + 1) ≤ I ^ L := Ideal.pow_le_pow_right (by omega)
  have hq : Ideal.Quotient.mk (I ^ (max N L + 1)) (∏ k ∈ range (K + 1), g' k) =
      Ideal.Quotient.mk (I ^ (max N L + 1)) (∏ k ∈ range (K + 1), g k) := by
    rw [map_prod, map_prod]
    exact prod_congr rfl fun k hk =>
      Ideal.Quotient.eq.mpr (hg' k (mem_range.mp hk))
  rw [h0, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at hq
  exact hle hq

/-- **Complete ∧ T-nilpotent ⟹ nilpotent**, for any ideal `I`. -/
theorem isNilpotent [IsAdicComplete I R]
    (hT : ∀ f : ℕ → R, (∀ i, f i ∈ I) → ∃ n, ∏ k ∈ range (n + 1), f k = 0) :
    IsNilpotent I := by
  classical
  by_contra hnil
  let P : ℕ → ℕ × (ℕ → R) → ℕ × (ℕ → R) → Prop := fun K s q =>
    s.1 + 1 ≤ q.1 ∧ (∀ k, q.2 k ∈ I) ∧ (∀ k < K, q.2 k - s.2 k ∈ I ^ s.1) ∧
      ∀ g : ℕ → R, (∀ k < K + 1, g k - q.2 k ∈ I ^ q.1) → ∏ k ∈ range (K + 1), g k ≠ 0
  let next : ℕ → ℕ × (ℕ → R) → ℕ × (ℕ → R) := fun K s =>
    if hq : ∃ q, P K s q then hq.choose else s
  let seq : ℕ → ℕ × (ℕ → R) := fun i => Nat.rec (1, fun _ => 0) (fun K s => next K s) i
  have hseq : ∀ i, seq (i + 1) = next i (seq i) := fun i => rfl
  -- Invariants.
  have inv : ∀ i, i + 1 ≤ (seq i).1 ∧ (∀ k, (seq i).2 k ∈ I) := by
    intro i
    induction i with
    | zero => exact ⟨le_rfl, fun k => I.zero_mem⟩
    | succ i ih =>
      have hex : ∃ q, P i (seq i) q := exists_ball hnil (by omega) ih.2
      have hP : P i (seq i) (seq (i + 1)) := by
        rw [hseq]; simp only [next, hex, ↓reduceDIte]; exact hex.choose_spec
      exact ⟨by have := hP.1; omega, hP.2.1⟩
  have hP : ∀ i, P i (seq i) (seq (i + 1)) := by
    intro i
    have hex : ∃ q, P i (seq i) q := exists_ball hnil (by have := (inv i).1; omega) (inv i).2
    rw [hseq]; simp only [next, hex, ↓reduceDIte]; exact hex.choose_spec
  -- Write `N i` and `H i` for the ball data.
  set N : ℕ → ℕ := fun i => (seq i).1 with hNdef
  set H : ℕ → ℕ → R := fun i => (seq i).2 with hHdef
  have hNmono : Monotone N := monotone_nat_of_le_succ fun i => by
    have := (hP i).1; simp only [hNdef]; omega
  have hNge : ∀ i, i + 1 ≤ N i := fun i => (inv i).1
  -- Nested: for `i ≤ j` and `k < i`, `H j k - H i k ∈ I ^ N i`.
  have hnest : ∀ i j, i ≤ j → ∀ k < i, H j k - H i k ∈ I ^ N i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro k _; simp
    | succ j hij ih =>
      intro k hk
      have h1 : H (j + 1) k - H j k ∈ I ^ N j := (hP j).2.2.1 k (by omega)
      have h2 : I ^ N j ≤ I ^ N i := Ideal.pow_le_pow_right (hNmono hij)
      have := (I ^ N i).add_mem (h2 h1) (ih k hk)
      simpa using this
  -- Limits of the coordinates.
  have hlim : ∀ k, ∃ L : R, ∀ n, H (n + k + 1) k - L ∈ I ^ n := by
    intro k
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I R)
      (f := fun n => H (n + k + 1) k) (fun {m n} hmn => by
        rw [smodEq_iff]
        have := hnest (m + k + 1) (n + k + 1) (by omega) k (by omega)
        rw [← neg_sub]
        refine neg_mem (Ideal.pow_le_pow_right ?_ this)
        have := hNge (m + k + 1); omega)
    exact ⟨L, fun n => smodEq_iff.mp (hL n)⟩
  choose g hg using hlim
  -- `g` lies in every ball.
  have hball : ∀ i, ∀ k < i + 1, g k - H (i + 1) k ∈ I ^ N (i + 1) := by
    intro i k hk
    have h1 := hg k (N (i + 1) + i)
    have h2 := hnest (i + 1) (N (i + 1) + i + k + 1) (by omega) k hk
    have h3 : I ^ (N (i + 1) + i) ≤ I ^ N (i + 1) := Ideal.pow_le_pow_right (by omega)
    have := (I ^ N (i + 1)).sub_mem h2 (h3 h1)
    convert this using 1; ring
  have hgI : ∀ k, g k ∈ I := by
    intro k
    have h1 := hball k k (Nat.lt_succ_self k)
    have h2 : I ^ N (k + 1) ≤ I := Ideal.pow_le_self (by have := hNge (k + 1); omega)
    have := I.add_mem (h2 h1) ((inv (k + 1)).2 k)
    simpa [hHdef] using this
  obtain ⟨n, hn⟩ := hT g hgI
  exact (hP n).2.2.2 g (hball n) hn

end CompleteTNilpotent

variable {R : Type u} [Ring R]

/-- **T_100655** (matching `T_100655/LOG.yaml`, side codes `0:1 ∧ 0:143 ∧ 2:97 ⟹ 0:21`):
*commutative ∧ complete local ∧ left T-nilpotent Jacobson radical ⟹ nilpotent Jacobson
radical.* -/
@[dart_ring_theorem]
theorem T_100655 : P_1 R ∧ P_143 R ∧ P_97.left R → P_21 R := by
  rintro ⟨-, ⟨hc, hloc, hcomp⟩, h97⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hJ : Ring.jacobson R = IsLocalRing.maximalIdeal R := IsLocalRing.ringJacobson_eq_maximalIdeal R
  change IsNilpotent (Ring.jacobson R)
  rw [hJ]
  refine CompleteTNilpotent.isNilpotent fun f hf => ?_
  obtain ⟨n, hn⟩ := h97 f fun i => hJ ▸ hf i
  refine ⟨n, ?_⟩
  rw [Fin.prod_ofFn, Fin.prod_univ_eq_prod_range (fun i => f i)] at hn
  exact hn

/-- **T_100655, mirror** (side codes `0:1 ∧ 0:143 ∧ 3:97 ⟹ 0:21`). -/
theorem T_100655_right : P_1 R ∧ P_143 R ∧ P_97.right R → P_21 R := by
  rintro ⟨h1, h143, h97⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_21).mpr
    (T_100655 (R := Rᵐᵒᵖ) ⟨P_1.symmetric h1,
      (SymmetricRingProperty.symmetric_iff' R P_143).mp h143, h97⟩)

end DartLean
