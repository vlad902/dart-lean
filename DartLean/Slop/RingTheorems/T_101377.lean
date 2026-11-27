module

public import DartLean.Slop.Distributive.DistributiveGoldieOre
public import DartLean.Slop.Distributive.DistributiveUniform
public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.RingTheorems.T_100
public import DartLean.Slop.RingTheorems.T_100382
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.RingProperties.P_96.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101377` — semilocal right distributive rings are right Ore

**Statement** (`T_101377/LOG.yaml`): *semilocal ∧ right distributive ⟹ right Ore.*  Everything
below is left-handed (`P_104.left`: the left ideals form a distributive lattice; `P_94.left`:
common left multiples `s' r = r' s` with `s'` regular); the DaRT rule is the statement for `Rᵐᵒᵖ`.

**Proof.**  Let `R` be semilocal and left distributive.  Maximal left ideals are two-sided and
completely prime (`DistributiveUniformDim.isCP_of_isMaximal`), so there are finitely many of them
(`finite_setOf_isMaximal`), `R` is left Bézout (Tuganbaev 9.58(1)) and has stable range one
(`T_100382`).

1. *Finite uniform dimension* (`P_85_left`): nonzero `xᵢ` with `Rxᵢ ∩ Rxⱼ = 0` have
   `l(xᵢ) + l(xⱼ) = R` (Stephenson), so maximal left ideals over the `l(xᵢ)` are pairwise distinct.
2. *Right factors of regular elements* (`eq_zero_of_mul_eq_zero_right`): if `s = ed` is regular
   then `l(d) = 0`.  A uniform `U ⊆ Ry` (for `yd = 0`) gives the completely prime ideal
   `T(U) = {z | l(z) ∩ Û ≠ 0}` containing `d`, hence `s`.
3. *The unit lemma* (`exists_isUnit_le`): if `l(d) = 0` then for every left ideal `N` there is a
   unit `u` with `N d ⊆ N u`; `u = 1 + d + ⋯ + d^{r-1}` for a suitable prime `r`.  For each maximal
   `M` compare left ideals locally, `I ≼_M J` iff every `x ∈ I` has `g ∉ M` with `g x ∈ J`.  This is
   a total preorder (Stephenson), finite sums are maxima (left permutability of `R ∖ M`), right
   multiplication preserves it and reflects it when it is injective, and `I ≼_M J` for all `M`
   forces `I ⊆ J`.  If `N ≺ N d`, then `N d^{r-1} ⊆ N P_r(d) + Σ_{j<r-1} N d^j` gives
   `N d ≼ N P_r(d)` for all `r ≥ 2`.  If `N d ≼ N`, every polynomial in `d` preserves `N` and
   `N P_r(d)`, and the Bézout identity `a P_r + b P_t = 1` in `ℤ[X]` for coprime `r, t`
   (`isCoprime_G`) shows that at most one prime `r` has `N ⋠ N P_r(d)`.  Likewise at most one
   prime has `P_r(d) ∈ M`.  Finitely many maximal ideals leave a prime that is good for all.
4. *Left factors* (`eq_zero_of_mul_eq_zero_left`): with `s = ed` regular and `N = Re`, step 3 gives
   `ed = ceu`, so `ez = 0` forces `s u⁻¹ z = c e z = 0` and `z = 0`.  So `e` is regular.
5. *Ore* (`P_94_left`): given `a` and regular `s`, write `Ra + Rs = Rd`, `a = a'd`, `s = ed`,
   `d = pa + qs`.  By step 2, `pa' + qe = 1`, so stable range one gives a unit `w = a' + tqe`.
   Then `y = e w⁻¹` is regular (steps 2 and 4) and `y a = (1 - e w⁻¹ t q) s`.

Literature search (Tuganbaev, *Semidistributive Modules and Rings*,
1998; *Distributive Modules and Related Topics*, 1999; Brungs; Stephenson): no published source
for this implication was found.
-/

namespace SemilocalDistributiveOre

open Polynomial DistributiveUniformDim

variable {R : Type u} [Ring R]

/-! ## Geometric polynomials -/

/-- `G n = 1 + X + ⋯ + X^(n-1)` in `ℤ[X]`. -/
noncomputable def G (n : ℕ) : ℤ[X] := ∑ i ∈ Finset.range n, X ^ i

theorem G_add (m n : ℕ) : G (m + n) = G m + X ^ m * G n := by
  simp only [G, Finset.sum_range_add, pow_add, Finset.mul_sum]

theorem G_succ (n : ℕ) : G (n + 1) = G n + X ^ n := Finset.sum_range_succ _ _

theorem G_zero : G 0 = 0 := by simp [G]

theorem G_one : G 1 = 1 := by simp [G]

theorem isCoprime_G_X {m : ℕ} (hm : m ≠ 0) : IsCoprime (G m) X := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.2 hm)
  rw [add_comm, G_add, G_one, pow_one]
  exact ⟨1, -G k, by ring⟩

/-- **Bézout for geometric polynomials**: `G m` and `G n` are coprime for coprime `m, n`. -/
theorem isCoprime_G : ∀ k m n : ℕ, m + n ≤ k → Nat.Coprime m n → IsCoprime (G m) (G n)
  | 0, m, n, h, hc => by
    obtain rfl : m = 0 := by omega
    obtain rfl : n = 0 := by omega
    simp at hc
  | k + 1, m, n, h, hc => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.coprime_zero_left] at hc
      subst hc
      rw [G_one]
      exact isCoprime_one_right
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.coprime_zero_right] at hc
      subst hc
      rw [G_one]
      exact isCoprime_one_left
    rcases le_total m n with hmn | hnm
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hmn
      have ih := isCoprime_G k m n' (by omega) (Nat.coprime_self_add_right.1 hc)
      have h1 : IsCoprime (G m) (X ^ m * G n') :=
        ((isCoprime_G_X hm.ne').pow_right).mul_right ih
      have h2 := h1.add_mul_left_right 1
      rwa [mul_one, add_comm, ← G_add] at h2
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hnm
      have ih := isCoprime_G k n m' (by omega) (Nat.coprime_self_add_right.1 hc.symm)
      have h1 : IsCoprime (G n) (X ^ n * G m') :=
        ((isCoprime_G_X hn.ne').pow_right).mul_right ih
      have h2 := h1.add_mul_left_right 1
      rw [mul_one, add_comm, ← G_add] at h2
      exact h2.symm

theorem isCoprime_G_of_prime {r t : ℕ} (hr : r.Prime) (ht : t.Prime) (hrt : r ≠ t) :
    IsCoprime (G r) (G t) :=
  isCoprime_G _ r t le_rfl ((Nat.coprime_primes hr ht).2 hrt)

theorem aeval_mul_comm (d : R) (p q : ℤ[X]) : aeval d p * aeval d q = aeval d q * aeval d p := by
  rw [← map_mul, mul_comm, map_mul]

/-! ## Local comparison of left ideals -/

/-- Right multiplication of a left ideal by `w`. -/
def rm (I : Ideal R) (w : R) : Ideal R := Submodule.map (LinearMap.mulRight R w) I

theorem mem_rm {I : Ideal R} {w z : R} : z ∈ rm I w ↔ ∃ x ∈ I, x * w = z := by
  simp only [rm, Submodule.mem_map, LinearMap.mulRight_apply]

theorem mul_mem_rm {I : Ideal R} {x : R} (hx : x ∈ I) (w : R) : x * w ∈ rm I w :=
  mem_rm.2 ⟨x, hx, rfl⟩

theorem rm_rm (I : Ideal R) (a b : R) : rm (rm I a) b = rm I (a * b) := by
  ext z
  simp only [mem_rm]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (mul_assoc _ _ _).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x * a, ⟨x, hx, rfl⟩, mul_assoc _ _ _⟩

theorem rm_add_le (I : Ideal R) (a b : R) : rm I (a + b) ≤ rm I a ⊔ rm I b := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_rm.1 hz
  rw [mul_add]
  exact Submodule.add_mem_sup (mul_mem_rm hx a) (mul_mem_rm hx b)

theorem rm_sub_le (I : Ideal R) (a b : R) : rm I (a - b) ≤ rm I a ⊔ rm I b := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_rm.1 hz
  rw [mul_sub]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (mul_mem_rm hx a))
    (Submodule.mem_sup_right (mul_mem_rm hx b))

theorem rm_zero (I : Ideal R) : rm I 0 = ⊥ := by
  ext z
  simp only [mem_rm, mul_zero, Submodule.mem_bot]
  exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, I.zero_mem, h.symm⟩⟩

/-- `I ≼ J` at the completely prime ideal `P`: every `x ∈ I` has `g ∉ P` with `g x ∈ J`. -/
def Le (P : Set R) (I J : Ideal R) : Prop := ∀ x ∈ I, ∃ g ∉ P, g * x ∈ J

section Le

variable {P : Set R} (hP : IsCP P)
include hP

theorem Le.refl (I : Ideal R) : Le P I I := fun x hx => ⟨1, hP.one_not_mem, by simpa using hx⟩

theorem Le.of_le {I J : Ideal R} (h : I ≤ J) : Le P I J := fun x hx => ⟨1, hP.one_not_mem, by
  simpa using h hx⟩

theorem Le.trans {I J K : Ideal R} (h₁ : Le P I J) (h₂ : Le P J K) : Le P I K := by
  intro x hx
  obtain ⟨g, hg, hgx⟩ := h₁ x hx
  obtain ⟨h, hh, hhx⟩ := h₂ _ hgx
  refine ⟨h * g, fun hm => ?_, by rwa [mul_assoc]⟩
  rcases hP.mem_or_mem hm with h' | h'
  · exact hh h'
  · exact hg h'

theorem Le.sup (hd : P_104.left R) {I J K : Ideal R} (h₁ : Le P I K) (h₂ : Le P J K) :
    Le P (I ⊔ J) K := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨g, hg, hga⟩ := h₁ a ha
  obtain ⟨h, hh, hhb⟩ := h₂ b hb
  obtain ⟨v, hv, r', hr'⟩ := exists_avoid hd {P} (by simpa using hP) (t := g) (by simpa using hg) h
  have hvP : v ∉ P := by simpa using hv
  refine ⟨v * h, fun hm => ?_, ?_⟩
  · rcases hP.mem_or_mem hm with h' | h'
    · exact hvP h'
    · exact hh h'
  · have e1 : v * h * a = r' * (g * a) := by rw [hr', mul_assoc]
    have e2 : v * h * b = v * (h * b) := mul_assoc _ _ _
    rw [mul_add, e1, e2]
    exact K.add_mem (K.mul_mem_left _ hga) (K.mul_mem_left _ hhb)

theorem Le.total (hd : P_104.left R) (I J : Ideal R) : Le P I J ∨ Le P J I := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  simp only [Le, not_forall, not_exists, not_and, exists_prop] at h1 h2
  obtain ⟨x, hx, hx'⟩ := h1
  obtain ⟨y, hy, hy'⟩ := h2
  obtain ⟨α, c, d, hα, hα'⟩ := DistributiveHelpers.exists_stephenson hd x y
  have h3 : α ∈ P := by
    by_contra hαP
    exact hx' α hαP (hα ▸ J.mul_mem_left c hy)
  have h4 : 1 - α ∈ P := by
    by_contra hαP
    exact hy' (1 - α) hαP (hα' ▸ I.mul_mem_left d hx)
  exact hP.one_not_mem (by simpa using hP.add_mem h3 h4)

theorem Le.of_not (hd : P_104.left R) {I J : Ideal R} (h : ¬ Le P I J) : Le P J I :=
  (Le.total hP hd I J).resolve_left h

omit hP in
theorem Le.rmul {I J : Ideal R} (h : Le P I J) (w : R) : Le P (rm I w) (rm J w) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_rm.1 hz
  obtain ⟨g, hg, hgx⟩ := h x hx
  exact ⟨g, hg, by rw [← mul_assoc]; exact mul_mem_rm hgx w⟩

omit hP in
theorem Le.of_rmul {I J : Ideal R} {w : R} (hw : ∀ y : R, y * w = 0 → y = 0)
    (h : Le P (rm I w) (rm J w)) : Le P I J := by
  intro x hx
  obtain ⟨g, hg, hgx⟩ := h _ (mul_mem_rm hx w)
  obtain ⟨y, hy, hyx⟩ := mem_rm.1 hgx
  refine ⟨g, hg, ?_⟩
  have : g * x - y = 0 := hw _ (by rw [sub_mul, mul_assoc, hyx, sub_self])
  rwa [sub_eq_zero.1 this]

/-- Polynomials in `d` preserve `L` once `d` does. -/
theorem Le.rm_aeval (hd : P_104.left R) {L : Ideal R} {d : R} (h : Le P (rm L d) L) (p : ℤ[X]) :
    Le P (rm L (aeval d p)) L := by
  induction p using Polynomial.induction_on with
  | C z =>
    refine Le.of_le hP fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := mem_rm.1 hy
    rw [aeval_C, eq_intCast, ← Int.cast_comm]
    exact L.mul_mem_left _ hx
  | add p q hp hq =>
    rw [map_add]
    exact (Le.of_le hP (rm_add_le L _ _)).trans hP (Le.sup hP hd hp hq)
  | monomial n z ih =>
    have e : aeval d (C z * X ^ (n + 1)) = aeval d (C z * X ^ n) * d := by
      simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [e, ← rm_rm]
    exact (Le.rmul ih d).trans hP h

end Le

/-! ## Local–global and finiteness -/

/-- Local–global principle: `I ≼_M J` at every maximal left ideal `M` forces `I ≤ J`. -/
theorem le_of_forall_le {I J : Ideal R}
    (h : ∀ M : Ideal R, M.IsMaximal → Le (M : Set R) I J) : I ≤ J := by
  intro x hx
  by_contra hxJ
  set Q : Ideal R := Submodule.comap (LinearMap.mulRight R x) J
  have hQtop : Q ≠ ⊤ := fun hQ => hxJ (by
    have : (1 : R) ∈ Q := hQ ▸ Submodule.mem_top
    simpa [Q] using this)
  obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal Q hQtop
  obtain ⟨g, hg, hgx⟩ := h M hM x hx
  exact hg (hQM (by simpa [Q] using hgx))

/-- A semilocal left distributive ring has finitely many maximal left ideals. -/
theorem finite_setOf_isMaximal (hd : P_104.left R) (h24 : P_24 R) :
    {M : Ideal R | M.IsMaximal}.Finite := by
  refine (Set.Finite.preimage (SetLike.coe_injective.injOn)
    (MinInjKasch.finite_setOf_coreL h24)).subset ?_
  intro M hM
  exact ⟨M, hM, Set.ext fun x =>
    ⟨fun hx r => mul_mem_of_isMaximal hd hM hx r, fun hx => by simpa using hx 1⟩⟩

/-! ## The unit lemma -/

/-- `P_r(d) = 1 + d + ⋯ + d^(r-1)`. -/
noncomputable abbrev Pd (d : R) (r : ℕ) : R := aeval d (G r)

theorem Pd_mul_comm (d : R) (r : ℕ) : Pd d r * d = d * Pd d r := by
  simpa using aeval_mul_comm d (G r) X

theorem Pd_succ (d : R) (r : ℕ) : Pd d (r + 1) = Pd d r + d ^ r := by
  simp only [Pd, G_succ, map_add, map_pow, aeval_X]

/-- At most one prime `r` has `P_r(d) ∈ M`. -/
theorem subsingleton_mem {M : Ideal R} (hM : M.IsMaximal) (d : R) :
    {r : ℕ | r.Prime ∧ Pd d r ∈ M}.Subsingleton := by
  rintro r ⟨hr, hrM⟩ t ⟨ht, htM⟩
  by_contra hrt
  obtain ⟨a, b, hab⟩ := isCoprime_G_of_prime hr ht hrt
  have h1 : aeval d a * Pd d r + aeval d b * Pd d t = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, hab, map_one]
  exact hM.ne_top ((Ideal.eq_top_iff_one M).2
    (h1 ▸ M.add_mem (M.mul_mem_left _ hrM) (M.mul_mem_left _ htM)))

/-- At most one prime `r` has `N d ⋠_M N P_r(d)` (the comparison argument). -/
theorem subsingleton_not_le (hd : P_104.left R) {M : Ideal R} (hM : M.IsMaximal) {d : R}
    (hd0 : ∀ y : R, y * d = 0 → y = 0) (N : Ideal R) :
    {r : ℕ | r.Prime ∧ ¬ Le (M : Set R) (rm N d) (rm N (Pd d r))}.Subsingleton := by
  have hP : IsCP (M : Set R) := isCP_of_isMaximal hd hM
  by_cases hB : Le (M : Set R) (rm N d) N
  · -- `N d ≼ N`: polynomials in `d` preserve `N P_r(d)`, and Bézout separates two primes
    have hL : ∀ r, Le (M : Set R) (rm (rm N (Pd d r)) d) (rm N (Pd d r)) := fun r => by
      rw [rm_rm, Pd_mul_comm, ← rm_rm]
      exact Le.rmul hB _
    rintro r ⟨hr, hrN⟩ t ⟨ht, htN⟩
    have hr' : ¬ Le (M : Set R) N (rm N (Pd d r)) := fun h => hrN (hB.trans hP h)
    have ht' : ¬ Le (M : Set R) N (rm N (Pd d t)) := fun h => htN (hB.trans hP h)
    by_contra hrt
    obtain ⟨a, b, hab⟩ := isCoprime_G_of_prime hr ht hrt
    have h1 : Pd d r * aeval d a + Pd d t * aeval d b = 1 := by
      rw [← map_mul, ← map_mul, ← map_add, mul_comm (G r), mul_comm (G t), hab, map_one]
    have hsub : N ≤ rm (rm N (Pd d r)) (aeval d a) ⊔ rm (rm N (Pd d t)) (aeval d b) := by
      intro x hx
      have e : x = x * Pd d r * aeval d a + x * Pd d t * aeval d b := by
        rw [mul_assoc, mul_assoc, ← mul_add, h1, mul_one]
      rw [e]
      exact Submodule.add_mem_sup (mul_mem_rm (mul_mem_rm hx _) _)
        (mul_mem_rm (mul_mem_rm hx _) _)
    have hA := Le.rm_aeval hP hd (hL r) a
    have hB' := Le.rm_aeval hP hd (hL t) b
    rcases Le.total hP hd (rm N (Pd d r)) (rm N (Pd d t)) with h | h
    · exact ht' ((Le.of_le hP hsub).trans hP (Le.sup hP hd (hA.trans hP h) hB'))
    · exact hr' ((Le.of_le hP hsub).trans hP (Le.sup hP hd hA (hB'.trans hP h)))
  · -- `N ≺ N d`: then `N d ≼ N P_r(d)` for every `r ≥ 2`
    have hpow : ∀ j : ℕ, ∀ y : R, y * d ^ j = 0 → y = 0 := by
      intro j
      induction j with
      | zero => intro y hy; simpa using hy
      | succ j ih =>
        intro y hy
        exact ih y (hd0 _ (by rwa [pow_succ, ← mul_assoc] at hy))
    set Nj : ℕ → Ideal R := fun j => rm N (d ^ j) with hNj
    have hstrict : ∀ j, ¬ Le (M : Set R) (Nj (j + 1)) (Nj j) := by
      intro j h
      apply hB
      refine Le.of_rmul (hpow j) ?_
      rw [rm_rm, ← pow_succ']
      exact h
    have hstep : ∀ j, Le (M : Set R) (Nj j) (Nj (j + 1)) := fun j => Le.of_not hP hd (hstrict j)
    have hmono : ∀ i k, i ≤ k → Le (M : Set R) (Nj i) (Nj k) := by
      intro i k hik
      induction k, hik using Nat.le_induction with
      | base => exact Le.refl hP _
      | succ k _ ih => exact ih.trans hP (hstep k)
    have hPj : ∀ k j, j ≤ k + 1 → Le (M : Set R) (rm N (Pd d j)) (Nj k) := by
      intro k j
      induction j with
      | zero =>
        intro _
        refine Le.of_le hP ?_
        rw [Pd, G_zero, map_zero, rm_zero]
        exact bot_le
      | succ j ih =>
        intro hj
        rw [Pd_succ]
        exact (Le.of_le hP (rm_add_le N _ _)).trans hP
          (Le.sup hP hd (ih (by omega)) (hmono j k (by omega)))
    rintro r ⟨hr, hrN⟩
    exfalso
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 + 1 := ⟨r - 2, by have := hr.two_le; omega⟩
    have e : d ^ (k + 1) = Pd d (k + 1 + 1) - Pd d (k + 1) := by
      rw [Pd_succ d (k + 1), add_sub_cancel_left]
    have hsub : Nj (k + 1) ≤ rm N (Pd d (k + 1 + 1)) ⊔ rm N (Pd d (k + 1)) := by
      simp only [hNj]
      rw [e]
      exact rm_sub_le N _ _
    have h1 : ¬ Le (M : Set R) (rm N (Pd d (k + 1 + 1))) (Nj k) := fun h =>
      hstrict k ((Le.of_le hP hsub).trans hP (Le.sup hP hd h (hPj k (k + 1) le_rfl)))
    have h2 := Le.of_not hP hd h1
    apply hrN
    have h3 : Le (M : Set R) (Nj (k + 1)) (rm N (Pd d (k + 1 + 1))) :=
      (Le.of_le hP hsub).trans hP
        (Le.sup hP hd (Le.refl hP _) ((hPj k (k + 1) le_rfl).trans hP h2))
    have h4 : rm N d = Nj 1 := by simp [hNj]
    rw [h4]
    exact (hmono 1 (k + 1) (by omega)).trans hP h3

/-- **The unit lemma** (left-handed): in a semilocal left distributive ring, if right
multiplication by `d` is injective then every left ideal `N` has a unit `u` with `N d ⊆ N u`. -/
theorem exists_isUnit_le (hd : P_104.left R) (h24 : P_24 R) {d : R}
    (hd0 : ∀ y : R, y * d = 0 → y = 0) (N : Ideal R) :
    ∃ u : R, IsUnit u ∧ rm N d ≤ rm N u := by
  set B : Ideal R → Set ℕ := fun M =>
    {r | r.Prime ∧ Pd d r ∈ M} ∪ {r | r.Prime ∧ ¬ Le (M : Set R) (rm N d) (rm N (Pd d r))}
  have hfin : (⋃ M ∈ {M : Ideal R | M.IsMaximal}, B M).Finite :=
    (finite_setOf_isMaximal hd h24).biUnion fun M hM =>
      (subsingleton_mem hM d).finite.union (subsingleton_not_le hd hM hd0 N).finite
  obtain ⟨r, hr, hrB⟩ := (Nat.infinite_setOfPred_prime.sdiff hfin).nonempty
  have hgood : ∀ M : Ideal R, M.IsMaximal →
      Pd d r ∉ M ∧ Le (M : Set R) (rm N d) (rm N (Pd d r)) := by
    intro M hM
    by_contra hc
    refine hrB (Set.mem_biUnion hM ?_)
    rcases not_and_or.1 hc with h | h
    · exact Or.inl ⟨hr, not_not.1 h⟩
    · exact Or.inr ⟨hr, h⟩
  refine ⟨Pd d r, ?_, le_of_forall_le fun M hM => (hgood M hM).2⟩
  have hspan : ∀ x : R, (∀ M : Ideal R, M.IsMaximal → x ∉ M) → ∃ v, v * x = 1 := by
    intro x hx
    have htop : Ideal.span {x} = ⊤ := by
      by_contra hne
      obtain ⟨M, hM, hxM⟩ := Ideal.exists_le_maximal _ hne
      exact hx M hM (hxM (Ideal.mem_span_singleton_self x))
    have h1 : (1 : R) ∈ Ideal.span {x} := htop ▸ Submodule.mem_top
    exact Ideal.mem_span_singleton'.1 h1
  obtain ⟨v, hv⟩ := hspan (Pd d r) fun M hM => (hgood M hM).1
  obtain ⟨w, hw⟩ := hspan v fun M hM hvM => hM.ne_top ((Ideal.eq_top_iff_one M).2
    (hv ▸ mul_mem_of_isMaximal hd hM hvM (Pd d r)))
  have hwu : w = Pd d r := by
    calc w = w * (v * Pd d r) := by rw [hv, mul_one]
      _ = Pd d r := by rw [← mul_assoc, hw, one_mul]
  exact ⟨⟨Pd d r, v, hwu ▸ hw, hv⟩, rfl⟩

/-! ## Factors of regular elements -/

/-- **Step 1**: a semilocal left distributive ring has finite left
uniform dimension. -/
theorem P_85_left (hd : P_104.left R) (h24 : P_24 R) : P_85.left R := by
  rintro ⟨f, hne, hind⟩
  choose x hx hx0 using fun n => Submodule.exists_mem_ne_zero_of_ne_bot (hne n)
  have hl : ∀ n, leftAnnihilator ({x n} : Set R) ≠ ⊤ := fun n h => hx0 n (by
    have : (1 : R) ∈ leftAnnihilator ({x n} : Set R) := h ▸ Submodule.mem_top
    simpa using this)
  choose M hM hlM using fun n => Ideal.exists_le_maximal _ (hl n)
  have hinj : Function.Injective M := by
    intro i j hij
    by_contra hne'
    have hdis : Disjoint (Ideal.span {x i} : Ideal R) (Ideal.span {x j}) :=
      Disjoint.mono ((Ideal.span_singleton_le_iff_mem _).2 (hx i))
        ((Ideal.span_singleton_le_iff_mem _).2 (hx j)) (hind.pairwiseDisjoint hne')
    obtain ⟨t, ht, ht'⟩ := DistributiveUniform.exists_mul_eq_zero_of_disjoint hd hdis
    have h1 : t ∈ M i := hlM i (by simpa using ht)
    have h2 : 1 - t ∈ M i := hij ▸ hlM j (by simpa using ht')
    exact (hM i).ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using (M i).add_mem h1 h2))
  exact Set.infinite_of_injective_forall_mem hinj hM (finite_setOf_isMaximal hd h24)

/-- **Step 2**: if `s = e d` is regular then `l(d) = 0`. -/
theorem eq_zero_of_mul_eq_zero_right (hd : P_104.left R) (h85 : P_85.left R) {s e d : R}
    (hs : s ∈ nonZeroDivisors R) (hsed : s = e * d) {y : R} (hy : y * d = 0) : y = 0 := by
  by_contra hy0
  obtain ⟨U, hUy, hU⟩ := exists_isUniformSubmodule (R := R) (M := R) h85
    (A := Ideal.span {y}) (by simpa [Submodule.span_singleton_eq_bot] using hy0)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU.1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 (hUy hv)
  have hdT : d ∈ T hd U := ⟨c * y, le_hat U hv, hv0, by rw [mul_assoc, hy, mul_zero]⟩
  exact not_mem_T_of_mem_nonZeroDivisors U hs (hsed ▸ (isCP_T hU).mul_left e hdT)

/-- **Step 4**: if `s = e d` is regular and `l(d) = 0` then `r(e) = 0`. -/
theorem eq_zero_of_mul_eq_zero_left (hd : P_104.left R) (h24 : P_24 R) {s e d : R}
    (hs : s ∈ nonZeroDivisors R) (hsed : s = e * d) (hd0 : ∀ y : R, y * d = 0 → y = 0)
    {z : R} (hz : e * z = 0) : z = 0 := by
  obtain ⟨u, hu, hle⟩ := exists_isUnit_le hd h24 hd0 (Ideal.span {e})
  obtain ⟨x, hx, hxu⟩ := mem_rm.1 (hle (mul_mem_rm (Ideal.mem_span_singleton_self e) d))
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  obtain ⟨v, hvu⟩ : ∃ v, u * v = 1 := ⟨_, hu.mul_val_inv⟩
  have h1 : s * (v * z) = 0 := by
    calc s * (v * z) = e * d * v * z := by rw [hsed]; noncomm_ring
      _ = c * e * u * v * z := by rw [← hxu]
      _ = c * (e * z) := by rw [mul_assoc (c * e) u v, hvu, mul_one, mul_assoc]
      _ = 0 := by rw [hz, mul_zero]
  have h2 : v * z = 0 := (mem_nonZeroDivisors_iff.1 hs).1 _ h1
  calc z = u * (v * z) := by rw [← mul_assoc, hvu, one_mul]
    _ = 0 := by rw [h2, mul_zero]

/-! ## The Ore condition -/

/-- **Semilocal ∧ left distributive ⟹ left Ore.** -/
theorem P_94_left (hd : P_104.left R) (h24 : P_24 R) : P_94.left R := by
  have h85 := P_85_left hd h24
  have h27 : P_27 R :=
    T_100382_of_left (fun I hI x hx r => mul_mem_of_isMaximal hd hI hx r) (T_100 h24)
  have key : ∀ a s : R, s ∈ nonZeroDivisors R →
      ∃ s' ∈ nonZeroDivisors R, ∃ a', s' * a = a' * s := by
    intro a s hs
    obtain ⟨d, hdspan⟩ := DistributiveHelpers.exists_span_pair_eq hd (T_100 h24) a s
    obtain ⟨a', rfl⟩ : ∃ a', a' * d = a := Ideal.mem_span_singleton'.1
      (hdspan ▸ Submodule.mem_sup_left (Ideal.mem_span_singleton_self a))
    obtain ⟨e, rfl⟩ : ∃ e, e * d = s := Ideal.mem_span_singleton'.1
      (hdspan ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self s))
    have hdmem : d ∈ (Ideal.span {a' * d} : Ideal R) ⊔ Ideal.span {e * d} :=
      hdspan ▸ Ideal.mem_span_singleton_self d
    obtain ⟨x₁, hx₁, x₂, hx₂, hx⟩ := Submodule.mem_sup.1 hdmem
    obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.1 hx₁
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hx₂
    have hd0 : ∀ y : R, y * d = 0 → y = 0 := fun y hy =>
      eq_zero_of_mul_eq_zero_right hd h85 hs rfl hy
    have hcomax : p * a' + q * e = 1 := by
      have : (p * a' + q * e - 1) * d = 0 := by
        calc (p * a' + q * e - 1) * d = p * (a' * d) + q * (e * d) - d := by noncomm_ring
          _ = 0 := by rw [hx, sub_self]
      exact sub_eq_zero.1 (hd0 _ this)
    obtain ⟨y, hw⟩ := h27 a' (q * e) p hcomax
    set w := a' + y * (q * e) with hwdef
    obtain ⟨v, hvw, hwv⟩ : ∃ v, v * w = 1 ∧ w * v = 1 := ⟨_, hw.val_inv_mul, hw.mul_val_inv⟩
    have hez : ∀ z, e * z = 0 → z = 0 := fun z hz =>
      eq_zero_of_mul_eq_zero_left hd h24 hs rfl hd0 hz
    have hel : ∀ z, z * e = 0 → z = 0 := fun z hz =>
      (mem_nonZeroDivisors_iff.1 hs).2 z (by rw [← mul_assoc, hz, zero_mul])
    refine ⟨e * v, mem_nonZeroDivisors_iff.2 ⟨fun z hz => ?_, fun z hz => ?_⟩,
      1 - e * v * (y * q), ?_⟩
    · have : v * z = 0 := hez _ (by rw [← mul_assoc]; exact hz)
      calc z = w * (v * z) := by rw [← mul_assoc, hwv, one_mul]
        _ = 0 := by rw [this, mul_zero]
    · refine hel z ?_
      calc z * e = z * e * v * w := by rw [mul_assoc (z * e), hvw, mul_one]
        _ = 0 := by rw [mul_assoc z, hz, zero_mul]
    · have ha' : a' = w - y * (q * e) := by rw [hwdef]; abel
      calc e * v * (a' * d) = e * (v * w) * d - e * v * (y * q) * (e * d) := by
            rw [ha']; noncomm_ring
        _ = (1 - e * v * (y * q)) * (e * d) := by rw [hvw, mul_one]; noncomm_ring
  choose s' hs' r' hr' using key
  exact ⟨{
    ore_right_cancel := fun r₁ r₂ s hs ↦ ⟨1, by
      have h0 : (r₁ - r₂) * (s : R) = 0 := by rw [sub_mul, hs, sub_self]
      rw [OneMemClass.coe_one, one_mul, one_mul]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ h0)⟩
    oreNum := fun r s ↦ r' r s s.property
    oreDenom := fun r s ↦ ⟨s' r s s.property, hs' r s s.property⟩
    ore_eq := fun r s ↦ hr' r s s.property }⟩

end SemilocalDistributiveOre

variable {R : Type u} [Ring R]

/-- The left-handed form: semilocal ∧ left distributive ⟹ left Ore. -/
theorem T_101377_left : P_24 R ∧ P_104.left R → P_94.left R := fun ⟨h24, hd⟩ =>
  SemilocalDistributiveOre.P_94_left hd h24

/-- **T_101377** (matching `T_101377/LOG.yaml`, side codes `0:24 ∧ 3:104 ⟹ 3:94`):
*semilocal ∧ right distributive ⟹ right Ore.* -/
@[dart_ring_theorem]
theorem T_101377 : P_24 R ∧ P_104.right R → P_94.right R := fun ⟨h24, hd⟩ =>
  SemilocalDistributiveOre.P_94_left (R := Rᵐᵒᵖ) hd (P_24.symmetric h24)

end DartLean
