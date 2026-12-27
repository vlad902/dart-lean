module

public import DartLean.Slop.OreExtension.DifferentialPolynomial
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

namespace DartLean

universe u

namespace DiffPoly

variable {k : Type u} [Ring k] {d : RingDerivation k}

/-! # Degrees in the differential polynomial ring `k[x; d]`

`DartLean/Slop/OreExtension/DifferentialPolynomial.lean` builds `k[x; d]` as the free left `k`-module
`ℕ →₀ k` with multiplication `act`, but records no degree theory.  This file supplies it, in the
only form the `RING_000028` cells need: the **top coefficient of a product**.

Writing `SuppLe p n` for "`p` vanishes in all degrees `> n`", the single engine is

  `SuppLe f M → SuppLe g m → SuppLe (f * g) (M + m)  ∧  (f * g)_{M+m} = f_M * g_m`

(`suppLe_act`, `act_apply_top`).  Note that it is an *equality*, not an inequality: no
commutativity and no absence of zero divisors in `k` is used, because the leading coefficient of
`x^i * (b x^j)` is `b` on the nose — the derivation part of `Xop = shift + coeffDeriv` only ever
lowers the degree.

Consequences, all used to show `DiffPoly d` is not semisimple (see `DifferentialPolynomialSocle.lean`):

* a **monic** element (`Monic f n`: `SuppLe f n` and `f_n = 1`) is regular on both sides
  (`mul_ne_zero_of_monic_right`, `mul_ne_zero_of_monic_left`);
* a nonzero two-sided ideal of `k[x; d]` contains a monic element as soon as `k` is simple
  (`exists_monic_of_twoSided`) — the leading coefficients of its minimal-degree elements form a
  nonzero two-sided ideal of `k`;
* `k[x; d]` is never semisimple (`not_isSemisimpleRing`), because `R ⊋ Rx ⊋ Rx² ⊋ ⋯`.
-/

/-! ### `SuppLe` -/

/-- `p : ℕ →₀ k` vanishes in all degrees `> n`. -/
def SuppLe (p : ℕ →₀ k) (n : ℕ) : Prop := ∀ j, n < j → p j = 0

theorem suppLe_mono {p : ℕ →₀ k} {n m : ℕ} (h : SuppLe p n) (hnm : n ≤ m) : SuppLe p m :=
  fun j hj => h j (lt_of_le_of_lt hnm hj)

theorem suppLe_zero (n : ℕ) : SuppLe (0 : ℕ →₀ k) n := fun _ _ => rfl

theorem suppLe_add {p q : ℕ →₀ k} {n : ℕ} (hp : SuppLe p n) (hq : SuppLe q n) :
    SuppLe (p + q) n := fun j hj => by
  rw [add_apply, hp j hj, hq j hj, add_zero]

theorem suppLe_neg {p : ℕ →₀ k} {n : ℕ} (hp : SuppLe p n) : SuppLe (-p) n := fun j hj => by
  rw [neg_apply, hp j hj, neg_zero]

theorem suppLe_sub {p q : ℕ →₀ k} {n : ℕ} (hp : SuppLe p n) (hq : SuppLe q n) :
    SuppLe (p - q) n := by
  rw [sub_eq_add_neg]
  exact suppLe_add hp (suppLe_neg hq)

theorem suppLe_single {n : ℕ} (a : k) : SuppLe (Finsupp.single n a) n := fun j hj => by
  rw [Finsupp.single_apply, ite_eq_right (by omega)]

/-- Every nonzero `p` has a top degree. -/
theorem exists_suppLe_apply_ne_zero {p : ℕ →₀ k} (hp : p ≠ 0) :
    ∃ n, SuppLe p n ∧ p n ≠ 0 := by
  classical
  have hne : p.support.Nonempty := Finsupp.support_nonempty_iff.2 hp
  refine ⟨p.support.max' hne, fun j hj => ?_, ?_⟩
  · by_contra hc
    exact absurd (Finset.le_max' _ j (Finsupp.mem_support_iff.2 hc)) (by omega)
  · exact Finsupp.mem_support_iff.1 (p.support.max'_mem hne)

theorem eq_zero_of_suppLe_zero {p : ℕ →₀ k} (h : SuppLe p 0) (h0 : p 0 = 0) : p = 0 := by
  refine Finsupp.ext fun j => ?_
  match j with
  | 0 => exact h0
  | (i + 1) => exact h (i + 1) (by omega)

/-! ### The operator `Xop` in coordinates -/

theorem shift_apply_succ (p : ℕ →₀ k) (i : ℕ) :
    (shift : AddMonoid.End (ℕ →₀ k)) p (i + 1) = p i := by
  change Finsupp.mapDomain Nat.succ p (i + 1) = p i
  exact Finsupp.mapDomain_apply_of_injective Nat.succ_injective p i

theorem shift_apply_zero (p : ℕ →₀ k) : (shift : AddMonoid.End (ℕ →₀ k)) p 0 = 0 := by
  change Finsupp.mapDomain Nat.succ p 0 = 0
  refine Finsupp.mapDomain_of_notMem_range p 0 ?_
  rintro ⟨i, hi⟩
  exact Nat.succ_ne_zero i hi

theorem coeffDeriv_apply (p : ℕ →₀ k) (j : ℕ) : (coeffDeriv d) p j = d (p j) := rfl

theorem Xop_apply (p : ℕ →₀ k) (j : ℕ) :
    Xop d p j = (shift : AddMonoid.End (ℕ →₀ k)) p j + d (p j) := by
  rw [Xop, end_add_apply, add_apply, coeffDeriv_apply]

theorem suppLe_Xop {p : ℕ →₀ k} {n : ℕ} (h : SuppLe p n) : SuppLe (Xop d p) (n + 1) := by
  intro j hj
  match j with
  | 0 => omega
  | (i + 1) =>
      rw [Xop_apply, shift_apply_succ, h i (by omega), h (i + 1) (by omega),
        RingDerivation.map_zero, add_zero]

theorem Xop_apply_top {p : ℕ →₀ k} {n : ℕ} (h : SuppLe p n) : Xop d p (n + 1) = p n := by
  rw [Xop_apply, shift_apply_succ, h (n + 1) (by omega), RingDerivation.map_zero, add_zero]

theorem suppLe_Xop_pow {p : ℕ →₀ k} {n : ℕ} (h : SuppLe p n) (m : ℕ) :
    SuppLe ((Xop d ^ m) p) (n + m) := by
  induction m with
  | zero =>
      intro j hj
      exact h j (by omega)
  | succ m ih =>
      rw [show n + (m + 1) = (n + m) + 1 by omega, pow_succ', end_mul_apply]
      exact suppLe_Xop ih

theorem Xop_pow_apply_top {p : ℕ →₀ k} {n : ℕ} (h : SuppLe p n) (m : ℕ) :
    (Xop d ^ m) p (n + m) = p n := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [pow_succ', end_mul_apply, show n + (m + 1) = (n + m) + 1 by omega,
        Xop_apply_top (suppLe_Xop_pow h m), ih]

/-! ### The top coefficient of a product -/

theorem lmul_apply' (a : k) (p : ℕ →₀ k) (j : ℕ) : lmul a p j = a * p j := rfl

theorem suppLe_act_and_top {f g : ℕ →₀ k} {M m : ℕ} (hf : SuppLe f M) (hg : SuppLe g m) :
    SuppLe (act d f g) (M + m) ∧ act d f g (M + m) = f M * g m := by
  induction M generalizing f with
  | zero =>
      have hfe : act d f g = lmul (f 0) g := by
        have hsingle : f = Finsupp.single 0 (f 0) := by
          refine Finsupp.ext fun j => ?_
          match j with
          | 0 => rw [Finsupp.single_eq_same]
          | (i + 1) => rw [hf (i + 1) (by omega), Finsupp.single_apply, ite_eq_right (by omega)]
        conv_lhs => rw [hsingle]
        rw [act_single, pow_zero, mul_one]
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [hfe, lmul_apply', hg j (by omega), mul_zero]
      · rw [hfe, lmul_apply', zero_add]
  | succ M ih =>
      set a := f (M + 1) with ha
      set f' := f - Finsupp.single (M + 1) a with hf'
      have hf'supp : SuppLe f' M := by
        intro j hj
        rw [hf', sub_apply, Finsupp.single_apply]
        rcases eq_or_ne (M + 1) j with rfl | hne
        · rw [ite_eq_left rfl, ha, sub_self]
        · rw [ite_eq_right (Ne.symm hne), hf j (by omega), sub_zero]
      have hsplit : f = f' + Finsupp.single (M + 1) a := by
        rw [hf']; abel
      obtain ⟨ih1, ih2⟩ := ih hf'supp
      have hdecomp : act d f g = act d f' g + lmul a ((Xop d ^ (M + 1)) g) := by
        conv_lhs => rw [hsplit]
        rw [show act d (f' + Finsupp.single (M + 1) a)
            = act d f' + act d (Finsupp.single (M + 1) a) from map_add _ _ _,
          end_add_apply, act_single, end_mul_apply]
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [hdecomp, add_apply, lmul_apply',
          ih1 j (by omega), suppLe_Xop_pow hg (M + 1) j (by omega), mul_zero, add_zero]
      · rw [hdecomp, add_apply, lmul_apply',
          ih1 (M + 1 + m) (by omega), zero_add,
          show M + 1 + m = m + (M + 1) by omega, Xop_pow_apply_top hg (M + 1)]

theorem suppLe_act {f g : ℕ →₀ k} {M m : ℕ} (hf : SuppLe f M) (hg : SuppLe g m) :
    SuppLe (DiffPoly.act d f g) (M + m) := (suppLe_act_and_top hf hg).1

theorem act_apply_top {f g : ℕ →₀ k} {M m : ℕ} (hf : SuppLe f M) (hg : SuppLe g m) :
    DiffPoly.act d f g (M + m) = f M * g m := (suppLe_act_and_top hf hg).2

/-! ### Degrees at the level of `DiffPoly` -/

variable (d) in
/-- `f : k[x; d]` has degree at most `n`. -/
def DegLe (f : DiffPoly d) (n : ℕ) : Prop := SuppLe (show ℕ →₀ k from f) n

theorem degLe_iff {f : DiffPoly d} {n : ℕ} : DegLe d f n ↔ ∀ j, n < j → coeff d f j = 0 := Iff.rfl

theorem degLe_mono {f : DiffPoly d} {n m : ℕ} (h : DegLe d f n) (hnm : n ≤ m) : DegLe d f m :=
  suppLe_mono h hnm

theorem degLe_mul {f g : DiffPoly d} {M m : ℕ} (hf : DegLe d f M) (hg : DegLe d g m) :
    DegLe d (f * g) (M + m) := suppLe_act hf hg

theorem degLe_add {f g : DiffPoly d} {n : ℕ} (hf : DegLe d f n) (hg : DegLe d g n) :
    DegLe d (f + g) n := suppLe_add hf hg

theorem degLe_neg {f : DiffPoly d} {n : ℕ} (hf : DegLe d f n) : DegLe d (-f) n := suppLe_neg hf

theorem coeff_mul_top {f g : DiffPoly d} {M m : ℕ} (hf : DegLe d f M) (hg : DegLe d g m) :
    coeff d (f * g) (M + m) = coeff d f M * coeff d g m := act_apply_top hf hg

theorem exists_degLe_coeff_ne_zero {f : DiffPoly d} (hf : f ≠ 0) :
    ∃ n, DegLe d f n ∧ coeff d f n ≠ 0 := exists_suppLe_apply_ne_zero hf

theorem degLe_C (a : k) : DegLe d (C d a) 0 := suppLe_single a

@[simp] theorem coeff_C (a : k) (j : ℕ) : coeff d (C d a) j = if 0 = j then a else 0 := by
  rw [C_apply, coeff, monomial, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

theorem degLe_X_pow (n : ℕ) : DegLe d (X d ^ n) n := by
  rw [X_pow]
  exact suppLe_single 1

theorem coeff_X_pow_self (n : ℕ) : coeff d (X d ^ n) n = 1 := by
  rw [X_pow]
  exact Finsupp.single_eq_same

/-! ### Monic elements -/

variable (d) in
/-- `f` is monic of degree `n`: it has degree at most `n` and its `n`-th coefficient is `1`. -/
structure Monic (f : DiffPoly d) (n : ℕ) : Prop where
  degLe : DegLe d f n
  coeff_eq_one : coeff d f n = 1

theorem monic_X_pow (n : ℕ) : Monic d (X d ^ n) n := ⟨degLe_X_pow n, coeff_X_pow_self n⟩

theorem monic_one : Monic d (1 : DiffPoly d) 0 := by
  simpa using monic_X_pow (d := d) 0

/-- Right multiplication by a monic element is injective. -/
theorem mul_ne_zero_of_monic_right {f : DiffPoly d} {n : ℕ} (hf : Monic d f n) {g : DiffPoly d}
    (hg : g ≠ 0) : g * f ≠ 0 := by
  obtain ⟨m, hm, hmne⟩ := exists_degLe_coeff_ne_zero hg
  intro hc
  apply hmne
  have := coeff_mul_top hm hf.degLe
  rw [hc, hf.coeff_eq_one, mul_one] at this
  exact this.symm

/-- Left multiplication by a monic element is injective. -/
theorem mul_ne_zero_of_monic_left {f : DiffPoly d} {n : ℕ} (hf : Monic d f n) {g : DiffPoly d}
    (hg : g ≠ 0) : f * g ≠ 0 := by
  obtain ⟨m, hm, hmne⟩ := exists_degLe_coeff_ne_zero hg
  intro hc
  apply hmne
  have := coeff_mul_top hf.degLe hm
  rw [hc, hf.coeff_eq_one, one_mul] at this
  exact this.symm

/-! ### `k[x; d]` is a domain when `k` is

`coeff_mul_top` is an *equality* (no twist to worry about), so the leading coefficients of two
nonzero elements multiply to the leading coefficient of the product — no zero divisors in `k`
survive. -/

/-- **`k[x; d]` has no zero divisors when `k` doesn't.** -/
theorem noZeroDivisors [NoZeroDivisors k] : NoZeroDivisors (DiffPoly d) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} hfg := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hf, hg⟩ := hcon
    obtain ⟨M, hM, hMne⟩ := exists_degLe_coeff_ne_zero hf
    obtain ⟨m, hm, hmne⟩ := exists_degLe_coeff_ne_zero hg
    have key := coeff_mul_top hM hm
    rw [hfg] at key
    exact mul_ne_zero hMne hmne key.symm

/-- **`k[x; d]` is a domain when `k` is.** -/
theorem isDomain [IsDomain k] : IsDomain (DiffPoly d) :=
  letI := noZeroDivisors (d := d) (k := k)
  NoZeroDivisors.to_isDomain _

theorem X_ne_zero [Nontrivial k] : (X d : DiffPoly d) ≠ 0 := fun h => by
  have := (monic_X_pow (d := d) 1).coeff_eq_one
  rw [pow_one, h] at this
  exact zero_ne_one (α := k) this

/-- **`X` is not a unit of `k[x; d]`.** If `X * h = 1` then, comparing top coefficients at degree
`1 + m` (`m` the top degree of `h`), `coeff h m = coeff 1 (1 + m) = 0` (`monic_one`), contradicting
`h`'s own top coefficient being nonzero. -/
theorem not_isUnit_X [Nontrivial k] : ¬ IsUnit (X d : DiffPoly d) := by
  rintro ⟨u, hu⟩
  have hux : (u : DiffPoly d) * (↑u⁻¹ : DiffPoly d) = 1 := u.mul_inv
  rw [hu] at hux
  set h : DiffPoly d := (↑u⁻¹ : DiffPoly d) with hhdef
  have hh0 : h ≠ 0 := fun hc => by rw [hc, mul_zero] at hux; exact zero_ne_one hux
  obtain ⟨m, hmdeg, hmne⟩ := exists_degLe_coeff_ne_zero hh0
  have hXdeg : DegLe d (X d) 1 := by
    have := degLe_X_pow (d := d) 1; rwa [pow_one] at this
  have hXcoeff : coeff d (X d) 1 = 1 := by
    have := coeff_X_pow_self (d := d) 1; rwa [pow_one] at this
  have key := coeff_mul_top hXdeg hmdeg
  rw [hux, hXcoeff, one_mul] at key
  have hone : coeff d (1 : DiffPoly d) (1 + m) = 0 :=
    degLe_iff.mp (monic_one (d := d)).degLe (1 + m) (by omega)
  rw [hone] at key
  exact hmne key.symm

/-! ### `k[x; d]` is never semisimple

`x^m ∈ R x^m \ R x^{m+1}`: any `g x^{m+1}` with `g ≠ 0` has a nonzero coefficient in degree
`> m`. -/

theorem X_pow_notMem_span_X_pow_succ [Nontrivial k] (m : ℕ) :
    (X d ^ m) ∉ Ideal.span {(X d ^ (m + 1) : DiffPoly d)} := by
  intro hmem
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 hmem
  rcases eq_or_ne g 0 with rfl | hgne
  · rw [zero_mul] at hg
    exact one_ne_zero ((coeff_X_pow_self (d := d) m).symm.trans (by rw [← hg]; rfl))
  · obtain ⟨M, hM, hMne⟩ := exists_degLe_coeff_ne_zero hgne
    apply hMne
    have hcoe := coeff_mul_top hM (degLe_X_pow (d := d) (m + 1))
    rw [hg, coeff_X_pow_self, mul_one] at hcoe
    rw [← hcoe]
    exact (degLe_X_pow (d := d) m) (M + (m + 1)) (by omega)

theorem span_X_pow_antitone (m : ℕ) :
    Ideal.span {(X d ^ (m + 1) : DiffPoly d)} ≤ Ideal.span {(X d ^ m : DiffPoly d)} := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact Ideal.mem_span_singleton'.2 ⟨X d, (pow_succ' (X d) m).symm⟩

/-- **`k[x; d]` is not semisimple**: `R ⊋ Rx ⊋ Rx² ⊋ ⋯` is a strictly descending chain of left
ideals, so `R` is not even left Artinian. -/
theorem not_isSemisimpleRing [Nontrivial k] (d : RingDerivation k) :
    ¬ IsSemisimpleRing (DiffPoly d) := by
  intro hss
  have hart : IsArtinianRing (DiffPoly d) := by
    have := hss
    infer_instance
  have := hart
  have hchain : ∀ m : ℕ, Ideal.span {(X d ^ (m + 1) : DiffPoly d)}
      < Ideal.span {(X d ^ m : DiffPoly d)} :=
    fun m => lt_of_le_of_ne (span_X_pow_antitone m) fun hc =>
      X_pow_notMem_span_X_pow_succ m (by
        rw [hc]; exact Ideal.subset_span (Set.mem_singleton _))
  have hanti : ∀ m n : ℕ, m ≤ n →
      Ideal.span {(X d ^ n : DiffPoly d)} ≤ Ideal.span {(X d ^ m : DiffPoly d)} := by
    intro m n hmn
    induction n with
    | zero => rw [Nat.le_zero.1 hmn]
    | succ n ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hmn) with h | h
        · exact le_trans (span_X_pow_antitone n) (ih (by omega))
        · rw [h]
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes
    (⟨fun m => (Ideal.span {(X d ^ m : DiffPoly d)} : (Ideal (DiffPoly d))ᵒᵈ),
      fun a b hab => hanti a b hab⟩ : ℕ →o (Ideal (DiffPoly d))ᵒᵈ)
  exact (hchain n).ne' (hn (n + 1) (by omega))

/-! ### A nonzero two-sided ideal over a simple `k` contains a monic element -/

/-- **Leading coefficients**: if `S` is a two-sided ideal of `k[x; d]` (given as a set closed
under the operations) containing a nonzero element, and `k` is simple, then `S` contains a monic
element. -/
theorem exists_monic_of_twoSided [IsSimpleRing k] (S : Set (DiffPoly d))
    (hzero : (0 : DiffPoly d) ∈ S)
    (hadd : ∀ a b : DiffPoly d, a ∈ S → b ∈ S → a + b ∈ S)
    (hneg : ∀ a : DiffPoly d, a ∈ S → -a ∈ S)
    (hleft : ∀ r a : DiffPoly d, a ∈ S → r * a ∈ S)
    (hright : ∀ r a : DiffPoly d, a ∈ S → a * r ∈ S)
    (hne : ∃ a ∈ S, a ≠ 0) : ∃ f ∈ S, ∃ n, Monic d f n := by
  classical
  -- the minimal degree of a nonzero element of `S`
  have hex : ∃ n, ∃ f ∈ S, f ≠ 0 ∧ DegLe d f n := by
    obtain ⟨a, haS, hane⟩ := hne
    obtain ⟨n, hn, -⟩ := exists_degLe_coeff_ne_zero hane
    exact ⟨n, a, haS, hane, hn⟩
  set n := Nat.find hex with hn
  obtain ⟨f₀, hf₀S, hf₀ne, hf₀deg⟩ := Nat.find_spec hex
  -- the `n`-th coefficient of such an `f₀` is nonzero, by minimality
  have hlead : ∀ f ∈ S, f ≠ 0 → DegLe d f n → coeff d f n ≠ 0 := by
    intro f hfS hfne hfdeg hc
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0] at hfdeg hc
      exact hfne (eq_zero_of_suppLe_zero hfdeg hc)
    · have hdeg' : DegLe d f (n - 1) := by
        intro j hj
        rcases eq_or_ne j n with rfl | hne
        · exact hc
        · exact hfdeg j (by omega)
      have hle := Nat.find_le (n := n - 1) (h := hex) ⟨f, hfS, hfne, hdeg'⟩
      rw [← hn] at hle
      omega
  -- the leading coefficients form a two-sided ideal of `k`
  set J : Set k := {a : k | ∃ f ∈ S, DegLe d f n ∧ coeff d f n = a} with hJ
  have hJzero : (0 : k) ∈ J := ⟨0, hzero, fun _ _ => rfl, rfl⟩
  have hJadd : ∀ {a b : k}, a ∈ J → b ∈ J → a + b ∈ J := by
    rintro a b ⟨f, hfS, hfd, rfl⟩ ⟨g, hgS, hgd, rfl⟩
    exact ⟨f + g, hadd _ _ hfS hgS, degLe_add hfd hgd, rfl⟩
  have hJneg : ∀ {a : k}, a ∈ J → -a ∈ J := by
    rintro a ⟨f, hfS, hfd, rfl⟩
    exact ⟨-f, hneg _ hfS, degLe_neg hfd, rfl⟩
  have hJleft : ∀ {b a : k}, a ∈ J → b * a ∈ J := by
    rintro b a ⟨f, hfS, hfd, rfl⟩
    refine ⟨C d b * f, hleft _ _ hfS, by simpa using degLe_mul (degLe_C b) hfd, ?_⟩
    have := coeff_mul_top (degLe_C (d := d) b) hfd
    rw [zero_add] at this
    rw [this, coeff_C, ite_eq_left rfl]
  have hJright : ∀ {b a : k}, a ∈ J → a * b ∈ J := by
    rintro b a ⟨f, hfS, hfd, rfl⟩
    refine ⟨f * C d b, hright _ _ hfS, by simpa using degLe_mul hfd (degLe_C b), ?_⟩
    have := coeff_mul_top hfd (degLe_C (d := d) b)
    rw [add_zero] at this
    rw [this, coeff_C, ite_eq_left rfl]
  set I : TwoSidedIdeal k :=
    TwoSidedIdeal.mk' J hJzero hJadd hJneg hJleft hJright with hI
  have hIne : I ≠ ⊥ := by
    intro hc
    have hmem : coeff d f₀ n ∈ I := by
      rw [hI, TwoSidedIdeal.mem_mk']
      exact ⟨f₀, hf₀S, hf₀deg, rfl⟩
    rw [hc, TwoSidedIdeal.mem_bot] at hmem
    exact hlead f₀ hf₀S hf₀ne hf₀deg hmem
  have hone : (1 : k) ∈ I := IsSimpleRing.one_mem_of_ne_bot I hIne
  rw [hI, TwoSidedIdeal.mem_mk'] at hone
  obtain ⟨f, hfS, hfd, hf1⟩ := hone
  exact ⟨f, hfS, n, ⟨hfd, hf1⟩⟩

end DiffPoly

end DartLean
