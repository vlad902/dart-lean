module

public import DartLean.RingProperties.P_69.Def
public import Mathlib.RingTheory.OreLocalization.OreSet
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# A domain of polynomial growth is an Ore domain

Let `k` be a field and `R` a `k`-algebra which is a domain.  Suppose `R` carries an exhaustive
filtration `V : ℕ → Submodule k R` by finite-dimensional subspaces (`1 ∈ V 0`,
`V m * V n ⊆ V (m+n)`, `⨆ n, V n = ⊤`) whose dimensions grow at most polynomially,
`finrank k (V n) ≤ C * (n+1)^d`.  Then `R` is a **left and right Ore domain**
(DART's `PROP_000069`, on both sides).

The argument is elementary and self-contained, in two steps.

* `DartLean.OreGrowth.linearIndependent_wordProd`: if `a b : R` are nonzero and the left ideals
  `Ra`, `Rb` meet only in `0`, then for every `N` the `2^N` products `w(a,b)` indexed by words
  `w : Fin N → Bool` are `k`-linearly independent.  Induction on `N`, splitting a word by its
  **last** letter: the part ending in `a` lies in `Ra`, the part ending in `b` in `Rb`, so both
  vanish, and `a` (resp. `b`) may be cancelled because `R` is a domain.

* `DartLean.OreGrowth.exists_mul_eq_mul_ne_zero`: with `a, b ∈ V m`, all `2^N` words of length
  `N` lie in `V (m*N)`, so `2^N ≤ finrank k (V (m*N)) ≤ C * (m*N+1)^d`, which fails for large `N`
  (`DartLean.OreGrowth.exists_poly_lt_two_pow`, proved by hand in `ℕ`).  Hence `Ra ∩ Rb ≠ 0` for
  all nonzero `a, b`, which is exactly the left Ore condition for the non-zero-divisors of a
  domain (`OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors`).

The right-hand statement is obtained by transporting the whole filtration along
`MulOpposite.op` (`DartLean.OreGrowth.PolyGrowth.op`): every hypothesis holds verbatim in `Rᵐᵒᵖ`
and `finrank` is preserved, so the same theorem applies.  The mirror of step 1 (split a word by
its **first** letter, from `aR ∩ bR = 0`) is likewise just step 1 applied inside `Rᵐᵒᵖ`.

The finite-dimensionality hypothesis `∀ n, Module.Finite k (V n)` cannot be dropped, even though
it looks implied by the bound: Mathlib's `finrank` is `0` on an infinite-dimensional space, so
without it the free algebra `k⟨x, y⟩` with `V n = ⊤` would satisfy every remaining hypothesis
while being a non-Ore domain.

This is the folklore result that a finitely generated domain of subexponential growth is an Ore
domain (usually stated in terms of Gelfand–Kirillov dimension); no reference has been verified
here, and the proof above owes nothing to one.

The intended use is a domain for which no PI-theoretic route is available, e.g. Bergman's ring
`RING_000086`.
-/

namespace DartLean

namespace OreGrowth

/-! ### An exponential eventually beats a polynomial -/

/-- A linear function is eventually dominated by `2 ^ t`. -/
theorem exists_add_mul_le_two_pow (a b : ℕ) : ∃ t : ℕ, a + b * t ≤ 2 ^ t := by
  have key : ∀ r : ℕ, (r + 1) * (r + 1) ≤ 2 ^ (2 * r) := by
    intro r
    have h1 : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
    calc (r + 1) * (r + 1) ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul h1 h1
      _ = 2 ^ (2 * r) := by rw [two_mul, pow_add]
  refine ⟨2 * (a + 2 * b + 1), le_trans ?_ (key (a + 2 * b + 1))⟩
  nlinarith

/-- A monomial `K * N ^ e` is eventually dominated by `2 ^ N`. -/
theorem exists_mul_pow_lt_two_pow (K e : ℕ) : ∃ N : ℕ, 1 ≤ N ∧ K * N ^ e < 2 ^ N := by
  obtain ⟨t, ht⟩ := exists_add_mul_le_two_pow (K + 1) e
  refine ⟨K + 1 + e * t, by omega, ?_⟩
  have hN : K + 1 + e * t ≤ 2 ^ t := ht
  calc K * (K + 1 + e * t) ^ e ≤ K * (2 ^ t) ^ e :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN e)
    _ < 2 ^ (K + 1) * (2 ^ t) ^ e := by
        have hpos : 0 < (2 ^ t) ^ e := by positivity
        have hlt : K < 2 ^ (K + 1) :=
          Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
        exact (Nat.mul_lt_mul_right hpos).mpr hlt
    _ = 2 ^ (K + 1 + e * t) := by rw [← pow_mul, ← pow_add, mul_comm t e]

/-- The form of the estimate used below: `C * (m * N + 1) ^ d < 2 ^ N` for some `N`. -/
theorem exists_poly_lt_two_pow (C d m : ℕ) : ∃ N : ℕ, C * (m * N + 1) ^ d < 2 ^ N := by
  obtain ⟨N, hN1, hN⟩ := exists_mul_pow_lt_two_pow (C * (m + 1) ^ d) d
  refine ⟨N, lt_of_le_of_lt ?_ hN⟩
  have hle : m * N + 1 ≤ (m + 1) * N := by nlinarith
  calc C * (m * N + 1) ^ d ≤ C * ((m + 1) * N) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle d)
    _ = C * (m + 1) ^ d * N ^ d := by rw [mul_pow, mul_assoc]

/-! ### Words in two letters -/

variable {k R : Type*} [Field k] [Ring R] [Algebra k R]

/-- The product `x_{w 0} * x_{w 1} * ⋯ * x_{w (N-1)}` where `x_false = a` and `x_true = b`. -/
def wordProd (a b : R) : ∀ {N : ℕ}, (Fin N → Bool) → R
  | 0, _ => 1
  | N + 1, w => wordProd a b (Fin.init w) * (if w (Fin.last N) then b else a)

@[simp] theorem wordProd_zero (a b : R) (w : Fin 0 → Bool) : wordProd a b w = 1 := rfl

@[simp] theorem wordProd_succ (a b : R) {N : ℕ} (w : Fin (N + 1) → Bool) :
    wordProd a b w = wordProd a b (Fin.init w) * (if w (Fin.last N) then b else a) := rfl

/-- Words of length `N + 1` are words of length `N` together with a last letter. -/
def snocEquiv (N : ℕ) : ((Fin N → Bool) × Bool) ≃ (Fin (N + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun w := (Fin.init w, w (Fin.last N))
  left_inv p := by simp
  right_inv w := by simp

@[simp] theorem snocEquiv_apply (N : ℕ) (p : (Fin N → Bool) × Bool) :
    snocEquiv N p = Fin.snoc p.1 p.2 := rfl

/-- **Step 1.**  If `a` and `b` are nonzero elements of a domain with `Ra ∩ Rb = 0`, then the
`2 ^ N` words of length `N` in `a` and `b` are linearly independent over `k`. -/
theorem linearIndependent_wordProd [IsDomain R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ x y : R, x * a + y * b = 0 → x * a = 0) (N : ℕ) :
    LinearIndependent k (fun w : Fin N → Bool => wordProd a b w) := by
  induction N with
  | zero =>
      rw [linearIndependent_unique_iff]
      simp
  | succ N ih =>
      rw [Fintype.linearIndependent_iff] at ih ⊢
      intro g hg
      have key : ∑ w : Fin (N + 1) → Bool, g w • wordProd a b w
          = (∑ w : Fin N → Bool, g (Fin.snoc w false) • wordProd a b w) * a
            + (∑ w : Fin N → Bool, g (Fin.snoc w true) • wordProd a b w) * b := by
        rw [← Equiv.sum_comp (snocEquiv N) (fun w => g w • wordProd a b w),
          Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Fintype.sum_bool]
        simp only [snocEquiv_apply, wordProd_succ, Fin.init_snoc, Fin.snoc_last,
          smul_mul_assoc]
        exact add_comm _ _
      rw [key] at hg
      set A := ∑ w : Fin N → Bool, g (Fin.snoc w false) • wordProd a b w with hA
      set B := ∑ w : Fin N → Bool, g (Fin.snoc w true) • wordProd a b w with hB
      have hAa : A * a = 0 := hab A B hg
      have hBb : B * b = 0 := by rw [hAa, zero_add] at hg; exact hg
      have hA0 : A = 0 := (mul_eq_zero.mp hAa).resolve_right ha
      have hB0 : B = 0 := (mul_eq_zero.mp hBb).resolve_right hb
      have h1 := ih (fun w => g (Fin.snoc w false)) hA0
      have h2 := ih (fun w => g (Fin.snoc w true)) hB0
      intro w
      cases hlast : w (Fin.last N) with
      | false =>
          have := h1 (Fin.init w)
          rwa [← hlast, Fin.snoc_init_self] at this
      | true =>
          have := h2 (Fin.init w)
          rwa [← hlast, Fin.snoc_init_self] at this

/-- **Step 1**, phrased with left ideals: if the left ideals generated by two nonzero elements
of a domain meet only in `0`, the words in those two elements are linearly independent. -/
theorem linearIndependent_words_of_inter_eq_bot [IsDomain R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : Submodule.span R {a} ⊓ Submodule.span R {b} = ⊥) (N : ℕ) :
    LinearIndependent k (fun w : Fin N → Bool => wordProd a b w) := by
  refine linearIndependent_wordProd ha hb (fun x y hxy => ?_) N
  have hmem : x * a ∈ Submodule.span R {a} ⊓ Submodule.span R {b} := by
    refine ⟨Submodule.mem_span_singleton.mpr ⟨x, rfl⟩, ?_⟩
    refine Submodule.mem_span_singleton.mpr ⟨-y, ?_⟩
    have : x * a = -(y * b) := eq_neg_of_add_eq_zero_left hxy
    rw [smul_eq_mul, neg_mul, ← this]
  rw [hab] at hmem
  simpa using hmem

/-! ### Polynomially growing filtrations -/

/-- A filtration of the `k`-algebra `R` by finite-dimensional subspaces of polynomially bounded
dimension.  This is exactly the data needed for `nonempty_oreSet`. -/
structure PolyGrowth (k R : Type*) [Field k] [Ring R] [Algebra k R] where
  /-- The filtration. -/
  V : ℕ → Submodule k R
  /-- The filtration is increasing. -/
  monotone : Monotone V
  /-- `1` lies in the bottom piece. -/
  one_mem : (1 : R) ∈ V 0
  /-- The filtration is multiplicative. -/
  mul_mem : ∀ (m n : ℕ), ∀ x ∈ V m, ∀ y ∈ V n, x * y ∈ V (m + n)
  /-- The filtration is exhaustive. -/
  iSup_eq_top : ⨆ n, V n = ⊤
  /-- Each piece is finite-dimensional. -/
  finite : ∀ n, Module.Finite k (V n)
  /-- The constant in the growth bound. -/
  bound : ℕ
  /-- The degree in the growth bound. -/
  deg : ℕ
  /-- The growth bound. -/
  finrank_le : ∀ n, Module.finrank k (V n) ≤ bound * (n + 1) ^ deg

namespace PolyGrowth

variable (G : PolyGrowth k R)

theorem exists_mem (x : R) : ∃ n, x ∈ G.V n := by
  have : x ∈ ⨆ n, G.V n := by rw [G.iSup_eq_top]; trivial
  exact (Submodule.mem_iSup_of_directed _ (G.monotone.directed_le)).mp this

theorem wordProd_mem {a b : R} {m : ℕ} (ha : a ∈ G.V m) (hb : b ∈ G.V m) :
    ∀ (N : ℕ) (w : Fin N → Bool), wordProd a b w ∈ G.V (m * N) := by
  intro N
  induction N with
  | zero => intro w; simpa using G.one_mem
  | succ N ih =>
      intro w
      rw [wordProd_succ, Nat.mul_succ]
      refine G.mul_mem _ _ _ (ih _) _ ?_
      cases w (Fin.last N) <;> simpa using ‹_›

end PolyGrowth

/-- **Step 2.**  In a domain with a polynomially growing filtration, the left ideals generated by
two nonzero elements meet nontrivially. -/
theorem exists_mul_eq_mul_ne_zero [IsDomain R] (G : PolyGrowth k R) {a b : R}
    (ha : a ≠ 0) (hb : b ≠ 0) : ∃ x y : R, x * a = y * b ∧ x * a ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hab : ∀ x y : R, x * a + y * b = 0 → x * a = 0 := by
    intro x y hxy
    refine hcon x (-y) ?_
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left hxy
  obtain ⟨ma, hma⟩ := G.exists_mem a
  obtain ⟨mb, hmb⟩ := G.exists_mem b
  set m := max ma mb
  have ham : a ∈ G.V m := G.monotone (le_max_left ma mb) hma
  have hbm : b ∈ G.V m := G.monotone (le_max_right ma mb) hmb
  have hcard : ∀ N : ℕ, 2 ^ N ≤ Module.finrank k (G.V (m * N)) := by
    intro N
    have hli : LinearIndependent k
        (fun w : Fin N → Bool => (⟨wordProd a b w, G.wordProd_mem ham hbm N w⟩ : G.V (m * N))) := by
      refine LinearIndependent.of_comp (G.V (m * N)).subtype ?_
      exact linearIndependent_wordProd ha hb hab N
    have := G.finite (m * N)
    have hc := hli.fintype_card_le_finrank
    simpa using hc
  obtain ⟨N, hN⟩ := exists_poly_lt_two_pow G.bound G.deg m
  exact absurd ((hcard N).trans (G.finrank_le (m * N))) (not_le.mpr hN)

/-- **Step 3.**  A domain with a polynomially growing filtration is a left Ore domain. -/
theorem nonempty_oreSet [IsDomain R] (G : PolyGrowth k R) :
    Nonempty (OreLocalization.OreSet (nonZeroDivisors R)) := by
  rw [OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors]
  intro r s
  rcases eq_or_ne r 0 with rfl | hr
  · exact ⟨0, 1, by simp⟩
  · obtain ⟨x, y, hxy, hne⟩ :=
      exists_mul_eq_mul_ne_zero G hr (mem_nonZeroDivisors_iff_ne_zero.mp s.property)
    have hx : x ≠ 0 := by rintro rfl; simp at hne
    exact ⟨y, ⟨x, mem_nonZeroDivisors_iff_ne_zero.mpr hx⟩, hxy⟩

namespace PolyGrowth

/-- The mirror filtration on `Rᵐᵒᵖ`. -/
noncomputable def op (G : PolyGrowth k R) : PolyGrowth k Rᵐᵒᵖ where
  V n := (G.V n).map (MulOpposite.opLinearEquiv k : R ≃ₗ[k] Rᵐᵒᵖ).toLinearMap
  monotone _ _ h := Submodule.map_mono (G.monotone h)
  one_mem := ⟨1, G.one_mem, rfl⟩
  mul_mem m n x hx y hy := by
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    refine ⟨y₀ * x₀, ?_, rfl⟩
    rw [add_comm m n]
    exact G.mul_mem n m y₀ hy₀ x₀ hx₀
  iSup_eq_top := by
    rw [← Submodule.map_iSup, G.iSup_eq_top, Submodule.map_top]
    exact LinearEquiv.range (MulOpposite.opLinearEquiv k : R ≃ₗ[k] Rᵐᵒᵖ)
  finite n := by
    have := G.finite n
    exact Module.Finite.equiv
      ((MulOpposite.opLinearEquiv k : R ≃ₗ[k] Rᵐᵒᵖ).submoduleMap (G.V n))
  bound := G.bound
  deg := G.deg
  finrank_le n := by
    have := G.finite n
    rw [← ((MulOpposite.opLinearEquiv k : R ≃ₗ[k] Rᵐᵒᵖ).submoduleMap (G.V n)).finrank_eq]
    exact G.finrank_le n

end PolyGrowth

end OreGrowth

open OreGrowth in
/-- **A domain of polynomial growth is a left Ore domain.** -/
theorem nonempty_oreSet_of_polyGrowth {k R : Type*} [Field k] [Ring R] [Algebra k R] [IsDomain R]
    (V : ℕ → Submodule k R) (hmono : Monotone V) (hone : (1 : R) ∈ V 0)
    (hmul : ∀ (m n : ℕ), ∀ x ∈ V m, ∀ y ∈ V n, x * y ∈ V (m + n))
    (hsup : ⨆ n, V n = ⊤) (hfin : ∀ n, Module.Finite k (V n)) (C d : ℕ)
    (hfinrank : ∀ n, Module.finrank k (V n) ≤ C * (n + 1) ^ d) :
    Nonempty (OreLocalization.OreSet (nonZeroDivisors R)) :=
  nonempty_oreSet ⟨V, hmono, hone, hmul, hsup, hfin, C, d, hfinrank⟩

open OreGrowth in
/-- **A domain of polynomial growth is a left and right Ore domain**, i.e. it satisfies DART's
`PROP_000069` on both sides. -/
theorem P_69_of_polyGrowth {k : Type*} {R : Type u} [Field k] [Ring R] [Algebra k R] [IsDomain R]
    (V : ℕ → Submodule k R) (hmono : Monotone V) (hone : (1 : R) ∈ V 0)
    (hmul : ∀ (m n : ℕ), ∀ x ∈ V m, ∀ y ∈ V n, x * y ∈ V (m + n))
    (hsup : ⨆ n, V n = ⊤) (hfin : ∀ n, Module.Finite k (V n)) (C d : ℕ)
    (hfinrank : ∀ n, Module.finrank k (V n) ≤ C * (n + 1) ^ d) :
    P_69.left R ∧ P_69.right R :=
  let G : PolyGrowth k R := ⟨V, hmono, hone, hmul, hsup, hfin, C, d, hfinrank⟩
  ⟨⟨‹IsDomain R›, nonempty_oreSet G⟩, ⟨inferInstance, nonempty_oreSet G.op⟩⟩

/-- A sanity check on the shape of the API: a field is (trivially) a left and right Ore domain,
via the constant filtration. -/
example (k : Type) [Field k] : P_69.left k ∧ P_69.right k :=
  P_69_of_polyGrowth (k := k) (R := k) (fun _ => ⊤) (fun _ _ _ => le_rfl) trivial
    (fun _ _ _ _ _ _ => trivial) (by simp) (fun _ => inferInstance) 1 0 (fun n => by simp)

end DartLean
