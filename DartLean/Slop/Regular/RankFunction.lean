module

public import DartLean.Slop.Regular.VonNeumannRegular
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# Rank functions on regular rings (Goodearl, *Von Neumann Regular Rings*, ch. 16, 19.7)

K. R. Goodearl, *Von Neumann Regular Rings*, Pitman 1979, ch. 16 (p. 226): a **pseudo-rank
function** on a regular ring `R` is a map `N : R → [0, 1]` with

  (a) `N 1 = 1`, (b) `N (x y) ≤ N x` and `N (x y) ≤ N y`,
  (c) `N (e + f) = N e + N f` for orthogonal idempotents `e, f`;

it is a **rank function** if moreover (d) `N x = 0 → x = 0`.

* `PseudoRankFunction R` bundles (a)–(c), nonnegativity, *and* subadditivity
  `N (x + y) ≤ N x + N y`.  For regular rings the last is Goodearl's 16.1(d), which we prove
  ring-theoretically in `add_le_of_regular` (so `PseudoRankFunction.ofRegular` builds one from
  Goodearl's axioms alone); it is carried as a field so that the `N`-metric and the
  `N`-completion (`DartLean/Slop/Regular/RankFunctionCompletion.lean`) make sense without a
  regularity hypothesis in instance position.
* `PseudoRankFunction.IsRankFunction` is axiom (d).
* `PseudoRankFunction.op` — the same function on `Rᵐᵒᵖ` (the axioms are left-right symmetric).
* `PseudoRankFunction.IsNComplete` — every `N`-Cauchy sequence converges in the `N`-metric
  `d(x, y) = N (x - y)` (stated without installing a metric instance).
* **Goodearl, Theorem 19.7** (p. 285), in the form used for completions:
  `PseudoRankFunction.injective` — a regular ring with a rank function which is complete in the
  `N`-metric is left self-injective (`Module.Injective R R`), and `injective_op` gives the
  right-hand version.  Goodearl's proof uses 16.12 (essential countable direct sums of
  idempotent-generated ideals) and nonsingularity; we use instead a sup-of-ranks argument that
  needs neither: take idempotents `E₀ ≤ E₁ ≤ ⋯` in the left ideal `J` whose ranks increase to
  `s = sup {N e | e ∈ J idempotent}`; for `j ∈ J` the element `j (1 - Eₙ)` then has rank
  `≤ s - N Eₙ → 0`, and `x = lim g(Eₙ)` represents `g : J → R`.
* `PseudoRankFunction.isDedekindFinite` — a ring with a rank function is directly finite.
-/

namespace DartLean

universe u

/-- **Goodearl, ch. 16** (p. 226): a pseudo-rank function, together with the subadditivity
`add_le'` (Goodearl 16.1(d), automatic on regular rings: `PseudoRankFunction.ofRegular`). -/
structure PseudoRankFunction (R : Type u) [Ring R] where
  /-- The function `N : R → ℝ`. -/
  toFun : R → ℝ
  nonneg' : ∀ x, 0 ≤ toFun x
  map_one' : toFun 1 = 1
  mul_le_left' : ∀ x y, toFun (x * y) ≤ toFun x
  mul_le_right' : ∀ x y, toFun (x * y) ≤ toFun y
  add_of_orthogonal' : ∀ {e f : R}, IsIdempotentElem e → IsIdempotentElem f → e * f = 0 →
    f * e = 0 → toFun (e + f) = toFun e + toFun f
  add_le' : ∀ x y, toFun (x + y) ≤ toFun x + toFun y

namespace PseudoRankFunction

variable {R : Type u} [Ring R]

instance : CoeFun (PseudoRankFunction R) (fun _ ↦ R → ℝ) := ⟨PseudoRankFunction.toFun⟩

/-- **Goodearl 16.1(d)**, ring-theoretically: in a regular ring, Goodearl's axioms (b), (c)
imply subadditivity.  With `e = x z` (`e R = x R`), `g` an idempotent generator of
`(1 - e) y R` and `h = g (1 - e)`, the idempotents `e`, `h` are orthogonal and `e + h` is a left
unit for `x + y`. -/
theorem add_le_of_regular (hreg : IsVonNeumannRegular R) (N : R → ℝ)
    (mul_le_left : ∀ x y, N (x * y) ≤ N x) (mul_le_right : ∀ x y, N (x * y) ≤ N y)
    (add_orth : ∀ {e f : R}, IsIdempotentElem e → IsIdempotentElem f → e * f = 0 →
      f * e = 0 → N (e + f) = N e + N f) (x y : R) : N (x + y) ≤ N x + N y := by
  obtain ⟨z, hz⟩ := hreg x
  set e := x * z with he_def
  have hex : e * x = x := by rw [he_def, ← hz]
  have he : IsIdempotentElem e := by
    change x * z * (x * z) = x * z
    rw [← mul_assoc, ← hz]
  set u := (1 - e) * y with hu_def
  obtain ⟨w, hw⟩ := hreg u
  set g := u * w with hg_def
  have h1e : IsIdempotentElem (1 - e) := he.one_sub
  have hgu : g * u = u := by rw [hg_def, ← hw]
  have heg : (1 - e) * g = g := by
    rw [hg_def, hu_def, ← mul_assoc, ← mul_assoc, h1e.eq]
  have heg0 : e * g = 0 := by
    have : g - e * g = g := by rw [← one_sub_mul]; exact heg
    have h2 : g - e * g - g = 0 := by rw [this, sub_self]
    rw [sub_sub_cancel_left, neg_eq_zero] at h2
    exact h2
  set h := g * (1 - e) with hh_def
  have hh : IsIdempotentElem h := by
    change g * (1 - e) * (g * (1 - e)) = g * (1 - e)
    have hgg : g * g = g := by
      rw [show g * g = g * u * w by simp only [hg_def, mul_assoc], hgu, hg_def]
    rw [mul_assoc, ← mul_assoc (1 - e), heg, ← mul_assoc, hgg]
  have heh : e * h = 0 := by rw [hh_def, ← mul_assoc, heg0, zero_mul]
  have hhe : h * e = 0 := by rw [hh_def, mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
  have hsum : (e + h) * (x + y) = x + y := by
    have hx : h * x = 0 := by rw [← hex, ← mul_assoc, hhe, zero_mul]
    have hy : h * y = u := by rw [hh_def, mul_assoc, ← hu_def, hgu]
    rw [mul_add, add_mul, add_mul, hex, hx, hy, hu_def, add_zero, sub_mul, one_mul]
    abel
  calc N (x + y) = N ((e + h) * (x + y)) := by rw [hsum]
    _ ≤ N (e + h) := mul_le_left _ _
    _ = N e + N h := add_orth he hh heh hhe
    _ ≤ N x + N y := by
        refine add_le_add (mul_le_left _ _) ?_
        calc N h ≤ N g := mul_le_left _ _
          _ ≤ N u := mul_le_left _ _
          _ ≤ N y := mul_le_right _ _

/-- A pseudo-rank function from Goodearl's axioms (a)–(c) on a regular ring. -/
def ofRegular (hreg : IsVonNeumannRegular R) (N : R → ℝ) (nonneg : ∀ x, 0 ≤ N x)
    (map_one : N 1 = 1) (mul_le_left : ∀ x y, N (x * y) ≤ N x)
    (mul_le_right : ∀ x y, N (x * y) ≤ N y)
    (add_orth : ∀ {e f : R}, IsIdempotentElem e → IsIdempotentElem f → e * f = 0 →
      f * e = 0 → N (e + f) = N e + N f) : PseudoRankFunction R where
  toFun := N
  nonneg' := nonneg
  map_one' := map_one
  mul_le_left' := mul_le_left
  mul_le_right' := mul_le_right
  add_of_orthogonal' := add_orth
  add_le' := add_le_of_regular hreg N mul_le_left mul_le_right add_orth

variable (N : PseudoRankFunction R)

theorem nonneg (x : R) : 0 ≤ N x := N.nonneg' x
@[simp] theorem map_one : N 1 = 1 := N.map_one'
theorem mul_le_left (x y : R) : N (x * y) ≤ N x := N.mul_le_left' x y
theorem mul_le_right (x y : R) : N (x * y) ≤ N y := N.mul_le_right' x y
theorem add_le (x y : R) : N (x + y) ≤ N x + N y := N.add_le' x y
theorem add_of_orthogonal {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : e * f = 0) (hfe : f * e = 0) : N (e + f) = N e + N f :=
  N.add_of_orthogonal' he hf hef hfe

@[simp] theorem map_zero : N 0 = 0 := by
  have := N.add_of_orthogonal (IsIdempotentElem.zero) (IsIdempotentElem.zero) (mul_zero 0)
    (mul_zero 0)
  rw [add_zero] at this
  linarith

theorem le_one (x : R) : N x ≤ 1 := by
  simpa using N.mul_le_right x 1

theorem map_neg (x : R) : N (-x) = N x := by
  refine le_antisymm ?_ ?_
  · simpa using N.mul_le_left x (-1)
  · simpa using N.mul_le_left (-x) (-1)

theorem sub_comm (x y : R) : N (x - y) = N (y - x) := by
  rw [← neg_sub, map_neg]

theorem sub_le (x y : R) : N (x - y) ≤ N x + N y := by
  simpa [sub_eq_add_neg, map_neg] using N.add_le x (-y)

theorem sub_le_sub (x y z : R) : N (x - z) ≤ N (x - y) + N (y - z) := by
  simpa using N.add_le (x - y) (y - z)

/-- `|N x - N y| ≤ N (x - y)`. -/
theorem abs_sub_le (x y : R) : |N x - N y| ≤ N (x - y) := by
  rw [abs_sub_le_iff]
  constructor
  · have := N.add_le (x - y) y
    rw [sub_add_cancel] at this
    linarith
  · have := N.add_le (y - x) x
    rw [sub_add_cancel, sub_comm] at this
    linarith

/-- For orthogonal idempotents, `N` of the difference `f - e` of idempotents `e ≤ f`. -/
theorem sub_of_le {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : e * f = e) (hfe : f * e = e) : N (f - e) = N f - N e := by
  have hd : IsIdempotentElem (f - e) := by
    change (f - e) * (f - e) = f - e
    rw [sub_mul, mul_sub, mul_sub, hf.eq, he.eq, hfe, hef]; abel
  have h := N.add_of_orthogonal he hd (by rw [mul_sub, hef, he.eq, sub_self])
    (by rw [sub_mul, hfe, he.eq, sub_self])
  rw [add_sub_cancel] at h
  linarith

/-- Axiom (d): `N` is a **rank function**. -/
def IsRankFunction : Prop := ∀ x : R, N x = 0 → x = 0

/-- The same pseudo-rank function on the opposite ring. -/
def op : PseudoRankFunction Rᵐᵒᵖ where
  toFun x := N x.unop
  nonneg' _ := N.nonneg _
  map_one' := N.map_one
  mul_le_left' _ _ := N.mul_le_right _ _
  mul_le_right' _ _ := N.mul_le_left _ _
  add_of_orthogonal' {e f} he hf hef hfe := by
    have he' : IsIdempotentElem e.unop := by
      simpa [IsIdempotentElem] using congrArg MulOpposite.unop he.eq
    have hf' : IsIdempotentElem f.unop := by
      simpa [IsIdempotentElem] using congrArg MulOpposite.unop hf.eq
    exact N.add_of_orthogonal he' hf' (by simpa using congrArg MulOpposite.unop hfe)
      (by simpa using congrArg MulOpposite.unop hef)
  add_le' _ _ := N.add_le _ _

@[simp] theorem op_apply (x : Rᵐᵒᵖ) : N.op x = N x.unop := rfl

theorem IsRankFunction.op {N : PseudoRankFunction R} (hN : N.IsRankFunction) :
    N.op.IsRankFunction := fun _ hx ↦ MulOpposite.unop_injective (hN _ hx)

theorem isVonNeumannRegular_op (hreg : IsVonNeumannRegular R) : IsVonNeumannRegular Rᵐᵒᵖ := by
  intro a
  obtain ⟨y, hy⟩ := hreg a.unop
  exact ⟨MulOpposite.op y, MulOpposite.unop_injective (by simpa [mul_assoc] using hy)⟩

/-- Completeness in the `N`-metric `d(x, y) = N (x - y)`: every `N`-Cauchy sequence converges. -/
def IsNComplete : Prop :=
  ∀ a : ℕ → R, (∀ ε > 0, ∃ m, ∀ p ≥ m, ∀ q ≥ m, N (a p - a q) < ε) →
    ∃ x, Filter.Tendsto (fun n ↦ N (a n - x)) Filter.atTop (nhds 0)

theorem IsNComplete.op {N : PseudoRankFunction R} (hc : N.IsNComplete) : N.op.IsNComplete := by
  intro a ha
  obtain ⟨x, hx⟩ := hc (fun n ↦ (a n).unop) ha
  exact ⟨MulOpposite.op x, hx⟩

/-- A metric complete space whose metric is the `N`-metric is `N`-complete. -/
theorem isNComplete_of_completeSpace [PseudoMetricSpace R] [CompleteSpace R]
    (hd : ∀ x y : R, dist x y = N (x - y)) : N.IsNComplete := by
  intro a ha
  have hC : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := ha ε hε
    exact ⟨m, fun p hp q hq ↦ by rw [hd]; exact hm p hp q hq⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨x, ?_⟩
  have := (tendsto_iff_dist_tendsto_zero.mp hx)
  simpa [hd] using this

/-! ## Direct finiteness -/

/-- A ring with a rank function is directly (Dedekind) finite: if `a b = 1` then `b a` is an
idempotent of rank `1`, so `1 - b a` has rank `0`. -/
theorem isDedekindFinite {N : PseudoRankFunction R} (hN : N.IsRankFunction) :
    IsDedekindFiniteMonoid R := by
  refine ⟨fun {a b} hab ↦ ?_⟩
  have hf : IsIdempotentElem (b * a) := by
    change b * a * (b * a) = b * a
    rw [mul_assoc, ← mul_assoc a, hab, one_mul]
  have h1 : N 1 ≤ N (b * a) := by
    calc N 1 = N (a * (b * a) * b) := by
          rw [mul_assoc, mul_assoc, hab, mul_one, hab]
      _ ≤ N (a * (b * a)) := N.mul_le_left _ _
      _ ≤ N (b * a) := N.mul_le_right _ _
  have h2 := N.add_of_orthogonal hf hf.one_sub (by rw [mul_sub, mul_one, hf.eq, sub_self])
    (by rw [sub_mul, one_mul, hf.eq, sub_self])
  rw [add_sub_cancel, map_one] at h2
  have h3 : N (1 - b * a) = 0 := le_antisymm (by rw [map_one] at h1; linarith) (N.nonneg _)
  exact (sub_eq_zero.mp (hN _ h3)).symm

/-! ## Goodearl 19.7: complete regular rings with a rank function are self-injective -/

section Injective

variable {N}

/-- **Orthogonal enlargement.**  If `E` is idempotent and `y E = 0`, there is an idempotent
`h = c y` (so `h` lies in every left ideal containing `y`) orthogonal to `E` with `N y ≤ N h`. -/
theorem exists_orthogonal_ge (hreg : IsVonNeumannRegular R) {E y : R} (hE : IsIdempotentElem E)
    (hy : y * E = 0) :
    ∃ c : R, IsIdempotentElem (c * y) ∧ E * (c * y) = 0 ∧ c * y * E = 0 ∧ N y ≤ N (c * y) := by
  obtain ⟨z, hz⟩ := hreg y
  set q := z * y with hq
  have hqq : q * q = q := by rw [hq, mul_assoc, ← mul_assoc y, ← hz]
  have hqE : q * E = 0 := by rw [hq, mul_assoc, hy, mul_zero]
  have hq1E : q * (1 - E) = q := by rw [mul_sub, mul_one, hqE, sub_zero]
  have hcy : (1 - E) * z * y = (1 - E) * q := by rw [hq, mul_assoc]
  refine ⟨(1 - E) * z, ?_, ?_, ?_, ?_⟩
  · rw [hcy]
    change (1 - E) * q * ((1 - E) * q) = (1 - E) * q
    rw [mul_assoc, ← mul_assoc q, hq1E, hqq]
  · rw [hcy, ← mul_assoc, mul_sub, mul_one, hE.eq, sub_self, zero_mul]
  · rw [hcy, mul_assoc, hqE, mul_zero]
  · rw [hcy]
    calc N y = N (y * q) := by rw [hq, ← mul_assoc, ← hz]
      _ ≤ N q := N.mul_le_right _ _
      _ = N (q * ((1 - E) * q)) := by rw [← mul_assoc, hq1E, hqq]
      _ ≤ N ((1 - E) * q) := N.mul_le_right _ _

/-- **Goodearl, Theorem 19.7** (p. 285), left-handed: a regular ring with a rank function which
is complete in its `N`-metric is left self-injective. -/
theorem injective (hN : N.IsRankFunction) (hreg : IsVonNeumannRegular R) (hc : N.IsNComplete) :
    Module.Injective R R := by
  refine Module.Baer.injective fun I g ↦ ?_
  -- the supremum of the ranks of idempotents in `I`
  set S : Set ℝ := {t | ∃ e ∈ I, IsIdempotentElem e ∧ N e = t} with hS
  have hS0 : (0 : ℝ) ∈ S := ⟨0, I.zero_mem, IsIdempotentElem.zero, N.map_zero⟩
  have hSb : BddAbove S := ⟨1, by rintro _ ⟨e, -, -, rfl⟩; exact N.le_one e⟩
  set s := sSup S with hs
  have hle : ∀ e ∈ I, IsIdempotentElem e → N e ≤ s := fun e he hi ↦ le_csSup hSb ⟨e, he, hi, rfl⟩
  have happ : ∀ n : ℕ, ∃ e ∈ I, IsIdempotentElem e ∧ s - 1 / (n + 1) < N e := by
    intro n
    have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
    obtain ⟨_, ⟨e, heI, hei, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩
      (show s - 1 / (n + 1) < s by linarith)
    exact ⟨e, heI, hei, hlt⟩
  choose G hGI hGi hGN using happ
  -- the join step
  have hjoin : ∀ (n : ℕ) (E : R), E ∈ I → IsIdempotentElem E → ∃ h : R, h ∈ I ∧
      IsIdempotentElem h ∧ E * h = 0 ∧ h * E = 0 ∧ N (G n) ≤ N E + N h := by
    intro n E hEI hE
    obtain ⟨c, hci, hc1, hc2, hcN⟩ := exists_orthogonal_ge (N := N) hreg hE
      (y := G n * (1 - E)) (by rw [mul_assoc, sub_mul, one_mul, hE.eq, sub_self, mul_zero])
    refine ⟨c * (G n * (1 - E)), ?_, hci, hc1, hc2, ?_⟩
    · refine I.mul_mem_left c ?_
      rw [mul_sub, mul_one]
      exact I.sub_mem (hGI n) (I.mul_mem_left _ hEI)
    · calc N (G n) = N (G n * E + G n * (1 - E)) := by rw [← mul_add, add_sub_cancel, mul_one]
        _ ≤ N (G n * E) + N (G n * (1 - E)) := N.add_le _ _
        _ ≤ N E + N (c * (G n * (1 - E))) := add_le_add (N.mul_le_right _ _) hcN
  choose H hHI hHi hEH hHE hHN using hjoin
  let seq : ℕ → {E : R // E ∈ I ∧ IsIdempotentElem E} := fun n ↦ Nat.rec
    ⟨0, I.zero_mem, IsIdempotentElem.zero⟩
    (fun n p ↦ ⟨p.val + H n p.val p.property.1 p.property.2, I.add_mem p.property.1 (hHI _ _ _ _),
      IsIdempotentElem.add (p.property.2) (hHi _ _ _ _) (by
        rw [hEH, hHE, add_zero])⟩) n
  set E : ℕ → R := fun n ↦ (seq n).val with hE_def
  have hEI : ∀ n, E n ∈ I := fun n ↦ (seq n).property.1
  have hEi : ∀ n, IsIdempotentElem (E n) := fun n ↦ (seq n).property.2
  have hsucc : ∀ n, E (n + 1) = E n + H n (E n) (hEI n) (hEi n) := fun n ↦ rfl
  -- monotonicity: `E m * E n = E n = E n * E m` for `n ≤ m`
  have hmono : ∀ n m, n ≤ m → E m * E n = E n ∧ E n * E m = E n := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨(hEi n).eq, (hEi n).eq⟩
    | succ m hm ih =>
        rw [hsucc]
        constructor
        · rw [add_mul, ih.1, ← ih.1, ← mul_assoc, hHE, zero_mul, add_zero]
        · rw [mul_add, ih.2, ← ih.2, mul_assoc, hEH, mul_zero, add_zero]
  have hNsub : ∀ n m, n ≤ m → N (E m - E n) = N (E m) - N (E n) := fun n m h ↦
    N.sub_of_le (hEi n) (hEi m) (hmono n m h).2 (hmono n m h).1
  have hNmono : ∀ n m, n ≤ m → N (E n) ≤ N (E m) := fun n m h ↦ by
    have := hNsub n m h; have := N.nonneg (E m - E n); linarith
  have hNs : ∀ n, N (E n) ≤ s := fun n ↦ hle _ (hEI n) (hEi n)
  have hgap : ∀ ε > 0, ∃ M, ∀ n ≥ M, s - N (E n) < ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨M + 1, fun n hn ↦ ?_⟩
    have h1 : N (G M) ≤ N (E (M + 1)) := by
      rw [hsucc, N.add_of_orthogonal (hEi M) (hHi _ _ _ _) (hEH _ _ _ _) (hHE _ _ _ _)]
      exact hHN _ _ _ _
    have h2 := hGN M
    have h3 := hNmono _ _ hn
    linarith
  -- `N (g y) ≤ N y`
  have hgle : ∀ (y : R) (hy : y ∈ I), N (g ⟨y, hy⟩) ≤ N y := by
    intro y hy
    obtain ⟨z, hz⟩ := hreg y
    have hp : z * y ∈ I := I.mul_mem_left z hy
    have : (⟨y, hy⟩ : I) = y • (⟨z * y, hp⟩ : I) := Subtype.ext (by
      change y = y * (z * y); rw [← mul_assoc, ← hz])
    rw [this, map_smul, smul_eq_mul]
    exact N.mul_le_left _ _
  set X : ℕ → R := fun n ↦ g ⟨E n, hEI n⟩ with hX_def
  have hXsub : ∀ n m, n ≤ m → N (X m - X n) ≤ s - N (E n) := by
    intro n m h
    have : X m - X n = g ⟨E m - E n, I.sub_mem (hEI m) (hEI n)⟩ := by
      rw [hX_def, ← map_sub]; rfl
    rw [this]
    refine (hgle _ _).trans ?_
    rw [hNsub n m h]
    linarith [hNs m]
  obtain ⟨x, hx⟩ := hc X (by
    intro ε hε
    obtain ⟨M, hM⟩ := hgap ε hε
    refine ⟨M, fun p hp q hq ↦ ?_⟩
    rcases le_total p q with h | h
    · rw [N.sub_comm]; exact (hXsub p q h).trans_lt (hM p hp)
    · exact (hXsub q p h).trans_lt (hM q hq))
  -- `E n * x = X n`
  have hEx : ∀ n, E n * x = X n := by
    intro n
    have hXm : ∀ m, n ≤ m → E n * X m = X n := by
      intro m h
      change E n * g ⟨E m, hEI m⟩ = g ⟨E n, hEI n⟩
      rw [← smul_eq_mul, ← map_smul]
      congr 1
      exact Subtype.ext (hmono n m h).2
    have hle0 : N (E n * x - X n) ≤ 0 := by
      refine ge_of_tendsto hx (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩)
      rw [← hXm m hm, ← mul_sub, N.sub_comm]
      exact N.mul_le_right _ _
    exact sub_eq_zero.mp (hN _ (le_antisymm hle0 (N.nonneg _)))
  refine ⟨LinearMap.toSpanSingleton R R x, fun j hj ↦ ?_⟩
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul]
  -- `N (g j - j x) ≤ 2 (s - N (E n))` for every `n`
  have hbound : ∀ n, N (g ⟨j, hj⟩ - j * x) ≤ 2 * (s - N (E n)) := by
    intro n
    set y := j * (1 - E n) with hy_def
    have hyI : y ∈ I := by
      rw [hy_def, mul_sub, mul_one]; exact I.sub_mem hj (I.mul_mem_left _ (hEI n))
    have hyE : y * E n = 0 := by rw [hy_def, mul_assoc, sub_mul, one_mul, (hEi n).eq, sub_self,
      mul_zero]
    obtain ⟨c, hci, hc1, hc2, hcN⟩ := exists_orthogonal_ge (N := N) hreg (hEi n) hyE
    have hyN : N y ≤ s - N (E n) := by
      have hsum := N.add_of_orthogonal (hEi n) hci hc1 hc2
      have := hle _ (I.add_mem (hEI n) (I.mul_mem_left c hyI)) ((hEi n).add hci (by
        rw [hc1, hc2, add_zero]))
      linarith
    have hsplit : (⟨j, hj⟩ : I) = j • (⟨E n, hEI n⟩ : I) + ⟨y, hyI⟩ := Subtype.ext (by
      change j = j * E n + j * (1 - E n); rw [← mul_add, add_sub_cancel, mul_one])
    have hdiff : g ⟨j, hj⟩ - j * x = g ⟨y, hyI⟩ - y * x := by
      rw [hsplit, map_add, map_smul, smul_eq_mul]
      change j * X n + g ⟨y, hyI⟩ - j * x = g ⟨y, hyI⟩ - y * x
      have hyx : y * x = j * x - j * (E n * x) := by
        rw [hy_def, mul_sub, mul_one, sub_mul, mul_assoc]
      rw [← hEx n, hyx]
      abel
    rw [hdiff]
    calc N (g ⟨y, hyI⟩ - y * x) ≤ N (g ⟨y, hyI⟩) + N (y * x) := N.sub_le _ _
      _ ≤ N y + N y := add_le_add (hgle _ _) (N.mul_le_left _ _)
      _ ≤ 2 * (s - N (E n)) := by linarith
  have hzero : N (g ⟨j, hj⟩ - j * x) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := hgap (ε / 2) (by positivity)
    have := hbound M
    have := hM M le_rfl
    linarith
  exact (sub_eq_zero.mp (hN _ (le_antisymm hzero (N.nonneg _)))).symm

/-- **Goodearl, Theorem 19.7** (p. 285), right-handed: `Rᵐᵒᵖ` is left self-injective, i.e. `R` is
right self-injective. -/
theorem injective_op (hN : N.IsRankFunction) (hreg : IsVonNeumannRegular R)
    (hc : N.IsNComplete) : Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ :=
  injective (N := N.op) hN.op (isVonNeumannRegular_op hreg) hc.op

end Injective

end PseudoRankFunction

end DartLean
