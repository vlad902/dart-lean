module

public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.RingProperties.P_53.Def

@[expose] public section

namespace DartLean

/-! # Von Neumann regular rings are weakly clean

`PROP_000014 ⟹ PROP_000053`.  This implication is **not** in DART's rule base (which only has
`clean ⟹ weakly clean`), and it is what makes `PROP_000053` cheap for the regular rings in the
database, `RING_000070` (Bergman's exchange-not-clean ring) among them.

Reference: J. Šter, *Weakly clean rings*, J. Algebra **401** (2014) 1–12, Example 2.7(1)
(π-regular rings are weakly clean) together with his Lemma 2.6.  For a *regular* element the two
combine into the following completely explicit identity, which is what is formalised here.

Let `a = a r a`, put `b = r a` (an idempotent, `b ∈ Ra`) and `c = 1 - b`.  Then

* `a b = a`, hence `c a c = c a (1 - b) = c a - c a b = c a - c a = 0`, so `(c a)² = 0`;
* `u = (1 + c a) (b - c)` is a unit — `1 + c a` is unipotent (`(ca)² = 0`) and `b - c = 2b - 1`
  squares to `1`;
* `u = b - c + c a` (using `a b = a` and `c a c = 0`), whence
  `a - c - u = b a - b = (1 - c) (1 - r) a`.

So `c` is the idempotent, `u` the unit and `1 - r` the multiplier in DART's `PROP_000053`. -/

section

variable {R : Type*} [Ring R]

/-- **A von Neumann regular ring is weakly clean.** -/
theorem P_53_of_P_14 (h : P_14 R) : P_53 R := by
  intro a
  obtain ⟨r, hr⟩ := h a
  -- `hr : a = a * r * a`
  set b : R := r * a with hb
  set c : R := 1 - b with hc
  have hab : a * b = a := by rw [hb, ← mul_assoc, ← hr]
  have hbb : b * b = b := by rw [hb, mul_assoc, ← mul_assoc a r a, ← hr]
  have hcac : c * a * c = 0 := by
    rw [hc]
    calc (1 - b) * a * (1 - b) = (1 - b) * a - ((1 - b) * a) * b := by noncomm_ring
      _ = (1 - b) * a - (a - b * a) * b := by noncomm_ring
      _ = (1 - b) * a - (a * b - b * (a * b)) := by noncomm_ring
      _ = 0 := by rw [hab]; noncomm_ring
  have hsq : (c * a) * (c * a) = 0 := by
    calc (c * a) * (c * a) = (c * a * c) * a := by noncomm_ring
      _ = 0 := by rw [hcac, zero_mul]
  refine ⟨c, (1 + c * a) * (b - c), 1 - r, ?_, ?_, ?_⟩
  · -- `c` is idempotent
    change c * c = c
    rw [hc]
    calc (1 - b) * (1 - b) = 1 - b - b + b * b := by noncomm_ring
      _ = 1 - b := by rw [hbb]; noncomm_ring
  · -- the unit
    refine IsUnit.mul ?_ ?_
    · have h1 : (1 + c * a) * (1 - c * a) = 1 := by
        calc (1 + c * a) * (1 - c * a) = 1 - (c * a) * (c * a) := by noncomm_ring
          _ = 1 := by rw [hsq, sub_zero]
      have h2 : (1 - c * a) * (1 + c * a) = 1 := by
        calc (1 - c * a) * (1 + c * a) = 1 - (c * a) * (c * a) := by noncomm_ring
          _ = 1 := by rw [hsq, sub_zero]
      exact ⟨⟨1 + c * a, 1 - c * a, h1, h2⟩, rfl⟩
    · have h1 : (b - c) * (b - c) = 1 := by
        rw [hc]
        calc (b - (1 - b)) * (b - (1 - b)) = 1 - 4 * b + 4 * (b * b) := by noncomm_ring
          _ = 1 := by rw [hbb]; noncomm_ring
      exact ⟨⟨b - c, b - c, h1, h1⟩, rfl⟩
  · -- the weakly-clean identity
    have hu : (1 + c * a) * (b - c) = b - c + c * a := by
      calc (1 + c * a) * (b - c) = (b - c) + (c * a) * b - (c * a * c) := by noncomm_ring
        _ = (b - c) + (c * a) * b := by rw [hcac, sub_zero]
        _ = (b - c) + (c * (a * b)) := by noncomm_ring
        _ = b - c + c * a := by rw [hab]
    rw [hu, hc]
    have hbr : b * (r * a) = b := by rw [← hb, hbb]
    calc a - (1 - b) - (b - (1 - b) + (1 - b) * a) = b * a - b := by noncomm_ring
      _ = b * a - b * (r * a) := by rw [hbr]
      _ = (1 - (1 - b)) * (1 - r) * a := by noncomm_ring

end

/-! ## The π-regular strengthening

Šter's Example 2.7(1) is stated for **π-regular** rings, not just regular ones, and `P_53_of_P_14`
above is the `n = 1` case.  The general case is proved here, with Lemma 2.6 specialized on the
fly rather than developed as a corner-ring statement of its own.

Write `aⁿ x aⁿ = aⁿ`, `e = x aⁿ` (an idempotent lying in `Ra`) and `f = 1 - e`.  Then:

* `aⁿ f = 0` directly, and therefore `c f (a f) = c a f` for **every** `c` (the `e`-term is
  `c x (aⁿ (a f)) = c x (a (aⁿ f)) = 0`).  Iterating that one identity gives `(f a f)ᵏ⁺¹ =
  f aᵏ⁺¹ f`, so `t = f a f` is nilpotent: `tⁿ = f (aⁿ f) = 0`.  This is Šter's "`(af)ⁿ = 0`, so
  `faf` is nilpotent, hence clean in `fRf`".
* Šter's unit `α = (1 + f a e)(e + u)` with `u = f a f - f` the corner unit factors instead as a
  product of **three** units of `R`, which is what avoids any corner-ring bookkeeping:
  `α = (1 + f a e) · (e - f) · (1 - t)`.  Here `1 + f a e` is unipotent (`(f a e)² = 0` because
  `e f = 0`), `e - f = 2e - 1` squares to `1`, and `1 - t` is a unit because `t` is nilpotent.
  Multiplying out gives `α = e - f + f a`.
* Finally `a - f - α = e a - e = (1 - f) (1 - x aⁿ⁻¹) a`, so `f` is the idempotent, `α` the unit
  and `1 - x aⁿ⁻¹` the multiplier in DART's `PROP_000053`.  For `n = 1` the multiplier is `1 - x`,
  matching `P_53_of_P_14`.
-/

section

variable {R : Type*} [Ring R]

/-- **A π-regular ring is weakly clean** — J. Šter, *Weakly clean rings*, J. Algebra **401**
(2014) 1–12, Example 2.7(1) together with Lemma 2.6.

This strictly strengthens `P_53_of_P_14` (`PROP_000014 ⟹ PROP_000053`), which is the `n = 1`
case, since `PROP_000014 ⟹ PROP_000046` already. -/
theorem P_53_of_P_46 (h : P_46 R) : P_53 R := by
  intro a
  obtain ⟨x, n, hn, hx⟩ := h a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos hn).symm⟩
  clear hn
  set e : R := x * a ^ (m + 1) with he
  set f : R := 1 - e with hf
  -- `e` is an idempotent and `f = 1 - e` its complement
  have hee : e * e = e := by
    rw [he]
    calc x * a ^ (m + 1) * (x * a ^ (m + 1)) = x * (a ^ (m + 1) * x * a ^ (m + 1)) := by
          noncomm_ring
      _ = x * a ^ (m + 1) := by rw [hx]
  have hef : e * f = 0 := by
    rw [hf]
    calc e * (1 - e) = e - e * e := by noncomm_ring
      _ = 0 := by rw [hee]; abel
  have hfe : f * e = 0 := by
    rw [hf]
    calc (1 - e) * e = e - e * e := by noncomm_ring
      _ = 0 := by rw [hee]; abel
  have hff : f * f = f := by
    rw [hf]
    calc (1 - e) * (1 - e) = 1 - e - (e - e * e) := by noncomm_ring
      _ = 1 - e := by rw [hee]; abel
  -- `aⁿ f = 0`
  have hanf : a ^ (m + 1) * f = 0 := by
    rw [hf, he]
    calc a ^ (m + 1) * (1 - x * a ^ (m + 1))
        = a ^ (m + 1) - a ^ (m + 1) * x * a ^ (m + 1) := by noncomm_ring
      _ = 0 := by rw [hx]; abel
  have hzero : a ^ (m + 1) * (a * f) = 0 := by
    calc a ^ (m + 1) * (a * f) = a ^ (m + 1) * a * f := by noncomm_ring
      _ = a * a ^ (m + 1) * f := by rw [← pow_succ, ← pow_succ']
      _ = a * (a ^ (m + 1) * f) := by noncomm_ring
      _ = 0 := by rw [hanf, mul_zero]
  -- the one identity that drives everything: `f` may be deleted in front of `a f`
  have hstep : ∀ c : R, c * f * (a * f) = c * a * f := by
    intro c
    have hz : c * e * (a * f) = 0 := by
      calc c * e * (a * f) = c * (x * (a ^ (m + 1) * (a * f))) := by rw [he]; noncomm_ring
        _ = 0 := by rw [hzero, mul_zero, mul_zero]
    calc c * f * (a * f) = c * (a * f) - c * e * (a * f) := by rw [hf]; noncomm_ring
      _ = c * (a * f) := by rw [hz, sub_zero]
      _ = c * a * f := by noncomm_ring
  -- hence `t = f a f` is nilpotent
  have hfaf : ∀ k : ℕ, (f * a * f) ^ (k + 1) = f * a ^ (k + 1) * f := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, ih]
        calc f * a ^ (k + 1) * f * (f * a * f)
            = f * (a ^ (k + 1) * (f * f) * a * f) := by noncomm_ring
          _ = f * (a ^ (k + 1) * f * (a * f)) := by rw [hff]; noncomm_ring
          _ = f * (a ^ (k + 1) * a * f) := by rw [hstep]
          _ = f * a ^ (k + 1 + 1) * f := by rw [pow_succ a (k + 1)]; noncomm_ring
  have htn : (f * a * f) ^ (m + 1) = 0 := by
    rw [hfaf m]
    calc f * a ^ (m + 1) * f = f * (a ^ (m + 1) * f) := by noncomm_ring
      _ = 0 := by rw [hanf, mul_zero]
  -- the unit `α = e - f + f a`, as a product of three units
  have hfae : f * a * e * (f * a * e) = 0 := by
    calc f * a * e * (f * a * e) = f * a * (e * f) * a * e := by noncomm_ring
      _ = 0 := by rw [hef]; noncomm_ring
  have hu1 : IsUnit (1 + f * a * e) := by
    have h1 : (1 + f * a * e) * (1 - f * a * e) = 1 := by
      calc (1 + f * a * e) * (1 - f * a * e) = 1 - f * a * e * (f * a * e) := by noncomm_ring
        _ = 1 := by rw [hfae, sub_zero]
    have h2 : (1 - f * a * e) * (1 + f * a * e) = 1 := by
      calc (1 - f * a * e) * (1 + f * a * e) = 1 - f * a * e * (f * a * e) := by noncomm_ring
        _ = 1 := by rw [hfae, sub_zero]
    exact ⟨⟨1 + f * a * e, 1 - f * a * e, h1, h2⟩, rfl⟩
  have hu2 : IsUnit (e - f) := by
    have h2 : (e - f) * (e - f) = 1 := by
      calc (e - f) * (e - f) = e * e - e * f - f * e + f * f := by noncomm_ring
        _ = e + f := by rw [hee, hef, hfe, hff]; abel
        _ = 1 := by rw [hf]; abel
    exact ⟨⟨e - f, e - f, h2, h2⟩, rfl⟩
  have hu3 : IsUnit (1 - f * a * f) := IsNilpotent.isUnit_one_sub ⟨m + 1, htn⟩
  have hA : (e - f) * (1 - f * a * f) = e - f + f * a * f := by
    calc (e - f) * (1 - f * a * f) = e - f - (e * f - f * f) * a * f := by noncomm_ring
      _ = e - f + f * a * f := by rw [hef, hff]; noncomm_ring
  have hB : (1 + f * a * e) * (e - f + f * a * f) = e - f + f * a := by
    calc (1 + f * a * e) * (e - f + f * a * f)
        = e - f + f * a * f + f * a * (e * e) - f * a * (e * f) + f * a * (e * f) * a * f := by
          noncomm_ring
      _ = e - f + f * a * f + f * a * e := by rw [hee, hef]; noncomm_ring
      _ = e - f + f * a * (f + e) := by noncomm_ring
      _ = e - f + f * a := by rw [hf]; noncomm_ring
  have halpha : IsUnit (e - f + f * a) := by
    rw [← hB, ← hA]
    exact hu1.mul (hu2.mul hu3)
  refine ⟨f, e - f + f * a, 1 - x * a ^ m, hff, halpha, ?_⟩
  have h1e : (1 : R) - f = e := by rw [hf]; abel
  have hxa : e * x * a ^ (m + 1) = e := by
    calc e * x * a ^ (m + 1) = e * (x * a ^ (m + 1)) := by noncomm_ring
      _ = e * e := by rw [← he]
      _ = e := hee
  rw [h1e]
  calc a - f - (e - f + f * a) = a - e - f * a := by noncomm_ring
    _ = e * a - e := by rw [hf]; noncomm_ring
    _ = e * a - e * x * a ^ (m + 1) := by rw [hxa]
    _ = e * (1 - x * a ^ m) * a := by rw [pow_succ]; noncomm_ring

end

end DartLean
