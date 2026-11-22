module

public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.RingProperties.P_104.Def

public import DartLean.Slop.Distributive.DistributiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100860` — π-regular ∧ left distributive ⟹ left duo

**Proof.**  Let `R` be π-regular with a distributive lattice of left ideals.
1. *Splitting.*  For `a, b`, distributivity applied to `b ∈ Rb ∩ (Ra + R(b - a))` writes
   `b = c + t (b - a)` with `c ∈ Ra ∩ Rb`, `t (b - a) ∈ Rb`; so `s = 1 - t` has `s b ∈ Ra` and
   `t a ∈ Rb` (Stephenson's `(Ra : b) + (Rb : a) = R`).
2. *`R` is Abelian* (Stephenson).  For an idempotent `e` and `w = e r (1 - e)`, distributivity on
   `e + w ∈ R(e + w) ∩ (Re + R(1 - e))` gives `c (e + w) = e`; then `c w = 0`, `c e = e`, so
   `w = e w = c e w = c w = 0`.  With `1 - e` in place of `e`, `e r = e r e = r e`.
3. *Fitting decomposition.*  For `t`, with `tⁿ y tⁿ = tⁿ`, `h = tⁿ y` is a central idempotent with
   `y tⁿ = h` and `tⁿ (1 - h) = 0`.
4. *Left duo.*  Let `x, r ∈ R`; step 1 gives `s + t = 1`, `s x r = v x`, `t x = u x r`.  Decompose
   `t` (step 3, idempotent `h`).  On `1 - h`, `s` is invertible: `(Σ_{i<n} tⁱ) s = 1 - tⁿ`, so
   `x r (1 - h) = (1 - h) (Σ tⁱ) v x ∈ Rx`.  On `h`, `X = x h` satisfies `X = c X r` with
   `c = y tⁿ⁻¹ u`.  Decompose `c` (idempotent `k`): `X r k = (y' cᵐ⁻¹) X ∈ Rx`, and
   `X (1 - k) = cᵐ (1 - k) X rᵐ = 0`.  So `x r ∈ Rx`, and every left ideal is two-sided.

This replaces the Pierce-stalk argument of the source (stalks are local left chain rings with nil
radical) by a global computation.  Our own argument.
-/

namespace T100860

variable {R : Type u} [Ring R]

/-- **Stephenson's splitting** in a left distributive ring: `(Ra : b) + (Rb : a) = R`. -/
theorem exists_split (hd : P_104.left R) (a b : R) :
    ∃ s t : R, s + t = 1 ∧ s * b ∈ Ideal.span {a} ∧ t * a ∈ Ideal.span {b} := by
  have hb : b ∈ Ideal.span {b} ⊓ (Ideal.span {a} ⊔ Ideal.span {b - a}) := by
    refine ⟨Ideal.mem_span_singleton_self b, ?_⟩
    have := Submodule.add_mem_sup (Ideal.mem_span_singleton_self a) (Ideal.mem_span_singleton_self (b - a))
    rwa [add_sub_cancel] at this
  rw [hd] at hb
  obtain ⟨c, hc, d, hd', hcd⟩ := Submodule.mem_sup.mp hb
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hd'.2
  refine ⟨1 - t, t, sub_add_cancel 1 t, ?_, ?_⟩
  · have : (1 - t) * b = c - t * a := by
      rw [show (1 - t) * b = (c + t * (b - a)) - t * b by rw [hcd]; noncomm_ring]; noncomm_ring
    rw [this]
    exact Ideal.sub_mem _ hc.2 (Ideal.mul_mem_left _ t (Ideal.mem_span_singleton_self a))
  · have : t * a = t * b - t * (b - a) := by noncomm_ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ t (Ideal.mem_span_singleton_self b)) hd'.1

/-- **Fitting decomposition** in an Abelian π-regular ring. -/
theorem exists_decomp (h46 : P_46 R) (hd : P_104.left R) (t : R) :
    ∃ (y h : R) (n : ℕ), 0 < n ∧ IsIdempotentElem h ∧ (∀ r, h * r = r * h) ∧
      y * t ^ n = h ∧ t ^ n * (1 - h) = 0 := by
  obtain ⟨y, n, hn, hy⟩ := h46 t
  have hh : IsIdempotentElem (t ^ n * y) := by
    change t ^ n * y * (t ^ n * y) = t ^ n * y
    rw [← mul_assoc, hy]
  have hf : IsIdempotentElem (y * t ^ n) := by
    change y * t ^ n * (y * t ^ n) = y * t ^ n
    rw [mul_assoc, ← mul_assoc (t ^ n), hy]
  have hhc := DartLean.DistributiveHelpers.idem_comm hd hh
  have hfc := DartLean.DistributiveHelpers.idem_comm hd hf
  have hfh : y * t ^ n = t ^ n * y := by
    have e1 : t ^ n * y = y * t ^ n * (t ^ n * y) := by
      calc t ^ n * y = t ^ n * (y * t ^ n) * y := by rw [← mul_assoc, hy]
        _ = y * t ^ n * (t ^ n * y) := by rw [← hfc (t ^ n), mul_assoc]
    have e2 : y * t ^ n = y * t ^ n * (t ^ n * y) := by
      calc y * t ^ n = y * (t ^ n * y * t ^ n) := by rw [hy]
        _ = y * t ^ n * (t ^ n * y) := by rw [hhc (t ^ n), ← mul_assoc]
    rw [← e1] at e2; exact e2
  refine ⟨y, t ^ n * y, n, hn, hh, hhc, hfh, ?_⟩
  rw [mul_sub, mul_one, ← hhc, hy, sub_self]

/-- **π-regular ∧ left distributive ⟹ `x r ∈ R x`.** -/
theorem mul_mem_span (h46 : P_46 R) (hd : P_104.left R) (x r : R) :
    x * r ∈ Ideal.span {x} := by
  obtain ⟨s, t, hst, hs, ht⟩ := exists_split hd x (x * r)
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hs
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp ht
  obtain ⟨y, h, n, hn, hh, hhc, hyt, htn⟩ := exists_decomp h46 hd t
  have hs1 : s = 1 - t := eq_sub_of_add_eq hst
  -- the part `1 - h`
  have hA : x * r * (1 - h) ∈ Ideal.span {x} := by
    set q := ∑ i ∈ Finset.range n, t ^ i
    have hq : q * s = 1 - t ^ n := by rw [hs1]; exact geom_sum_mul_neg t n
    have hc : ∀ z : R, (1 - h) * z = z * (1 - h) := fun z => by
      rw [sub_mul, mul_sub, one_mul, mul_one, hhc]
    have h1h : (1 - h) * (1 - t ^ n) = 1 - h := by
      rw [mul_sub, mul_one, hc, htn, sub_zero]
    have : x * r * (1 - h) = (1 - h) * q * v * x :=
      calc x * r * (1 - h) = (1 - h) * (x * r) := (hc _).symm
        _ = (1 - h) * (1 - t ^ n) * (x * r) := by rw [h1h]
        _ = (1 - h) * (q * (s * (x * r))) := by rw [← hq]; simp only [mul_assoc]
        _ = (1 - h) * q * v * x := by rw [← hv]; simp only [mul_assoc]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x)
  -- the part `h`
  have hB : x * r * h ∈ Ideal.span {x} := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    set c := y * t ^ m * u with hc_def
    set X := x * h with hX_def
    have hhx : h * x = c * (x * r) := by
      rw [← hyt, pow_succ, mul_assoc y, mul_assoc, ← hu, hc_def]; simp only [mul_assoc]
    have hXc : X = c * X * r :=
      calc X = h * x := (hhc x).symm
        _ = c * (x * r) := hhx
        _ = c * (x * r) * h := by
            rw [← hhx, mul_assoc, ← hhc x, ← mul_assoc, hh.eq]
        _ = c * X * r := by rw [hX_def]; simp only [mul_assoc, hhc r]
    have hXspan : X ∈ Ideal.span {x} := by
      rw [show X = h * x from (hhc x).symm]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x)
    have hxrh : x * r * h = X * r := by rw [hX_def]; simp only [mul_assoc, hhc r]
    clear_value X c
    obtain ⟨y', k, l, hl, hk, hkc, hyc, hcl⟩ := exists_decomp h46 hd c
    have hiter : ∀ i : ℕ, X = c ^ i * X * r ^ i := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        calc X = c ^ i * X * r ^ i := ih
          _ = c ^ i * (c * X * r) * r ^ i := by rw [← hXc]
          _ = c ^ (i + 1) * X * r ^ (i + 1) := by
              rw [pow_succ c, pow_succ' r]; simp only [mul_assoc]
    have hc : ∀ z : R, (1 - k) * z = z * (1 - k) := fun z => by
      rw [sub_mul, mul_sub, one_mul, mul_one, hkc]
    have hk1 : X * (1 - k) = 0 :=
      calc X * (1 - k) = c ^ l * X * r ^ l * (1 - k) := by rw [← hiter l]
        _ = c ^ l * ((X * r ^ l) * (1 - k)) := by simp only [mul_assoc]
        _ = c ^ l * ((1 - k) * (X * r ^ l)) := by rw [hc]
        _ = c ^ l * (1 - k) * (X * r ^ l) := by rw [mul_assoc]
        _ = 0 := by rw [hcl, zero_mul]
    have hXr : X * r = X * r * k + X * r * (1 - k) := by noncomm_ring
    have hXr1 : X * r * (1 - k) = 0 :=
      calc X * r * (1 - k) = X * ((1 - k) * r) := by rw [hc r, mul_assoc]
        _ = 0 := by rw [← mul_assoc, hk1, zero_mul]
    have hXrk : X * r * k = y' * c ^ (l - 1) * X := by
      obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
      rw [Nat.succ_sub_one]
      calc X * r * k = k * (X * r) := (hkc _).symm
        _ = y' * c ^ (l' + 1) * X * r := by rw [← hyc, ← mul_assoc]
        _ = y' * c ^ l' * (c * X * r) := by rw [pow_succ]; simp only [mul_assoc]
        _ = y' * c ^ l' * X := by rw [← hXc]
    rw [hxrh, hXr, hXr1, add_zero, hXrk]
    exact Ideal.mul_mem_left _ _ hXspan
  have : x * r = x * r * h + x * r * (1 - h) := by noncomm_ring
  rw [this]
  exact Ideal.add_mem _ hB hA

end T100860

variable {R : Type u} [Ring R]

/-- **T_100860** (`T_100860/LOG.yaml`, `0:46 ∧ 2:104 ⟹ 2:84`): *π-regular ∧ left distributive ⟹
left duo.* -/
@[dart_ring_theorem]
theorem T_100860 : P_46 R ∧ P_104.left R → P_84.left R := by
  rintro ⟨h46, hd⟩ I
  refine ⟨fun b ha => ?_⟩
  exact (Ideal.span_singleton_le_iff_mem I).mpr ha (T100860.mul_mem_span h46 hd _ b)

/-- The side-`3` mirror of `T_100860` (`0:46 ∧ 3:104 ⟹ 3:84`): *π-regular ∧ right distributive ⟹
right duo.* -/
theorem T_100860_right : P_46 R ∧ P_104.right R → P_84.right R :=
  fun ⟨h46, hd⟩ => T_100860 (R := Rᵐᵒᵖ) ⟨P_46.symmetric h46, hd⟩

end DartLean
