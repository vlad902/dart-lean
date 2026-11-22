module

public import DartLean.Slop.Rings.R_144.Maximal
public import DartLean.Slop.Rings.R_144.Spectrum
public import DartLean.Slop.Valuation.FGCStructure

@[expose] public section

/-!
# `R_144 = D₁ ∩ D₂`: localizations, Bézout, almost maximality

`R_144` is the intersection of the two *independent* valuation subrings `D144₁`, `D144₂` of
`F144 = ℂ((x^ℚ))`, and `Spectrum.lean` shows its maximal ideals are exactly `M144` (the trace of
`D144₁`'s maximal ideal) and `M144sec` (the trace of `D144₂`'s).  This file proves the
localization bookkeeping of Shores–Wiegand's Example 4.4:

* `R_144_localizationAtPrime_M144 : Localization.AtPrime M144 ≃+* D144₁` and
  `R_144_localizationAtPrime_M144sec : Localization.AtPrime M144sec ≃+* D144₂`.
* `R_144_isBezout : IsBezout R_144`.
* `R_144_isAlmostMaximalValuation` — every localization of `R_144` at a maximal ideal is an
  almost maximal valuation ring.

## Method

Everything is read off from the two `ℚ`-valued orders

```
ord1 a = (incl144 a).order,   ord2 a = (phi144.symm (incl144 a)).order
```

using the two *separating* elements already in `Def.lean`: `x_R144` has `ord1 = 1`, `ord2 = 0`
and `y_R144 = 1 - x_R144` has `ord1 = 0`, `ord2 = 1`.  So `y_R144` is a unit at `M144` with
arbitrarily large `ord2`, and `x_R144` is a unit at `M144sec` with arbitrarily large `ord1`.
That makes the approximation theorem for two independent valuations completely explicit here:

* *Surjectivity of the localization map* (Kaplansky, *Commutative Rings*, Thm. 107): for
  `f ∈ D144₁`, `y_R144 ^ n · f ∈ R_144` once `n ≥ -ord2 f`, and `y_R144 ^ n ∉ M144`.
* *Bézout*: for `a, b ∈ R_144` with `ord1 a ≤ ord1 b` and `ord2 b ≤ ord2 a`, the single element
  `d = a·y_R144 + b·x_R144` has `ord1 d = ord1 a` and `ord2 d = ord2 b` (each sum has a strict
  minimum), so `d` divides both `a` and `b` and `span {a, b} = span {d}`.

Reference: T. S. Shores and R. Wiegand, *Rings whose finitely generated modules are direct sums
of cyclics*, J. Algebra **32** (1974), Example 4.4, p. 166.
-/

noncomputable section

namespace DartLean

variable {prm : R_144.Param}

open HahnSeries

/-! ## The two `ℚ`-valued orders -/

/-- `v₁(a)`, as a rational number (defined, but meaningless, at `a = 0`). -/
def ord1 (a : R_144 prm) : ℚ := (incl144 prm a).order

/-- `v₂(a)`, as a rational number (defined, but meaningless, at `a = 0`). -/
def ord2 (a : R_144 prm) : ℚ := ((phi144 prm).symm (incl144 prm a)).order

theorem symm_incl144_ne_zero {a : R_144 prm} (ha : a ≠ 0) : (phi144 prm).symm (incl144 prm a) ≠ 0 :=
    by
  simpa using incl144_ne_zero ha

/-! ### Order calculus in `F144` -/

theorem order_inv144 {f : F144} (hf : f ≠ 0) : (f⁻¹).order = -f.order := by
  have h := HahnSeries.order_mul hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, HahnSeries.order_one] at h
  linarith

/-- If `u` has strictly smaller order than `w`, the sum is nonzero with the order of `u`. -/
theorem order_add_eq_left144 {u w : F144} (hu : u ≠ 0) (hw : w ≠ 0) (h : u.order < w.order) :
    u + w ≠ 0 ∧ (u + w).order = u.order := by
  have hu' : u.orderTop = ((u.order : ℚ) : WithTop ℚ) :=
    (HahnSeries.order_eq_orderTop_of_ne_zero hu).symm
  have hw' : w.orderTop = ((w.order : ℚ) : WithTop ℚ) :=
    (HahnSeries.order_eq_orderTop_of_ne_zero hw).symm
  have hlt : u.orderTop < w.orderTop := by rw [hu', hw']; exact_mod_cast h
  have hsum := HahnSeries.orderTop_add_eq_left hlt
  rw [hu'] at hsum
  have hne : u + w ≠ 0 := by
    intro h0
    rw [h0, HahnSeries.orderTop_zero] at hsum
    exact (WithTop.coe_ne_top hsum.symm)
  refine ⟨hne, ?_⟩
  have := (HahnSeries.order_eq_orderTop_of_ne_zero hne).trans hsum
  exact_mod_cast this

/-! ### Membership in `D144₁`, `D144₂`, `R_144` via orders -/

theorem mem_D144₁_iff_order {f : F144} (hf : f ≠ 0) : f ∈ D144₁ ↔ 0 ≤ f.order := by
  rw [mem_D144₁, HahnSeries.addVal_apply_of_ne hf]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

theorem mem_D144₂_iff_order {f : F144} (hf : f ≠ 0) :
    f ∈ D144₂ prm ↔ 0 ≤ ((phi144 prm).symm f).order := by
  rw [mem_D144₂]
  exact mem_D144₁_iff_order (by simpa using hf)

/-- The membership test for `R_144`, in terms of the two orders. -/
theorem mem_R_144_of_order {f : F144} (hf : f ≠ 0) (h1 : 0 ≤ f.order)
    (h2 : 0 ≤ ((phi144 prm).symm f).order) : f ∈ D144₁.toSubring ⊓ (D144₂ prm).toSubring :=
  ⟨(mem_D144₁_iff_order hf).mpr h1, (mem_D144₂_iff_order hf).mpr h2⟩

/-! ### `ord1`/`ord2` of the basic elements -/

theorem ord1_mul {a b : R_144 prm} (ha : a ≠ 0) (hb : b ≠ 0) : ord1 (a * b) = ord1 a + ord1 b := by
  simp only [ord1, map_mul]
  exact HahnSeries.order_mul (incl144_ne_zero ha) (incl144_ne_zero hb)

theorem ord2_mul {a b : R_144 prm} (ha : a ≠ 0) (hb : b ≠ 0) : ord2 (a * b) = ord2 a + ord2 b := by
  simp only [ord2, map_mul]
  exact HahnSeries.order_mul (symm_incl144_ne_zero ha) (symm_incl144_ne_zero hb)

theorem ord1_nonneg {a : R_144 prm} (ha : a ≠ 0) : 0 ≤ ord1 a :=
  (mem_D144₁_iff_order (incl144_ne_zero ha)).mp (incl144_mem_D144₁ a)

theorem ord2_nonneg {a : R_144 prm} (ha : a ≠ 0) : 0 ≤ ord2 a :=
  (mem_D144₂_iff_order (incl144_ne_zero ha)).mp (incl144_mem_D144₂ a)

@[simp] theorem ord1_x_R144 : ord1 (x_R144 prm) = 1 := by
  simp [ord1, x144, HahnSeries.order_single (one_ne_zero (α := ℂ))]

@[simp] theorem ord1_y_R144 : ord1 (y_R144 prm) = 0 := by
  simpa [ord1] using one_sub_x144_order

@[simp] theorem ord2_x_R144 : ord2 (x_R144 prm) = 0 := by
  rw [ord2, incl144_x_R144, phi144_symm_x144]
  exact one_sub_x144_order

@[simp] theorem ord2_y_R144 : ord2 (y_R144 prm) = 1 := by
  rw [ord2, incl144_y_R144, phi144_symm_one_sub_x144]
  simp [x144, HahnSeries.order_single (one_ne_zero (α := ℂ))]

theorem y_R144_ne_zero : y_R144 prm ≠ 0 := by
  intro h
  exact one_sub_x144_ne_zero (congrArg Subtype.val h)

theorem ord1_pow {a : R_144 prm} (ha : a ≠ 0) (n : ℕ) : ord1 (a ^ n) = n * ord1 a := by
  induction n with
  | zero => simp [ord1]
  | succ n ih =>
      rw [pow_succ, ord1_mul (pow_ne_zero n ha) ha, ih]
      push_cast
      ring

theorem ord2_pow {a : R_144 prm} (ha : a ≠ 0) (n : ℕ) : ord2 (a ^ n) = n * ord2 a := by
  induction n with
  | zero => simp [ord2]
  | succ n ih =>
      rw [pow_succ, ord2_mul (pow_ne_zero n ha) ha, ih]
      push_cast
      ring

/-! ### `M144` and `M144sec` in terms of the orders -/

theorem mem_M144_iff_ord1 {a : R_144 prm} (ha : a ≠ 0) : a ∈ M144 prm ↔ 0 < ord1 a := by
  rw [mem_M144, HahnSeries.addVal_apply_of_ne (incl144_ne_zero ha)]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

theorem mem_M144sec_iff_ord2 {a : R_144 prm} (ha : a ≠ 0) : a ∈ M144sec prm ↔ 0 < ord2 a := by
  rw [mem_M144sec, HahnSeries.addVal_apply_of_ne (symm_incl144_ne_zero ha)]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

theorem ord1_eq_zero_of_notMem_M144 {a : R_144 prm} (h : a ∉ M144 prm) : ord1 a = 0 :=
  order_eq_zero_of_notMem_M144 h

theorem ord2_eq_zero_of_notMem_M144sec {a : R_144 prm} (ha : a ≠ 0) (h : a ∉ M144sec prm) : ord2 a =
    0 :=
  order_symm_eq_zero_of_notMem_M144sec ha h

/-! ## Divisibility in `R_144` is decided by the two orders -/

/-- **The divisibility criterion.**  If `d ≠ 0` and both orders of `d` are at most those of `a`,
then `d ∣ a` in `R_144`: the quotient `a/d`, formed in `F144`, has nonnegative order for both
valuations, hence lies in `D₁ ∩ D₂ = R_144`. -/
theorem dvd_of_ord_le {d a : R_144 prm} (hd : d ≠ 0) (h1 : ord1 d ≤ ord1 a) (h2 : ord2 d ≤ ord2 a) :
    d ∣ a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact dvd_zero d
  have hA : incl144 prm a ≠ 0 := incl144_ne_zero ha
  have hD : incl144 prm d ≠ 0 := incl144_ne_zero hd
  have hDinv : (incl144 prm d)⁻¹ ≠ 0 := inv_ne_zero hD
  set c : F144 := incl144 prm a * (incl144 prm d)⁻¹ with hc
  have hcne : c ≠ 0 := mul_ne_zero hA hDinv
  have hord1 : c.order = ord1 a - ord1 d := by
    rw [hc, HahnSeries.order_mul hA hDinv, order_inv144 hD]
    simp only [ord1]
    ring
  have hsc : (phi144 prm).symm c = (phi144 prm).symm (incl144 prm a) * ((phi144 prm).symm
      (incl144 prm d))⁻¹ := by
    rw [hc, map_mul, map_inv₀]
  have hsA : (phi144 prm).symm (incl144 prm a) ≠ 0 := symm_incl144_ne_zero ha
  have hsD : (phi144 prm).symm (incl144 prm d) ≠ 0 := symm_incl144_ne_zero hd
  have hord2 : ((phi144 prm).symm c).order = ord2 a - ord2 d := by
    rw [hsc, HahnSeries.order_mul hsA (inv_ne_zero hsD), order_inv144 hsD]
    simp only [ord2]
    ring
  refine ⟨⟨c, mem_R_144_of_order hcne (by rw [hord1]; linarith) (by rw [hord2]; linarith)⟩, ?_⟩
  apply incl144_injective
  rw [map_mul]
  change (incl144 prm) a = incl144 prm d * c
  rw [hc, mul_comm (incl144 prm a), ← mul_assoc, mul_inv_cancel₀ hD, one_mul]

/-! ## `R_144` is Bézout -/

/-- The core approximation step.  When `a` is the `v₁`-smaller and `b` the `v₂`-smaller of the
pair, `d = a·(1-x) + b·x` realizes *both* minima at once: `x` has `v₁`-order `1` and `v₂`-order
`0`, while `1-x` has `v₁`-order `0` and `v₂`-order `1`, so each of the two sums has a strict
minimum. -/
theorem ord_of_bezout_combination {a b : R_144 prm} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : ord1 a ≤ ord1 b) (h2 : ord2 b ≤ ord2 a) :
    a * y_R144 prm + b * x_R144 prm ≠ 0 ∧ ord1 (a * y_R144 prm + b * x_R144 prm) = ord1 a ∧
      ord2 (a * y_R144 prm + b * x_R144 prm) = ord2 b := by
  have hay : a * y_R144 prm ≠ 0 := mul_ne_zero ha y_R144_ne_zero
  have hbx : b * x_R144 prm ≠ 0 := mul_ne_zero hb x_R144_ne_zero
  -- `v₁`
  have hu1 : (incl144 prm (a * y_R144 prm)).order = ord1 a := by
    have := ord1_mul ha y_R144_ne_zero
    rw [ord1_y_R144, add_zero] at this
    exact this
  have hw1 : (incl144 prm (b * x_R144 prm)).order = ord1 b + 1 := by
    have := ord1_mul hb x_R144_ne_zero
    rw [ord1_x_R144] at this
    exact this
  have hlt1 : (incl144 prm (a * y_R144 prm)).order < (incl144 prm (b * x_R144 prm)).order := by
    rw [hu1, hw1]; linarith
  obtain ⟨hne1, heq1⟩ :=
    order_add_eq_left144 (incl144_ne_zero hay) (incl144_ne_zero hbx) hlt1
  rw [← map_add] at hne1 heq1
  have hdne : a * y_R144 prm + b * x_R144 prm ≠ 0 := fun h => hne1 (by rw [h, map_zero])
  refine ⟨hdne, by rw [ord1]; rw [heq1, hu1], ?_⟩
  -- `v₂`
  have hu2 : ((phi144 prm).symm (incl144 prm (b * x_R144 prm))).order = ord2 b := by
    have := ord2_mul hb x_R144_ne_zero
    rw [ord2_x_R144, add_zero] at this
    exact this
  have hw2 : ((phi144 prm).symm (incl144 prm (a * y_R144 prm))).order = ord2 a + 1 := by
    have := ord2_mul ha y_R144_ne_zero
    rw [ord2_y_R144] at this
    exact this
  have hlt2 : ((phi144 prm).symm (incl144 prm (b * x_R144 prm))).order
      < ((phi144 prm).symm (incl144 prm (a * y_R144 prm))).order := by
    rw [hu2, hw2]; linarith
  obtain ⟨-, heq2⟩ := order_add_eq_left144 (symm_incl144_ne_zero hbx)
    (symm_incl144_ne_zero hay) hlt2
  rw [← map_add, ← map_add] at heq2
  rw [show b * x_R144 prm + a * y_R144 prm = a * y_R144 prm + b * x_R144 prm from
    add_comm _ _] at heq2
  exact heq2.trans hu2

/-- A pair spanned by a divisor collapses to a singleton. -/
theorem span_pair_eq_left_of_dvd {a b : R_144 prm} (h : a ∣ b) :
    Ideal.span ({a, b} : Set (R_144 prm)) = Ideal.span {a} := by
  refine le_antisymm ?_ (Ideal.span_mono (by simp))
  rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨Ideal.mem_span_singleton_self a, Ideal.mem_span_singleton.mpr h⟩

theorem span_pair_eq_of_ord {a b : R_144 prm} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : ord1 a ≤ ord1 b) (h2 : ord2 b ≤ ord2 a) :
    Ideal.span ({a, b} : Set (R_144 prm)) = Ideal.span {a * y_R144 prm + b * x_R144 prm} := by
  obtain ⟨hdne, hd1, hd2⟩ := ord_of_bezout_combination ha hb h1 h2
  set d := a * y_R144 prm + b * x_R144 prm with hd
  have hda : d ∣ a := dvd_of_ord_le hdne (by rw [hd1]) (by rw [hd2]; exact h2)
  have hdb : d ∣ b := dvd_of_ord_le hdne (by rw [hd1]; exact h1) (by rw [hd2])
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.mem_span_singleton.mpr hda, Ideal.mem_span_singleton.mpr hdb⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have hax : a ∈ Ideal.span ({a, b} : Set (R_144 prm)) := Ideal.subset_span (by simp)
    have hbx : b ∈ Ideal.span ({a, b} : Set (R_144 prm)) := Ideal.subset_span (by simp)
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hax) (Ideal.mul_mem_right _ _ hbx)

/-- **`R_144` is a Bézout domain** — Kaplansky, *Commutative Rings*, Theorem 107 (a finite
intersection of pairwise independent valuation rings of a field is Prüfer), made completely
explicit for the two independent valuations of `F144`: the Bézout generator of `(a, b)` is
`a·(1-x) + b·x` (after swapping `a` and `b` if necessary). -/
instance R_144_isBezout : IsBezout (R_144 prm) := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro a b
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨b, by rw [Set.pair_comm]; exact span_pair_eq_left_of_dvd (dvd_zero b)⟩
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨a, span_pair_eq_left_of_dvd (dvd_zero a)⟩
  rcases le_total (ord1 a) (ord1 b) with h1 | h1 <;>
    rcases le_total (ord2 a) (ord2 b) with h2 | h2
  · exact ⟨a, span_pair_eq_left_of_dvd (dvd_of_ord_le ha h1 h2)⟩
  · exact ⟨_, span_pair_eq_of_ord ha hb h1 h2⟩
  · exact ⟨_, by rw [Set.pair_comm]; exact span_pair_eq_of_ord hb ha h1 h2⟩
  · exact ⟨b, by rw [Set.pair_comm]; exact span_pair_eq_left_of_dvd (dvd_of_ord_le hb h1 h2)⟩

/-! ## The two maximal ideals, as instances -/

/-- `M144sec` is maximal: a maximal ideal above it must be `M144` or `M144sec`
(`isMaximal_eq`), and it cannot be `M144` because `1 - x` lies in `M144sec` but not `M144`. -/
theorem M144sec_isMaximal : (M144sec prm).IsMaximal := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (M144sec prm) M144sec_ne_top
  rcases isMaximal_eq hm with rfl | rfl
  · exact absurd (hle y_R144_mem_M144sec) y_R144_notMem_M144
  · exact hm

instance M144_isMaximal_inst : (M144 prm).IsMaximal := M144_isMaximal
instance M144sec_isMaximal_inst : (M144sec prm).IsMaximal := M144sec_isMaximal
instance M144_isPrime_inst : (M144 prm).IsPrime := M144_isMaximal.isPrime
instance M144sec_isPrime_inst : (M144sec prm).IsPrime := M144sec_isMaximal.isPrime

theorem ne_zero_of_mem_primeCompl_M144 (s : (M144 prm).primeCompl) : (s : R_144 prm) ≠ 0 :=
  ne_zero_of_notMem_M144 s.property

theorem ne_zero_of_mem_primeCompl_M144sec (s : (M144sec prm).primeCompl) : (s : R_144 prm) ≠ 0 := by
  intro h
  refine s.property ?_
  rw [h]
  exact (M144sec prm).zero_mem

/-! ## `D₁` is the localization of `R_144` at `M144` -/

/-- The inclusion `R_144 ⊆ D₁`. -/
def toD144₁ (prm : R_144.Param) : R_144 prm →+* D144₁ := (incl144 prm).codRestrict D144₁ (fun a =>
    incl144_mem_D144₁ a)

instance algebraR144D144₁ : Algebra (R_144 prm) D144₁ := (toD144₁ prm).toAlgebra

@[simp] theorem coe_algebraMap_D144₁ (a : R_144 prm) :
    ((algebraMap (R_144 prm) D144₁ a : D144₁) : F144) = incl144 prm a := rfl

/-- An element of `R_144` outside `M144` is a unit of `D₁`: it has `v₁`-order `0`. -/
theorem isUnit_algebraMap_D144₁ (s : (M144 prm).primeCompl) :
    IsUnit (algebraMap (R_144 prm) D144₁ (s : R_144 prm)) := by
  have hs0 : (s : R_144 prm) ≠ 0 := ne_zero_of_mem_primeCompl_M144 s
  have hne : incl144 prm (s : R_144 prm) ≠ 0 := incl144_ne_zero hs0
  have hord : ord1 (s : R_144 prm) = 0 := ord1_eq_zero_of_notMem_M144 s.property
  have hord' : (incl144 prm (s : R_144 prm)).order = 0 := hord
  have hmem : (incl144 prm (s : R_144 prm))⁻¹ ∈ D144₁ := by
    refine (mem_D144₁_iff_order (inv_ne_zero hne)).mpr ?_
    rw [order_inv144 hne, hord', neg_zero]
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hmem⟩, ?_⟩
  apply Subtype.ext
  push_cast
  exact mul_inv_cancel₀ hne

/-- **Kaplansky's approximation step at `M144`.**  For `f ∈ D₁`, the element `(1-x)ⁿ` — a unit at
`M144` — clears the `D₂`-denominator of `f` once `n` is at least `-v₂(f)`. -/
theorem exists_mul_mem_R_144_of_mem_D144₁ (z : D144₁) :
    ∃ p : R_144 prm × (M144 prm).primeCompl,
      z * algebraMap (R_144 prm) D144₁ (p.2 : R_144 prm) = algebraMap (R_144 prm) D144₁ p.1 := by
  rcases eq_or_ne (z : F144) 0 with hz | hz
  · refine ⟨(0, 1), ?_⟩
    apply Subtype.ext
    push_cast
    rw [hz]
    simp
  set f : F144 := (z : F144) with hf
  have hford : 0 ≤ f.order := (mem_D144₁_iff_order hz).mp z.property
  have hsf : (phi144 prm).symm f ≠ 0 := by simpa using hz
  obtain ⟨n, hn⟩ := exists_nat_ge (-((phi144 prm).symm f).order)
  set s : R_144 prm := y_R144 prm ^ n with hs
  have hsne : s ≠ 0 := pow_ne_zero n y_R144_ne_zero
  have hord1s : ord1 s = 0 := by rw [hs, ord1_pow y_R144_ne_zero, ord1_y_R144, mul_zero]
  have hord2s : ord2 s = n := by rw [hs, ord2_pow y_R144_ne_zero, ord2_y_R144, mul_one]
  have hsnot : s ∉ M144 prm := by
    rw [mem_M144_iff_ord1 hsne, hord1s]
    exact lt_irrefl 0
  have hprod : f * incl144 prm s ≠ 0 := mul_ne_zero hz (incl144_ne_zero hsne)
  have h1 : 0 ≤ (f * incl144 prm s).order := by
    rw [HahnSeries.order_mul hz (incl144_ne_zero hsne)]
    have : (incl144 prm s).order = 0 := hord1s
    rw [this, add_zero]
    exact hford
  have h2 : 0 ≤ ((phi144 prm).symm (f * incl144 prm s)).order := by
    rw [map_mul, HahnSeries.order_mul hsf (symm_incl144_ne_zero hsne)]
    have : ((phi144 prm).symm (incl144 prm s)).order = (n : ℚ) := hord2s
    rw [this]
    linarith
  refine ⟨(⟨f * incl144 prm s, mem_R_144_of_order hprod h1 h2⟩, ⟨s, hsnot⟩), ?_⟩
  apply Subtype.ext
  push_cast
  rfl

instance isLocalization_D144₁ : IsLocalization (M144 prm).primeCompl D144₁ := by
  rw [isLocalization_iff]
  refine ⟨isUnit_algebraMap_D144₁, exists_mul_mem_R_144_of_mem_D144₁, ?_⟩
  intro x y h
  refine ⟨1, ?_⟩
  have : incl144 prm x = incl144 prm y := congrArg (fun z : D144₁ => (z : F144)) h
  rw [incl144_injective this]

/-- **`R_144` localized at `M144` is `D₁`** (Kaplansky, *Commutative Rings*, Thm. 107, for two
independent valuations). -/
def localizationAtM144Equiv (prm : R_144.Param) : Localization.AtPrime (M144 prm) ≃+* D144₁ :=
  (IsLocalization.algEquiv (M144 prm).primeCompl (Localization.AtPrime (M144 prm))
      D144₁).toRingEquiv

/-! ## `D₂` is the localization of `R_144` at `M144sec` -/

/-- The inclusion `R_144 ⊆ D₂`. -/
def toD144₂ (prm : R_144.Param) : R_144 prm →+* D144₂ prm := (incl144 prm).codRestrict (D144₂ prm)
    (fun a => incl144_mem_D144₂ a)

instance algebraR144D144₂ : Algebra (R_144 prm) (D144₂ prm) := (toD144₂ prm).toAlgebra

@[simp] theorem coe_algebraMap_D144₂ (a : R_144 prm) :
    ((algebraMap (R_144 prm) (D144₂ prm) a : D144₂ prm) : F144) = incl144 prm a := rfl

theorem isUnit_algebraMap_D144₂ (s : (M144sec prm).primeCompl) :
    IsUnit (algebraMap (R_144 prm) (D144₂ prm) (s : R_144 prm)) := by
  have hs0 : (s : R_144 prm) ≠ 0 := ne_zero_of_mem_primeCompl_M144sec s
  have hne : incl144 prm (s : R_144 prm) ≠ 0 := incl144_ne_zero hs0
  have hord : ord2 (s : R_144 prm) = 0 := ord2_eq_zero_of_notMem_M144sec hs0 s.property
  have hsne : (phi144 prm).symm (incl144 prm (s : R_144 prm)) ≠ 0 := symm_incl144_ne_zero hs0
  have hord' : ((phi144 prm).symm (incl144 prm (s : R_144 prm))).order = 0 := hord
  have hmem : (incl144 prm (s : R_144 prm))⁻¹ ∈ D144₂ prm := by
    refine (mem_D144₂_iff_order (inv_ne_zero hne)).mpr ?_
    rw [map_inv₀, order_inv144 hsne, hord', neg_zero]
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hmem⟩, ?_⟩
  apply Subtype.ext
  push_cast
  exact mul_inv_cancel₀ hne

/-- **Kaplansky's approximation step at `M144sec`**, with the roles of `x` and `1-x` exchanged. -/
theorem exists_mul_mem_R_144_of_mem_D144₂ (z : D144₂ prm) :
    ∃ p : R_144 prm × (M144sec prm).primeCompl,
      z * algebraMap (R_144 prm) (D144₂ prm) (p.2 : R_144 prm) = algebraMap (R_144 prm) (D144₂ prm)
          p.1 := by
  rcases eq_or_ne (z : F144) 0 with hz | hz
  · refine ⟨(0, 1), ?_⟩
    apply Subtype.ext
    push_cast
    rw [hz]
    simp
  set f : F144 := (z : F144) with hf
  have hsf : (phi144 prm).symm f ≠ 0 := by simpa using hz
  have hford : 0 ≤ ((phi144 prm).symm f).order := (mem_D144₂_iff_order hz).mp z.property
  obtain ⟨n, hn⟩ := exists_nat_ge (-f.order)
  set s : R_144 prm := x_R144 prm ^ n with hs
  have hsne : s ≠ 0 := pow_ne_zero n x_R144_ne_zero
  have hord1s : ord1 s = n := by rw [hs, ord1_pow x_R144_ne_zero, ord1_x_R144, mul_one]
  have hord2s : ord2 s = 0 := by rw [hs, ord2_pow x_R144_ne_zero, ord2_x_R144, mul_zero]
  have hsnot : s ∉ M144sec prm := by
    rw [mem_M144sec_iff_ord2 hsne, hord2s]
    exact lt_irrefl 0
  have hprod : f * incl144 prm s ≠ 0 := mul_ne_zero hz (incl144_ne_zero hsne)
  have h1 : 0 ≤ (f * incl144 prm s).order := by
    rw [HahnSeries.order_mul hz (incl144_ne_zero hsne)]
    have : (incl144 prm s).order = (n : ℚ) := hord1s
    rw [this]
    linarith
  have h2 : 0 ≤ ((phi144 prm).symm (f * incl144 prm s)).order := by
    rw [map_mul, HahnSeries.order_mul hsf (symm_incl144_ne_zero hsne)]
    have : ((phi144 prm).symm (incl144 prm s)).order = 0 := hord2s
    rw [this, add_zero]
    exact hford
  refine ⟨(⟨f * incl144 prm s, mem_R_144_of_order hprod h1 h2⟩, ⟨s, hsnot⟩), ?_⟩
  apply Subtype.ext
  push_cast
  rfl

instance isLocalization_D144₂ : IsLocalization (M144sec prm).primeCompl (D144₂ prm) := by
  rw [isLocalization_iff]
  refine ⟨isUnit_algebraMap_D144₂, exists_mul_mem_R_144_of_mem_D144₂, ?_⟩
  intro x y h
  refine ⟨1, ?_⟩
  have : incl144 prm x = incl144 prm y := congrArg (fun z : D144₂ prm => (z : F144)) h
  rw [incl144_injective this]

/-- **`R_144` localized at `M144sec` is `D₂`.** -/
def localizationAtM144secEquiv (prm : R_144.Param) : Localization.AtPrime (M144sec prm) ≃+*
    D144₂ prm :=
  (IsLocalization.algEquiv (M144sec prm).primeCompl (Localization.AtPrime (M144sec prm))
      (D144₂ prm)).toRingEquiv

/-! ## Every localization at a maximal ideal is an almost maximal valuation ring -/

/-- **`PROP_000167`'s fifth clause for `R_144`.**  Both localizations are the maximal valuation
rings `D₁`, `D₂` (`Maximal.lean`), hence almost maximal valuation rings.  This is the content of
Shores–Wiegand's Example 4.4 that makes `R_144` a candidate torch/FGC ring. -/
theorem R_144_isAlmostMaximalValuationRing_localization :
    ∀ M : Ideal (R_144 prm), ∀ _ : M.IsMaximal,
      Torch.IsAlmostMaximalValuationRing (Localization.AtPrime M) := by
  intro M hM
  rcases isMaximal_eq hM with rfl | rfl
  · exact DartLean.Torch.IsAlmostMaximalValuationRing.of_ringEquiv' (localizationAtM144Equiv prm).symm
      D144₁_isAlmostMaximalValuationRing
  · exact DartLean.Torch.IsAlmostMaximalValuationRing.of_ringEquiv' (localizationAtM144secEquiv prm).symm
      D144₂_isAlmostMaximalValuationRing

/-- The same statement in `P_165`'s (Kaplansky) spelling, which is what the FGC / almost-maximal
machinery (`Vamos.isFGCRing_of_isHLocal`, `isLinearlyCompact_quotient_of_isHLocal'`) consumes. -/
theorem R_144_isAlmostMaximalValuation_localization :
    ∀ (m : Ideal (R_144 prm)) (hm : m.IsMaximal),
      letI : m.IsPrime := hm.isPrime
      IsAlmostMaximalValuation (Localization.AtPrime m) := by
  intro m hm
  exact Torch.IsAlmostMaximalValuationRing.isAlmostMaximalValuation
    (R_144_isAlmostMaximalValuationRing_localization m hm)

end DartLean
