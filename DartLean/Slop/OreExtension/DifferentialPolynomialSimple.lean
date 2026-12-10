module

public import DartLean.Slop.OreExtension.DifferentialPolynomialDegree
public import DartLean.Slop.Radicals.SimpleRing
public import Mathlib.RingTheory.SimpleRing.Field
public import Mathlib.Algebra.Algebra.Rat

@[expose] public section

namespace DartLean

universe u

namespace DiffPoly

variable {k : Type u} [Ring k] {d : RingDerivation k}

/-! # Simplicity of `k[x; d]` over a **simple** coefficient ring

Second half of the simplicity theorem for Ore extensions.  The first half is
`DartLean.OrePoly.isSimpleRing_of_not_inner` (`DartLean/Slop/OreExtension/OrePolySimple.lean`): an Ore
extension `K[t; σ, δ]` of a **division ring** `K` of characteristic `0`, with `σδ = δσ` and `δ`
not inner on any `im σᵐ`, is simple.  That statement does not apply to DaRT's `RING_000028`,
whose coefficient ring is only assumed **simple**, not a division ring.  A14 records that the
same proof goes through in that generality once "minimal-degree monic" is obtained from
*simplicity of the coefficient ring* instead of from division, and this file carries that out.

Everything here is the `σ = id` case, i.e. `DartLean.DiffPoly`, which is what `RING_000028` is
built from.  Two things get simpler and one gets harder:

* `σ = id` makes the commutation hypothesis `σδ = δσ` vacuous, and makes `im σᵐ = k`, so
  "`δ` not inner on every `im σᵐ`" collapses to plain `¬ d.IsInner`;
* `k[x; d]` over a merely simple `k` is **not a domain**, so none of the degree theory that needs
  `NoZeroDivisors` is available.  It is not needed:
  `DartLean/Slop/OreExtension/DifferentialPolynomialDegree.lean` computes the top coefficient of a product as
  an *equality*
  (`coeff_mul_top : coeff (f g) (M + m) = coeff f M * coeff g m` for `DegLe f M`, `DegLe g m`),
  with no hypothesis on `k` at all, and every degree fact used below is an instance of that.
  Normalizing the ideal to a **monic** generator first is what makes this enough.

## The argument

Let `I ≠ ⊥` be a two-sided ideal of `k[x; d]` and `n` the least degree of a nonzero element of
`I`.  If `f ∈ I` is nonzero of degree `n` with leading coefficient `c ≠ 0`, simplicity of `k`
gives `∑ᵢ sᵢ c tᵢ = 1` (`DartLean.SimpleRing.exists_sum_mul_mul_eq_one`), and then
`g = ∑ᵢ C sᵢ · f · C tᵢ ∈ I` still has degree `≤ n` and leading coefficient exactly `1`
(`exists_monic_minDegree`).  This replaces the division by `(lc f)⁻¹` in
`OrePoly.isSimpleRing_of_not_inner`; it is the
only place simplicity of `k` is used.

With `g` monic of minimal degree `n`:

* `g · C b − C b · g ∈ I` has degree `< n` for every `b : k` (both products have degree `n` and
  the same `xⁿ`-coefficient, namely `b`), hence is `0` by minimality: `g` commutes with `k`.
* Comparing `xⁿ⁻¹`-coefficients in `g · C b = C b · g`, with `n = m + 1`, gives
  `(m+1) · d b + (coeff g m) · b = b · (coeff g m)`, because
  `coeff (x^{m+1} · C b) m = (m+1) · d b` (`coeff_X_pow_mul_C_pred`) while the lower part of `g`
  contributes only `coeff g m · b`.
* `(m+1 : k)` is a nonzero **central** element of a simple ring (`CharZero`), hence invertible —
  the center of a simple ring is a field (`IsSimpleRing.isField_center`).  This is what replaces
  "divide by `n`" in `OrePoly.isSimpleRing_of_not_inner`, and it
  is exactly where characteristic `0` is spent.  Dividing,
  `d b = b · e − e · b` with `e = (m+1)⁻¹ · coeff g m`, i.e. `d` is inner — contradiction.
* So `n = 0`, `g` is monic of degree `0`, i.e. `g = 1`, and `I = ⊤`.

`RING_000028`'s `PROP_000003` cell is the specialization in
`DartLean/Slop/Rings/R_28/Properties.lean`.
-/

/-! ### Coefficients of `C a · f` and of `xⁿ · f` -/

/-- Multiplication by a constant on the left acts coefficientwise. -/
theorem coeff_C_mul (a : k) (f : DiffPoly d) (j : ℕ) :
    coeff d (C d a * f) j = a * coeff d f j := by
  change act d (Finsupp.single 0 a) f j = a * _
  rw [act_single, pow_zero, mul_one]
  exact lmul_apply' a f j

/-- Multiplication by `xⁿ` on the left is the operator `Xop ^ n`. -/
theorem coeff_X_pow_mul (n : ℕ) (f : DiffPoly d) (j : ℕ) :
    coeff d (X d ^ n * f) j = (Xop d ^ n) (show ℕ →₀ k from f) j := by
  rw [X_pow]
  change act d (Finsupp.single n 1) f j = _
  rw [act_single, lmul_one, one_mul]

/-- **The `xⁱ`-coefficient of `x^{i+1} · b`**: `(i+1) · d b`.

Only `d` survives here: `x^{i+1} b = b x^{i+1} + (i+1) (d b) x^i + (lower)`.  Proved by induction
from `Xop = shift + coeffDeriv`, the base case being `coeff (x · b) 0 = d b`.  This is the `σ = id`
case of `DartLean.OrePoly.coeff_X_pow_mul_C_pred`, where the hypothesis `σδ = δσ` that makes the
interleaved sum collapse to a single term is automatic. -/
theorem Xop_pow_apply_pred (b : k) (i : ℕ) :
    (Xop d ^ (i + 1)) (Finsupp.single 0 b) i = (i + 1) • d b := by
  have h0 : SuppLe (Finsupp.single (0 : ℕ) b) 0 := suppLe_single b
  induction i with
  | zero =>
      rw [pow_one, Xop_apply, shift_apply_zero, zero_add, Finsupp.single_eq_same,
        Nat.zero_add, one_smul]
  | succ i ih =>
      have htop : (Xop d ^ (i + 1)) (Finsupp.single 0 b) (i + 1) = b := by
        have h := Xop_pow_apply_top (d := d) h0 (i + 1)
        rwa [Nat.zero_add, Finsupp.single_eq_same] at h
      rw [pow_succ' (Xop d) (i + 1), end_mul_apply, Xop_apply, shift_apply_succ, ih, htop]
      exact (succ_nsmul (d b) (i + 1)).symm

/-- `coeff (x^{i+1} · C b) i = (i+1) · d b`, the polynomial form of `Xop_pow_apply_pred`. -/
theorem coeff_X_pow_mul_C_pred (b : k) (i : ℕ) :
    coeff d (X d ^ (i + 1) * C d b) i = (i + 1) • d b := by
  rw [coeff_X_pow_mul]
  exact Xop_pow_apply_pred b i

/-! ### Sums -/

theorem coeff_sum {ι : Type*} (s : Finset ι) (F : ι → DiffPoly d) (j : ℕ) :
    coeff d (∑ i ∈ s, F i) j = ∑ i ∈ s, coeff d (F i) j := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl

theorem degLe_sum {ι : Type*} (s : Finset ι) (F : ι → DiffPoly d) {n : ℕ}
    (h : ∀ i ∈ s, DegLe d (F i) n) : DegLe d (∑ i ∈ s, F i) n := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact suppLe_zero n
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact degLe_add (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ### A monic element of minimal degree -/

/-- **Normalization**: a nonzero two-sided ideal `I` of `k[x; d]` over a **simple** `k` contains a
**monic** element of the least degree `n` attained by a nonzero element of `I`, and no nonzero
element of `I` has degree `< n`.

This is the replacement for the division step of `OrePoly.isSimpleRing_of_not_inner`: instead
of scaling by `(lc f)⁻¹`, take `f ∈ I` nonzero of minimal degree `n`, write `1 = ∑ᵢ sᵢ (lc f) tᵢ`
(`DartLean.SimpleRing.exists_sum_mul_mul_eq_one`, available because `lc f ≠ 0` and `k` is simple)
and form `∑ᵢ C sᵢ · f · C tᵢ`, which stays in `I`, still has degree `≤ n`, and has
`xⁿ`-coefficient `∑ᵢ sᵢ (lc f) tᵢ = 1`.

`DiffPoly.exists_monic_of_twoSided` (`DartLean/Slop/OreExtension/DifferentialPolynomialDegree.lean`) proves
the same existence by the dual route (the leading coefficients of the minimal-degree elements
form a nonzero two-sided ideal of `k`, hence contain `1`), but does not expose the minimality of
the degree, which is what the commutation step below runs on. -/
theorem exists_monic_minDegree [IsSimpleRing k] (I : TwoSidedIdeal (DiffPoly d)) (hI : I ≠ ⊥) :
    ∃ (n : ℕ) (g : DiffPoly d), g ∈ I ∧ Monic d g n ∧
      ∀ h ∈ I, ∀ m, m < n → DegLe d h m → h = 0 := by
  classical
  obtain ⟨x, hxI, hx0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hI)
  have hx0' : x ≠ 0 := fun hc => hx0 (hc ▸ TwoSidedIdeal.zero_mem _)
  have hex : ∃ n, ∃ f, f ∈ I ∧ f ≠ 0 ∧ DegLe d f n := by
    obtain ⟨n, hn, -⟩ := exists_degLe_coeff_ne_zero hx0'
    exact ⟨n, x, hxI, hx0', hn⟩
  obtain ⟨f, hfI, hf0, hfdeg⟩ := Nat.find_spec hex
  have hmin : ∀ h ∈ I, h ≠ 0 → ∀ m, DegLe d h m → Nat.find hex ≤ m :=
    fun h hhI hh0 m hm => Nat.find_min' hex ⟨h, hhI, hh0, hm⟩
  set n := Nat.find hex with hn
  clear_value n
  -- the leading coefficient of `f` is nonzero, by minimality of `n`
  have hlc : coeff d f n ≠ 0 := by
    intro hc
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      exact hf0 (eq_zero_of_suppLe_zero hfdeg hc)
    · have hdeg' : DegLe d f (n - 1) := by
        intro j hj
        rcases eq_or_ne j n with rfl | hne
        · exact hc
        · exact hfdeg j (by omega)
      have := hmin f hfI hf0 (n - 1) hdeg'
      omega
  obtain ⟨N, s, t, hst⟩ := SimpleRing.exists_sum_mul_mul_eq_one hlc
  -- the coefficient computation for one summand
  have hterm : ∀ a b : k, DegLe d (C d a * f * C d b) n ∧
      coeff d (C d a * f * C d b) n = a * coeff d f n * b := by
    intro a b
    constructor
    · have h := degLe_mul (degLe_mul (degLe_C (d := d) a) hfdeg) (degLe_C (d := d) b)
      simpa using h
    · rw [mul_assoc, coeff_C_mul]
      have h := coeff_mul_top hfdeg (degLe_C (d := d) b)
      rw [Nat.add_zero] at h
      rw [h, coeff_C, ite_eq_left rfl, mul_assoc]
  refine ⟨n, ∑ i, C d (s i) * f * C d (t i), ?_, ⟨?_, ?_⟩, ?_⟩
  · exact sum_mem fun i _ =>
      I.mul_mem_right _ _ (I.mul_mem_left _ _ hfI)
  · exact degLe_sum _ _ fun i _ => (hterm (s i) (t i)).1
  · rw [coeff_sum, ← hst]
    exact Finset.sum_congr rfl fun i _ => (hterm (s i) (t i)).2
  · intro h hhI m hmn hmdeg
    by_contra hc
    exact absurd (hmin h hhI hc m hmdeg) (by omega)

/-! ### The center of a simple ring of characteristic zero -/

/-- **`(n : k)` is invertible, with central inverse**, for `k` a simple ring of characteristic `0`
and `n ≠ 0`.  The center of a simple ring is a field (`IsSimpleRing.isField_center`), `(n : k)` is
central and nonzero (`CharZero`), so it has an inverse there.

This is what stands in for the division by `n` of `DartLean.OrePoly.isSimpleRing_of_not_inner`,
where `k` was a division ring and `(n : k)⁻¹` was
available for free. -/
theorem exists_natCast_inv_center [IsSimpleRing k] [CharZero k] {n : ℕ} (hn : n ≠ 0) :
    ∃ u : k, (∀ x : k, u * x = x * u) ∧ (n : k) * u = 1 := by
  have hz : (n : Subring.center k) ≠ 0 := by
    intro h
    refine (Nat.cast_ne_zero.mpr hn : (n : k) ≠ 0) ?_
    have := congrArg (fun y : Subring.center k => (y : k)) h
    simpa using this
  obtain ⟨w, hw⟩ := (IsSimpleRing.isField_center k).mul_inv_cancel hz
  refine ⟨(w : k), fun x => ?_, ?_⟩
  · exact (Subring.mem_center_iff.mp w.property x).symm
  · have := congrArg (fun y : Subring.center k => (y : k)) hw
    simpa using this

/-! ### Simplicity over a `d`-simple `ℚ`-algebra

The classical form of the theorem (McConnell–Robson, Theorem 1.8.4): for a
`ℚ`-algebra `k`, `k[x; d]` is simple as soon as `k` is **`d`-simple** (its only `d`-stable
two-sided ideals are `⊥` and `⊤`) and `d` is not inner.  The proof above runs unchanged once two
inputs are replaced:

* the monic element of minimal degree (`exists_monic_minDegree_of_dSimple`): the leading
  coefficients of the minimal-degree elements of `I` form a two-sided ideal of `k` which is
  `d`-stable, because `x f − f x` has the coefficients `d (coeff f j)` (`coeff_X_mul_sub_mul_X`);
* the central inverse of `(n : k)`, which a `ℚ`-algebra supplies as `algebraMap ℚ k n⁻¹`. -/

/-- Right multiplication by `x` is the shift of coefficients. -/
theorem act_single_one_one (p : ℕ →₀ k) : act d p (Finsupp.single 1 1) = shift p := by
  induction p using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]; rfl
  | add p q hp hq => rw [map_add, end_add_apply, hp, hq, map_add]
  | single n a =>
      rw [act_single, end_mul_apply, Xop_pow_single_one, lmul_single, mul_one, shift_single,
        add_comm]

/-- **The commutator with `x` differentiates the coefficients**: `x f − f x = Σ (d fⱼ) xʲ`. -/
theorem coeff_X_mul_sub_mul_X (f : DiffPoly d) (j : ℕ) :
    coeff d (X d * f - f * X d) j = d (coeff d f j) := by
  have h1 : (show ℕ →₀ k from X d * f) = Xop d f := by
    change act d (Finsupp.single 1 1) f = _
    rw [act_single, lmul_one, one_mul, pow_one]
  have h2 : (show ℕ →₀ k from f * X d) = shift f := act_single_one_one f
  have hc : coeff d (X d * f - f * X d) j
      = (show ℕ →₀ k from X d * f) j - (show ℕ →₀ k from f * X d) j := rfl
  rw [hc, h1, h2]
  exact (congrArg (fun z => z - (shift : AddMonoid.End (ℕ →₀ k)) (show ℕ →₀ k from f) j)
    (Xop_apply (d := d) (show ℕ →₀ k from f) j)).trans (add_sub_cancel_left _ _)

/-- **Normalization over a `d`-simple coefficient ring**: a nonzero two-sided ideal `I` of
`k[x; d]` contains a monic element of the least degree `n` of a nonzero element of `I`.  The
leading coefficients of the elements of `I` of degree `≤ n` form a nonzero two-sided ideal of `k`
which is `d`-stable (`coeff_X_mul_sub_mul_X`), hence is `k`. -/
theorem exists_monic_minDegree_of_dSimple
    (hd : ∀ J : TwoSidedIdeal k, (∀ a ∈ J, d a ∈ J) → J = ⊥ ∨ J = ⊤)
    (I : TwoSidedIdeal (DiffPoly d)) (hI : I ≠ ⊥) :
    ∃ (n : ℕ) (g : DiffPoly d), g ∈ I ∧ Monic d g n ∧
      ∀ h ∈ I, ∀ m, m < n → DegLe d h m → h = 0 := by
  classical
  obtain ⟨x, hxI, hx0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hI)
  have hx0' : x ≠ 0 := fun hc => hx0 (hc ▸ TwoSidedIdeal.zero_mem _)
  have hex : ∃ n, ∃ f, f ∈ I ∧ f ≠ 0 ∧ DegLe d f n := by
    obtain ⟨n, hn, -⟩ := exists_degLe_coeff_ne_zero hx0'
    exact ⟨n, x, hxI, hx0', hn⟩
  obtain ⟨f₀, hf₀I, hf₀0, hf₀deg⟩ := Nat.find_spec hex
  have hmin : ∀ h ∈ I, h ≠ 0 → ∀ m, DegLe d h m → Nat.find hex ≤ m :=
    fun h hhI hh0 m hm => Nat.find_min' hex ⟨h, hhI, hh0, hm⟩
  set n := Nat.find hex with hn
  clear_value n
  have hlc : coeff d f₀ n ≠ 0 := by
    intro hc
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      exact hf₀0 (eq_zero_of_suppLe_zero hf₀deg hc)
    · have hdeg' : DegLe d f₀ (n - 1) := by
        intro j hj
        rcases eq_or_ne j n with rfl | hne
        · exact hc
        · exact hf₀deg j (by omega)
      have := hmin f₀ hf₀I hf₀0 (n - 1) hdeg'
      omega
  -- the leading coefficients form a `d`-stable two-sided ideal of `k`
  set L : Set k := {a : k | ∃ f ∈ I, DegLe d f n ∧ coeff d f n = a} with hL
  have hLzero : (0 : k) ∈ L := ⟨0, I.zero_mem, fun _ _ => rfl, rfl⟩
  have hLadd : ∀ {a b : k}, a ∈ L → b ∈ L → a + b ∈ L := by
    rintro a b ⟨f, hfI, hfd, rfl⟩ ⟨g, hgI, hgd, rfl⟩
    exact ⟨f + g, I.add_mem hfI hgI, degLe_add hfd hgd, rfl⟩
  have hLneg : ∀ {a : k}, a ∈ L → -a ∈ L := by
    rintro a ⟨f, hfI, hfd, rfl⟩
    exact ⟨-f, I.neg_mem hfI, degLe_neg hfd, rfl⟩
  have hLleft : ∀ {b a : k}, a ∈ L → b * a ∈ L := by
    rintro b a ⟨f, hfI, hfd, rfl⟩
    refine ⟨C d b * f, I.mul_mem_left _ _ hfI, by simpa using degLe_mul (degLe_C b) hfd, ?_⟩
    exact coeff_C_mul b f n
  have hLright : ∀ {b a : k}, a ∈ L → a * b ∈ L := by
    rintro b a ⟨f, hfI, hfd, rfl⟩
    refine ⟨f * C d b, I.mul_mem_right _ _ hfI, by simpa using degLe_mul hfd (degLe_C b), ?_⟩
    have := coeff_mul_top hfd (degLe_C (d := d) b)
    rw [add_zero] at this
    rw [this, coeff_C, ite_eq_left rfl]
  set J : TwoSidedIdeal k := TwoSidedIdeal.mk' L hLzero hLadd hLneg hLleft hLright with hJ
  have hJd : ∀ a ∈ J, d a ∈ J := by
    intro a ha
    rw [hJ, TwoSidedIdeal.mem_mk'] at ha ⊢
    obtain ⟨f, hfI, hfd, rfl⟩ := ha
    refine ⟨X d * f - f * X d,
      I.sub_mem (I.mul_mem_left _ _ hfI) (I.mul_mem_right _ _ hfI), ?_,
      coeff_X_mul_sub_mul_X f n⟩
    intro j hj
    change coeff d (X d * f - f * X d) j = 0
    rw [coeff_X_mul_sub_mul_X, show coeff d f j = 0 from hfd j hj, RingDerivation.map_zero]
  have hJne : J ≠ ⊥ := by
    intro hc
    have hmem : coeff d f₀ n ∈ J := by
      rw [hJ, TwoSidedIdeal.mem_mk']
      exact ⟨f₀, hf₀I, hf₀deg, rfl⟩
    rw [hc, TwoSidedIdeal.mem_bot] at hmem
    exact hlc hmem
  have hone : (1 : k) ∈ J := by
    rcases hd J hJd with h | h
    · exact absurd h hJne
    · rw [h]; exact TwoSidedIdeal.mem_top _
  rw [hJ, TwoSidedIdeal.mem_mk'] at hone
  obtain ⟨g, hgI, hgd, hg1⟩ := hone
  refine ⟨n, g, hgI, ⟨hgd, hg1⟩, ?_⟩
  intro h hhI m hmn hmdeg
  by_contra hc
  exact absurd (hmin h hhI hc m hmdeg) (by omega)

/-- The engine shared by `isSimpleRing_of_not_inner` and `isSimpleRing_of_dSimple`: `k[x; d]` is
simple once every nonzero two-sided ideal has a monic element of minimal degree, every nonzero
`(n : k)` has a central inverse, and `d` is not inner. -/
theorem isSimpleRing_of_monic_minDegree [Nontrivial k] (d : RingDerivation k)
    (hmono : ∀ I : TwoSidedIdeal (DiffPoly d), I ≠ ⊥ → ∃ (n : ℕ) (g : DiffPoly d), g ∈ I ∧
      Monic d g n ∧ ∀ h ∈ I, ∀ m, m < n → DegLe d h m → h = 0)
    (hinv : ∀ n : ℕ, n ≠ 0 → ∃ u : k, (∀ x : k, u * x = x * u) ∧ (n : k) * u = 1)
    (hni : ¬ d.IsInner) : IsSimpleRing (DiffPoly d) := by
  classical
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro hI
  obtain ⟨n, g, hgI, hg, hmin⟩ := hmono I hI
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have h1 : g - 1 = 0 := by
      refine eq_zero_of_suppLe_zero (suppLe_sub hg.degLe (monic_one (d := d)).degLe) ?_
      have : coeff d (g - 1) 0 = coeff d g 0 - coeff d (1 : DiffPoly d) 0 := rfl
      rw [hg.coeff_eq_one, (monic_one (d := d)).coeff_eq_one, sub_self] at this
      exact this
    exact (sub_eq_zero.mp h1) ▸ hgI
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hgtop : ∀ b : k, coeff d (g * C d b) (m + 1) = b ∧
      coeff d (C d b * g) (m + 1) = b := by
    intro b
    constructor
    · have h := coeff_mul_top hg.degLe (degLe_C (d := d) b)
      rw [Nat.add_zero] at h
      rw [h, hg.coeff_eq_one, coeff_C, ite_eq_left rfl, one_mul]
    · rw [coeff_C_mul, hg.coeff_eq_one, mul_one]
  have hcomm : ∀ b : k, g * C d b = C d b * g := by
    intro b
    have hmem : g * C d b - C d b * g ∈ I :=
      I.sub_mem (I.mul_mem_right _ _ hgI) (I.mul_mem_left _ _ hgI)
    have hdegL : DegLe d (g * C d b) (m + 1) := by
      simpa using degLe_mul hg.degLe (degLe_C (d := d) b)
    have hdegR : DegLe d (C d b * g) (m + 1) := by
      simpa using degLe_mul (degLe_C (d := d) b) hg.degLe
    have hdeg : DegLe d (g * C d b - C d b * g) m := by
      intro j hj
      rcases eq_or_ne j (m + 1) with rfl | hne
      · have hc : coeff d (g * C d b - C d b * g) (m + 1)
            = coeff d (g * C d b) (m + 1) - coeff d (C d b * g) (m + 1) := rfl
        rw [(hgtop b).1, (hgtop b).2, sub_self] at hc
        exact hc
      · exact suppLe_sub hdegL hdegR j (by omega)
    exact sub_eq_zero.mp (hmin _ hmem m (by omega) hdeg)
  have key : ∀ b : k, ((m + 1 : ℕ) : k) * d b = b * coeff d g m - coeff d g m * b := by
    intro b
    have hXtop : coeff d (X d ^ (m + 1) : DiffPoly d) (m + 1) = 1 := by
      rw [X_pow, coeff_monomial, ite_eq_left rfl]
    have hXpred : coeff d (X d ^ (m + 1) : DiffPoly d) m = 0 := by
      rw [X_pow, coeff_monomial, ite_eq_right (by omega)]
    have hlow : DegLe d (g - X d ^ (m + 1)) m := by
      intro j hj
      rcases eq_or_ne j (m + 1) with rfl | hne
      · have hc : coeff d (g - X d ^ (m + 1)) (m + 1)
            = coeff d g (m + 1) - coeff d (X d ^ (m + 1)) (m + 1) := rfl
        rw [hg.coeff_eq_one, hXtop, sub_self] at hc
        exact hc
      · exact suppLe_sub hg.degLe (degLe_X_pow (d := d) (m + 1)) j (by omega)
    have hlowcoeff : coeff d (g - X d ^ (m + 1)) m = coeff d g m := by
      have hc : coeff d (g - X d ^ (m + 1)) m
          = coeff d g m - coeff d (X d ^ (m + 1)) m := rfl
      rw [hXpred, sub_zero] at hc
      exact hc
    have hL : coeff d (g * C d b) m = ((m + 1 : ℕ) : k) * d b + coeff d g m * b := by
      have hgsplit : g * C d b = X d ^ (m + 1) * C d b + (g - X d ^ (m + 1)) * C d b := by
        noncomm_ring
      have hadd : coeff d (X d ^ (m + 1) * C d b + (g - X d ^ (m + 1)) * C d b) m
          = coeff d (X d ^ (m + 1) * C d b) m
            + coeff d ((g - X d ^ (m + 1)) * C d b) m := rfl
      have h : coeff d ((g - X d ^ (m + 1)) * C d b) m
          = coeff d (g - X d ^ (m + 1)) m * b := by
        simpa using coeff_mul_top hlow (degLe_C (d := d) b)
      rw [hgsplit, hadd, coeff_X_pow_mul_C_pred, nsmul_eq_mul, h, hlowcoeff]
    have hR : coeff d (C d b * g) m = b * coeff d g m := coeff_C_mul b g m
    have heq : ((m + 1 : ℕ) : k) * d b + coeff d g m * b = b * coeff d g m := by
      rw [← hL, hcomm b, hR]
    rw [eq_sub_iff_add_eq]
    exact heq
  exfalso
  obtain ⟨u, hucent, hu⟩ := hinv (m + 1) (by omega)
  refine hni ⟨-(u * coeff d g m), fun a => ?_⟩
  have hda : d a = u * (((m + 1 : ℕ) : k) * d a) := by
    rw [← mul_assoc, hucent, hu, one_mul]
  rw [hda, key a, mul_sub, ← mul_assoc, ← mul_assoc, hucent a]
  noncomm_ring

/-! ### The theorem over a simple coefficient ring -/

/-- **`k[x; d]` is simple** for `k` a simple ring of characteristic `0` and `d` a non-inner
derivation of `k`.

This is `DartLean.OrePoly.isSimpleRing_of_not_inner`
with its division-ring hypothesis on the
coefficients weakened to simplicity, and specialized to `σ = id` — which is exactly DaRT's
description of `RING_000028`, so this is the engine of that ring's `PROP_000003` cell
(`DartLean/Slop/Rings/R_28/Properties.lean`).  `isSimpleRing_of_not_inner` itself cannot be
instantiated: its section
assumes `[DivisionRing K]`, and its non-innerness hypothesis is stated on the images `im σᵐ`
(which for `σ = id` are all of `k`, so the two hypotheses do agree once the coefficient ring is
weakened).

No hypothesis on zero divisors appears, and none is available: `k[x; d]` over a simple `k` need
not be a domain.  See the module docstring for where that would have mattered and why it does
not. -/
theorem isSimpleRing_of_not_inner [IsSimpleRing k] [CharZero k] (d : RingDerivation k)
    (hni : ¬ d.IsInner) : IsSimpleRing (DiffPoly d) :=
  isSimpleRing_of_monic_minDegree d (exists_monic_minDegree (d := d))
    (fun _ hn => exists_natCast_inv_center hn) hni

/-- A non-inner derivation lives on a nontrivial ring: on the zero ring every derivation is `0`,
which is inner. -/
theorem nontrivial_of_not_isInner (hni : ¬ d.IsInner) : Nontrivial k := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact hni ⟨0, fun a => Subsingleton.elim _ _⟩

/-- **`k[x; d]` is simple** for `k` a `d`-simple `ℚ`-algebra and `d` a non-inner derivation
(McConnell–Robson 1.8.4).  This is the form of the theorem DaRT's `RING_000028` now quotes. -/
theorem isSimpleRing_of_dSimple [Algebra ℚ k] (d : RingDerivation k)
    (hd : ∀ J : TwoSidedIdeal k, (∀ a ∈ J, d a ∈ J) → J = ⊥ ∨ J = ⊤)
    (hni : ¬ d.IsInner) : IsSimpleRing (DiffPoly d) := by
  have := nontrivial_of_not_isInner hni
  refine isSimpleRing_of_monic_minDegree d (exists_monic_minDegree_of_dSimple hd) ?_ hni
  intro n hn
  refine ⟨algebraMap ℚ k (n : ℚ)⁻¹, fun x => Algebra.commutes _ x, ?_⟩
  rw [← map_natCast (algebraMap ℚ k) n, ← map_mul, mul_inv_cancel₀ (by exact_mod_cast hn),
    map_one]

end DiffPoly

end DartLean
