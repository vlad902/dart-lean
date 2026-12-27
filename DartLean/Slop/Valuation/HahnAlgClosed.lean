module

public import DartLean.Slop.Valuation.HahnMaximal
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-!
# Hahn series fields with divisible value group are algebraically closed

**Superseded by `DartLean/Slop/Valuation/KaplanskyAlgClosed.lean`**: its
`isAlgClosed_hahnSeries_of_divisible`/`isAlgClosed_hahnSeries_rat` prove the same conclusion for
`Γ` merely divisible (not necessarily archimedean) and `k` algebraically closed of *any*
characteristic, via the congruence form of maximality instead of Newton-polygon induction. Kept
here for its self-contained Hensel-lemma route and because `HahnAlgClosed.Ov`/`res`/`mono`/`hensel`
are file-local infrastructure for that proof, not reused elsewhere; new code should use
`KaplanskyAlgClosed` instead of this file's `isAlgClosed_hahnSeries`/`isAlgClosed_hahnSeries_rat`
(`RING_000144` already migrated).

Let `Γ` be a divisible **archimedean** linearly ordered abelian group and `k` an algebraically
closed field of characteristic zero.  Then the Hahn series field `k((Γ)) = HahnSeries Γ k` is
algebraically closed (`isAlgClosed_hahnSeries`); in particular `k((x^ℚ))` is
(`isAlgClosed_hahnSeries_rat`).

This is the Kaplansky/Rayner theorem — a maximally complete valued field of residue
characteristic `0` with algebraically closed residue field and divisible value group is
algebraically closed (I. Kaplansky, *Maximal fields with valuations*, Duke Math. J. **9**
(1942), 303–321, Theorem 5; F. J. Rayner, *An algebraically closed field*, Glasgow Math. J. **9**
(1968), 146–151) — specialised to Hahn series, whose maximality is `HahnMaximal.lean`.  Nothing
in Mathlib covers it: there is no `Puiseux`, no `IsAlgClosed` statement for `HahnSeries` or
`LaurentSeries`, and no ramification formula for general valued fields.

## Main results

* `Ov Γ k` — the canonical valuation subring `{f | 0 ≤ v f}`, with residue map
  `res Γ k : Ov Γ k →+* k`, `f ↦ f.coeff 0`, and `res x = 0 ↔ 0 < v x` (`res_eq_zero_iff'`).
* `hensel` — **Hensel's lemma** for `Ov Γ k` (`Γ` archimedean): if `res (g.eval a) = 0` and
  `res (g'.eval a) ≠ 0` then `g` has a root congruent to `a`.  Proved by Newton iteration; the
  limit is supplied by `HahnMaximal.isMaximalCongruence` (Kaplansky maximality) applied to the
  system of congruences `x ≡ aₙ mod {v ≥ 2ⁿδ}`, and `Archimedean Γ` makes `2ⁿδ` cofinal so the
  limit is an honest root.
* `exists_root_of_level` — **the main induction.**  If the residual polynomial `ḡ ∈ k[X]` of
  `g ∈ (Ov Γ k)[X]` vanishes to order exactly `m ≥ 1` at `0`, then `g` has a root of strictly
  positive valuation.
* `isAlgClosed_hahnSeries`, `isAlgClosed_hahnSeries_rat`.

## The proof of `exists_root_of_level`

Strong induction on `m`.  For `m = 1` the residual root `0` is simple, so `hensel` applies.
For `m ≥ 2`:

1. `g'` has level exactly `m - 1` (characteristic zero: the `Z^{m-1}`-coefficient of `ḡ'` is
   `m · ḡ_m ≠ 0`), so by induction `g'` has a root `β` with `v β > 0`.
2. Put `h := g(X + β)`.  Since `v β > 0`, `h̄ = ḡ`, so `h` still has level `m`; and by
   construction **`h` has vanishing linear coefficient** (`h₁ = g'(β) = 0`).  This is the
   substitute for the classical Tschirnhaus depression, which cannot be applied to a *cluster*
   of roots — and it is the step that makes the induction terminate.
3. Newton-polygon rescaling: let `γ := min_{j < m, h_j ≠ 0} v(h_j)/(m - j)` (this is where `Γ`
   divisible is used), `t := x^γ`, and `q(W) := t^{-m} h(tW)`.  Then `q ∈ (Ov Γ k)[X]`, its
   residual polynomial `q̄` has degree **exactly** `m`, has a nonzero coefficient in some degree
   `j₁ < m`, and has vanishing linear coefficient.
4. `k` algebraically closed gives a root `α` of `q̄`, and its multiplicity `μ` satisfies
   `1 ≤ μ < m`: if `μ = m` then `q̄ = c(W - α)^m`, whose linear coefficient `c·m·(-α)^{m-1}`
   vanishes only for `α = 0` (characteristic zero!), and `α = 0` would force `q̄ = cW^m`,
   contradicting step 3.  Induction applied to `q(W + α)` at level `μ` finishes.

Only the *simple-root* form of Hensel's lemma is needed anywhere; no Hensel factorisation and
no transfinite (pseudo-convergence) recursion.

## The `Archimedean Γ` hypothesis

It is used **only** in `hensel`, to know that the Newton iteration's valuations `2ⁿδ` are
cofinal in `Γ`.  Kaplansky's theorem is true without it, but removing it would require running
the root-finding transfinitely instead of over `ℕ`.  `Γ = ℚ` is archimedean, so this costs
nothing for `RING_000144`.
-/

noncomputable section

namespace DartLean
namespace HahnAlgClosed

open Polynomial

universe u₁ u₂

variable {Γ : Type u₁} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {k : Type u₂} [Field k]

/-! ### The valuation subring and its residue map -/

variable (Γ k) in
/-- The canonical valuation subring `{f | 0 ≤ v f}` of the Hahn series field. -/
def Ov : ValuationSubring (HahnSeries Γ k) where
  carrier := {f | 0 ≤ HahnSeries.addVal Γ k f}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, AddValuation.map_mul] at *
    exact add_nonneg ha hb
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    exact le_trans (le_min ha hb) (AddValuation.map_add _ _ _)
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simpa using ha
  mem_or_inv_mem' := by
    intro f
    rcases eq_or_ne f 0 with rfl | hf
    · left; simp
    have h1 : HahnSeries.addVal Γ k f + HahnSeries.addVal Γ k f⁻¹ = 0 := by
      rw [← AddValuation.map_mul, mul_inv_cancel₀ hf, AddValuation.map_one]
    rcases le_total 0 (HahnSeries.addVal Γ k f) with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      calc (0 : WithTop Γ) = HahnSeries.addVal Γ k f + HahnSeries.addVal Γ k f⁻¹ := h1.symm
        _ ≤ 0 + HahnSeries.addVal Γ k f⁻¹ := by gcongr
        _ = HahnSeries.addVal Γ k f⁻¹ := zero_add _

theorem mem_Ov {f : HahnSeries Γ k} : f ∈ Ov Γ k ↔ 0 ≤ HahnSeries.addVal Γ k f := Iff.rfl

theorem Ov_val_nonneg (a : Ov Γ k) : 0 ≤ HahnSeries.addVal Γ k (a : HahnSeries Γ k) := a.property

/-- **Kaplansky maximality for `Ov`.** -/
theorem Ov_isMaximalCongruence : Torch.IsMaximalCongruence (Ov Γ k) :=
  HahnMaximal.isMaximalCongruence fun _ => mem_Ov


/-! ### Basic valuation lemmas -/

theorem addVal_eq_top_iff {f : HahnSeries Γ k} : HahnSeries.addVal Γ k f = ⊤ ↔ f = 0 := by
  constructor
  · intro h
    by_contra hf
    rw [HahnSeries.addVal_apply_of_ne hf] at h
    exact (WithTop.coe_ne_top) h
  · rintro rfl; simp

theorem addVal_ne_top {f : HahnSeries Γ k} (hf : f ≠ 0) : HahnSeries.addVal Γ k f ≠ ⊤ :=
  fun h => hf (addVal_eq_top_iff.mp h)

/-- If `v b = 0` then dividing by `b` does not change the valuation. -/
theorem addVal_div_of_val_zero {a b : HahnSeries Γ k} (hb : HahnSeries.addVal Γ k b = 0) :
    HahnSeries.addVal Γ k (a / b) = HahnSeries.addVal Γ k a := by
  have hb0 : b ≠ 0 := by
    intro h; rw [h] at hb; simp at hb
  have : a = a / b * b := by field_simp
  conv_rhs => rw [this]
  rw [AddValuation.map_mul, hb, add_zero]

/-- The monomial `t^γ`. -/
def mono (γ : Γ) : HahnSeries Γ k := HahnSeries.single γ (1 : k)

omit [AddCommGroup Γ] [IsOrderedAddMonoid Γ] in
theorem mono_ne_zero (γ : Γ) : (mono γ : HahnSeries Γ k) ≠ 0 := by
  simp [mono]

@[simp] theorem addVal_mono (γ : Γ) :
    HahnSeries.addVal Γ k (mono γ) = ((γ : Γ) : WithTop Γ) := by
  rw [HahnSeries.addVal_apply_of_ne (mono_ne_zero γ), mono, HahnSeries.order_single one_ne_zero]

theorem mono_mul (a b : Γ) : (mono a : HahnSeries Γ k) * mono b = mono (a + b) := by
  rw [mono, mono, mono, HahnSeries.single_mul_single, one_mul]

omit [IsOrderedAddMonoid Γ] in
@[simp] theorem mono_zero : (mono 0 : HahnSeries Γ k) = 1 := by
  rw [mono]; rfl

theorem mono_pow (a : Γ) (n : ℕ) : (mono a : HahnSeries Γ k) ^ n = mono (n • a) := by
  rw [mono, mono, HahnSeries.single_pow, one_pow]

/-! ### The residue map -/

theorem coeff_zero_mul_of_nonneg {x y : HahnSeries Γ k}
    (hx : 0 ≤ HahnSeries.addVal Γ k x) (hy : 0 ≤ HahnSeries.addVal Γ k y) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  classical
  rw [HahnSeries.coeff_mul]
  have hsub : ∀ p ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support (0 : Γ),
      p = ((0 : Γ), (0 : Γ)) := by
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    obtain ⟨hp1, hp2, hp3⟩ := hp
    have h1 : (0 : Γ) ≤ p.1 := by
      have hle := HahnSeries.addVal_le_of_coeff_ne_zero (x := x) (g := p.1)
        ((HahnSeries.mem_support _ _).mp hp1)
      have : ((0 : Γ) : WithTop Γ) ≤ ((p.1 : Γ) : WithTop Γ) := le_trans hx hle
      exact_mod_cast this
    have h2 : (0 : Γ) ≤ p.2 := by
      have hle := HahnSeries.addVal_le_of_coeff_ne_zero (x := y) (g := p.2)
        ((HahnSeries.mem_support _ _).mp hp2)
      have : ((0 : Γ) : WithTop Γ) ≤ ((p.2 : Γ) : WithTop Γ) := le_trans hy hle
      exact_mod_cast this
    have e1 : p.1 = 0 := by
      have : p.1 ≤ p.1 + p.2 := le_add_of_nonneg_right h2
      rw [hp3] at this
      exact le_antisymm this h1
    have e2 : p.2 = 0 := by
      have : p.2 ≤ p.1 + p.2 := le_add_of_nonneg_left h1
      rw [hp3] at this
      exact le_antisymm this h2
    exact Prod.ext e1 e2
  by_cases hmem : ((0 : Γ), (0 : Γ)) ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support (0 : Γ)
  · have heq : Finset.antidiagonal x.isPWO_support y.isPWO_support (0 : Γ) =
        {((0 : Γ), (0 : Γ))} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, hsub⟩
    rw [heq, Finset.sum_singleton]
  · have hempty : Finset.antidiagonal x.isPWO_support y.isPWO_support (0 : Γ) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      exact hmem ((hsub p hp) ▸ hp)
    rw [hempty, Finset.sum_empty]
    rw [Finset.mem_antidiagonal] at hmem
    push Not at hmem
    by_cases hx0 : x.coeff 0 = 0
    · rw [hx0, zero_mul]
    · have := hmem ((HahnSeries.mem_support _ _).mpr hx0)
      by_cases hy0 : y.coeff 0 = 0
      · rw [hy0, mul_zero]
      · exact absurd (add_zero (0 : Γ)) (by simpa using this ((HahnSeries.mem_support _ _).mpr hy0))

variable (Γ k) in
/-- The residue map of the Hahn valuation ring: the coefficient at `0`. -/
def res : Ov Γ k →+* k where
  toFun a := (a : HahnSeries Γ k).coeff 0
  map_one' := by
    change ((1 : Ov Γ k) : HahnSeries Γ k).coeff 0 = 1
    simp [HahnSeries.coeff_one]
  map_zero' := by
    change ((0 : Ov Γ k) : HahnSeries Γ k).coeff 0 = 0
    simp
  map_add' a b := by
    change ((a + b : Ov Γ k) : HahnSeries Γ k).coeff 0 = _
    push_cast
    simp
  map_mul' a b := by
    change ((a * b : Ov Γ k) : HahnSeries Γ k).coeff 0 = _
    have : ((a * b : Ov Γ k) : HahnSeries Γ k)
        = (a : HahnSeries Γ k) * (b : HahnSeries Γ k) := by push_cast; ring
    rw [this, coeff_zero_mul_of_nonneg a.property b.property]

theorem res_apply (a : Ov Γ k) : res Γ k a = (a : HahnSeries Γ k).coeff 0 := rfl

theorem res_ne_zero_iff (a : Ov Γ k) :
    res Γ k a ≠ 0 ↔ HahnSeries.addVal Γ k (a : HahnSeries Γ k) = 0 := by
  constructor
  · intro h
    exact le_antisymm (HahnSeries.addVal_le_of_coeff_ne_zero h) a.property
  · intro h
    have hne : (a : HahnSeries Γ k) ≠ 0 := by
      intro h0; rw [h0] at h; simp at h
    rw [HahnSeries.addVal_apply_of_ne hne] at h
    have hord : (a : HahnSeries Γ k).order = 0 := by exact_mod_cast h
    rw [res_apply, ← hord]
    exact fun hc => hne (HahnSeries.coeff_order_eq_zero.mp hc)

theorem res_eq_zero_iff (a : Ov Γ k) :
    res Γ k a = 0 ↔ 0 < HahnSeries.addVal Γ k (a : HahnSeries Γ k) := by
  have hiff := res_ne_zero_iff a
  constructor
  · intro h
    have h2 : HahnSeries.addVal Γ k (a : HahnSeries Γ k) ≠ 0 := fun hv => (hiff.mpr hv) h
    exact lt_of_le_of_ne a.property (Ne.symm h2)
  · intro h
    by_contra hr
    exact absurd (hiff.mp hr) (ne_of_gt h)

/-- An element of `k`, viewed inside `Ov`. -/
def emb (c : k) : Ov Γ k :=
  ⟨HahnSeries.C c, by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [mem_Ov, HahnSeries.addVal_apply_of_ne (by simpa [HahnSeries.C_apply] using hc),
        HahnSeries.C_apply, HahnSeries.order_single hc]
      exact le_rfl⟩

@[simp] theorem res_emb (c : k) : res Γ k (emb c) = c := by
  simp [res_apply, emb, HahnSeries.C_apply]


/-! ### Newton iteration: Hensel's lemma for a simple root -/

/-- The inverse inside `Ov` of an element of valuation `0` (junk value `1` otherwise). -/
def invOv (u : Ov Γ k) : Ov Γ k :=
  if h : HahnSeries.addVal Γ k (u : HahnSeries Γ k) = 0 then
    ⟨(u : HahnSeries Γ k)⁻¹, by
      have hu : (u : HahnSeries Γ k) ≠ 0 := by
        intro h0; rw [h0] at h; simp at h
      have hsum : HahnSeries.addVal Γ k (u : HahnSeries Γ k) +
          HahnSeries.addVal Γ k ((u : HahnSeries Γ k)⁻¹) = 0 := by
        rw [← AddValuation.map_mul, mul_inv_cancel₀ hu, AddValuation.map_one]
      rw [h, zero_add] at hsum
      rw [mem_Ov, hsum]⟩
  else 1

theorem invOv_mul {u : Ov Γ k} (h : HahnSeries.addVal Γ k (u : HahnSeries Γ k) = 0) :
    invOv u * u = 1 := by
  have hu : (u : HahnSeries Γ k) ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  apply Subtype.ext
  rw [invOv, dite_eq_left h]
  push_cast
  field_simp

theorem addVal_invOv {u : Ov Γ k} (h : HahnSeries.addVal Γ k (u : HahnSeries Γ k) = 0) :
    HahnSeries.addVal Γ k ((invOv u : Ov Γ k) : HahnSeries Γ k) = 0 := by
  have h1 : (invOv u : HahnSeries Γ k) * (u : HahnSeries Γ k) = 1 := by
    have := invOv_mul h
    have h2 : ((invOv u * u : Ov Γ k) : HahnSeries Γ k) = ((1 : Ov Γ k) : HahnSeries Γ k) := by
      rw [this]
    rw [show ((invOv u * u : Ov Γ k) : HahnSeries Γ k)
        = (invOv u : HahnSeries Γ k) * (u : HahnSeries Γ k) by push_cast; ring] at h2
    rw [h2]
    push_cast
    ring
  have h3 : HahnSeries.addVal Γ k ((invOv u : Ov Γ k) : HahnSeries Γ k) +
      HahnSeries.addVal Γ k (u : HahnSeries Γ k) = 0 := by
    rw [← AddValuation.map_mul, h1, AddValuation.map_one]
  rw [h, add_zero] at h3
  exact h3

variable (Γ k) in
/-- The ideal of elements of `Ov` of valuation at least `γ`. -/
def valIdeal (γ : Γ) : Ideal (Ov Γ k) where
  carrier := {y : Ov Γ k | ((γ : Γ) : WithTop Γ) ≤ HahnSeries.addVal Γ k (y : HahnSeries Γ k)}
  zero_mem' := by
    change ((γ : Γ) : WithTop Γ) ≤ HahnSeries.addVal Γ k ((0 : Ov Γ k) : HahnSeries Γ k)
    rw [show ((0 : Ov Γ k) : HahnSeries Γ k) = 0 by push_cast; ring, AddValuation.map_zero]
    exact le_top
  add_mem' := by
    intro x y hx hy
    change ((γ : Γ) : WithTop Γ) ≤ _
    rw [show ((x + y : Ov Γ k) : HahnSeries Γ k)
        = (x : HahnSeries Γ k) + (y : HahnSeries Γ k) by push_cast; ring]
    exact le_trans (le_min hx hy) (AddValuation.map_add _ _ _)
  smul_mem' := by
    intro c x hx
    change ((γ : Γ) : WithTop Γ) ≤ _
    rw [smul_eq_mul, show ((c * x : Ov Γ k) : HahnSeries Γ k)
        = (c : HahnSeries Γ k) * (x : HahnSeries Γ k) by push_cast; ring, AddValuation.map_mul]
    calc ((γ : Γ) : WithTop Γ) ≤ HahnSeries.addVal Γ k (x : HahnSeries Γ k) := hx
      _ ≤ _ := le_add_of_nonneg_left c.property

theorem mem_valIdeal {γ : Γ} {y : Ov Γ k} :
    y ∈ valIdeal Γ k γ ↔ ((γ : Γ) : WithTop Γ) ≤ HahnSeries.addVal Γ k (y : HahnSeries Γ k) :=
  Iff.rfl


/-! ### The valuation on `Ov` -/

variable (Γ k) in
/-- The restriction of the Hahn valuation to `Ov`, as an `AddValuation`. -/
def V : AddValuation (Ov Γ k) (WithTop Γ) :=
  (HahnSeries.addVal Γ k).comap ((Ov Γ k).toSubring.subtype)

theorem V_apply (x : Ov Γ k) : V Γ k x = HahnSeries.addVal Γ k (x : HahnSeries Γ k) := rfl

theorem V_nonneg (x : Ov Γ k) : 0 ≤ V Γ k x := x.property

theorem res_eq_zero_iff' (x : Ov Γ k) : res Γ k x = 0 ↔ 0 < V Γ k x := res_eq_zero_iff x

theorem res_ne_zero_iff' (x : Ov Γ k) : res Γ k x ≠ 0 ↔ V Γ k x = 0 := res_ne_zero_iff x

theorem V_eq_top_iff {x : Ov Γ k} : V Γ k x = ⊤ ↔ x = 0 := by
  rw [V_apply, addVal_eq_top_iff]
  exact ⟨fun h => Subtype.ext (by rw [h]; rfl), fun h => by rw [h]; rfl⟩

theorem V_ne_top {x : Ov Γ k} (hx : x ≠ 0) : V Γ k x ≠ ⊤ := fun h => hx (V_eq_top_iff.mp h)

theorem mem_valIdeal' {γ : Γ} {y : Ov Γ k} :
    y ∈ valIdeal Γ k γ ↔ ((γ : Γ) : WithTop Γ) ≤ V Γ k y := Iff.rfl

theorem V_invOv {u : Ov Γ k} (h : V Γ k u = 0) : V Γ k (invOv u) = 0 := addVal_invOv h


theorem nsmul_le_nsmul_of_le {a : Γ} (ha : 0 ≤ a) {p q : ℕ} (h : p ≤ q) : p • a ≤ q • a := by
  obtain ⟨t, rfl⟩ := Nat.le.dest h
  rw [add_nsmul]
  exact le_add_of_nonneg_right (nsmul_nonneg ha t)

/-- One Newton step for `g` at `x`. -/
def nstep (g : (Ov Γ k)[X]) (x : Ov Γ k) : Ov Γ k :=
  x - g.eval x * invOv ((derivative g).eval x)

/-- **Quadratic convergence of the Newton step.** -/
theorem nstep_spec (g : (Ov Γ k)[X]) (x : Ov Γ k) (γ : Γ) (hγ : 0 < γ)
    (hd : V Γ k ((derivative g).eval x) = 0)
    (hv : ((γ : Γ) : WithTop Γ) ≤ V Γ k (g.eval x)) :
    ((γ : Γ) : WithTop Γ) ≤ V Γ k (nstep g x - x) ∧
    ((γ + γ : Γ) : WithTop Γ) ≤ V Γ k (g.eval (nstep g x)) ∧
    V Γ k ((derivative g).eval (nstep g x)) = 0 := by
  have hy : nstep g x - x = -(g.eval x * invOv ((derivative g).eval x)) := by
    rw [nstep]; ring
  have hVy : V Γ k (nstep g x - x) = V Γ k (g.eval x) := by
    rw [hy, AddValuation.map_neg, AddValuation.map_mul, V_invOv hd, add_zero]
  have h1 : ((γ : Γ) : WithTop Γ) ≤ V Γ k (nstep g x - x) := by rw [hVy]; exact hv
  refine ⟨h1, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := Polynomial.binom_expansion g x (nstep g x - x)
    rw [show x + (nstep g x - x) = nstep g x from by ring] at hq
    have huy : (derivative g).eval x * (nstep g x - x) = -(g.eval x) := by
      rw [hy]
      calc (derivative g).eval x * -(g.eval x * invOv ((derivative g).eval x))
          = -(g.eval x * (invOv ((derivative g).eval x) * (derivative g).eval x)) := by ring
        _ = -(g.eval x) := by rw [invOv_mul hd, mul_one]
    rw [huy] at hq
    have hq2 : g.eval (nstep g x) = q * (nstep g x - x) ^ 2 := by rw [hq]; ring
    have hsq : V Γ k ((nstep g x - x) ^ 2)
        = V Γ k (nstep g x - x) + V Γ k (nstep g x - x) := by
      rw [sq, AddValuation.map_mul]
    rw [hq2, AddValuation.map_mul, hsq]
    calc ((γ + γ : Γ) : WithTop Γ) = ((γ : Γ) : WithTop Γ) + ((γ : Γ) : WithTop Γ) :=
          WithTop.coe_add ..
      _ ≤ V Γ k (nstep g x - x) + V Γ k (nstep g x - x) := add_le_add h1 h1
      _ ≤ V Γ k q + (V Γ k (nstep g x - x) + V Γ k (nstep g x - x)) :=
          le_add_of_nonneg_left (V_nonneg q)
  · obtain ⟨r, hr⟩ := Polynomial.sub_dvd_eval_sub (nstep g x) x (derivative g)
    have hVr : ((γ : Γ) : WithTop Γ) ≤
        V Γ k ((derivative g).eval (nstep g x) - (derivative g).eval x) := by
      rw [hr, AddValuation.map_mul]
      exact le_trans h1 (le_add_of_nonneg_right (V_nonneg r))
    have hlt : V Γ k ((derivative g).eval x) <
        V Γ k ((derivative g).eval (nstep g x) - (derivative g).eval x) := by
      rw [hd]
      exact lt_of_lt_of_le (by exact_mod_cast hγ) hVr
    have heq := (V Γ k).map_add_eq_of_lt_left hlt
    rw [show (derivative g).eval x + ((derivative g).eval (nstep g x) - (derivative g).eval x)
        = (derivative g).eval (nstep g x) from by ring] at heq
    rw [heq, hd]

/-- **Hensel's lemma for the Hahn valuation ring**: a simple root of the residual polynomial
lifts to a root in `Ov`. -/
theorem hensel [Archimedean Γ] (g : (Ov Γ k)[X]) (a : Ov Γ k)
    (h0 : res Γ k (g.eval a) = 0) (h1 : res Γ k ((derivative g).eval a) ≠ 0) :
    ∃ z : Ov Γ k, res Γ k (z - a) = 0 ∧ g.eval z = 0 := by
  classical
  by_cases hg0 : g.eval a = 0
  · exact ⟨a, by simp, hg0⟩
  obtain ⟨δ, hδpos, hδle⟩ : ∃ δ : Γ, 0 < δ ∧ ((δ : Γ) : WithTop Γ) ≤ V Γ k (g.eval a) := by
    have hpos := (res_eq_zero_iff' _).mp h0
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (V_ne_top hg0)
    refine ⟨d, ?_, le_of_eq hd⟩
    rw [← hd] at hpos
    exact_mod_cast hpos
  have hd0 : V Γ k ((derivative g).eval a) = 0 := (res_ne_zero_iff' _).mp h1
  obtain ⟨c, hc0, hcs⟩ : ∃ c : ℕ → Ov Γ k, c 0 = a ∧ ∀ n, c (n + 1) = nstep g (c n) :=
    ⟨fun n => (nstep g)^[n] a, rfl, fun n => Function.iterate_succ_apply' _ _ _⟩
  have hpow : ∀ n : ℕ, (0 : Γ) < 2 ^ n • δ := by
    intro n
    have h1 : (1 : ℕ) • δ ≤ 2 ^ n • δ := nsmul_le_nsmul_of_le hδpos.le Nat.one_le_two_pow
    rw [one_nsmul] at h1
    exact lt_of_lt_of_le hδpos h1
  have main : ∀ n, ((2 ^ n • δ : Γ) : WithTop Γ) ≤ V Γ k (g.eval (c n)) ∧
      V Γ k ((derivative g).eval (c n)) = 0 := by
    intro n
    induction n with
    | zero => rw [hc0]; exact ⟨by simpa using hδle, hd0⟩
    | succ n ih =>
      obtain ⟨hv, hd⟩ := ih
      obtain ⟨-, h2, h3⟩ := nstep_spec g (c n) (2 ^ n • δ) (hpow n) hd hv
      rw [← hcs n] at h2 h3
      refine ⟨?_, h3⟩
      have : (2 ^ (n + 1) • δ : Γ) = 2 ^ n • δ + 2 ^ n • δ := by
        rw [pow_succ, mul_comm, mul_nsmul, two_nsmul, smul_add]
      rw [this]
      exact h2
  have hstep : ∀ n, ((2 ^ n • δ : Γ) : WithTop Γ) ≤ V Γ k (c (n + 1) - c n) := by
    intro n
    obtain ⟨hv, hd⟩ := main n
    have := (nstep_spec g (c n) (2 ^ n • δ) (hpow n) hd hv).1
    rwa [← hcs n] at this
  have htel : ∀ n m : ℕ, ((2 ^ n • δ : Γ) : WithTop Γ) ≤ V Γ k (c (n + m) - c n) := by
    intro n m
    induction m with
    | zero =>
      rw [show c (n + 0) - c n = 0 from by simp, AddValuation.map_zero]
      exact le_top
    | succ m ih =>
      have e : c (n + (m + 1)) - c n = (c (n + m + 1) - c (n + m)) + (c (n + m) - c n) := by
        rw [show n + (m + 1) = n + m + 1 from by ring]; ring
      rw [e]
      refine le_trans (le_min ?_ ih) (AddValuation.map_add _ _ _)
      refine le_trans ?_ (hstep (n + m))
      exact_mod_cast nsmul_le_nsmul_of_le hδpos.le (Nat.pow_le_pow_right (by norm_num)
        (Nat.le_add_right n m))
  obtain ⟨z, hz⟩ := Ov_isMaximalCongruence (ULift ℕ) (fun i => c i.down)
      (fun i => valIdeal Γ k (2 ^ i.down • δ)) (by
        intro i j
        rcases le_total i.down j.down with h | h
        · refine Ideal.mem_sup_left ?_
          rw [mem_valIdeal', AddValuation.map_sub_swap]
          obtain ⟨t, ht⟩ := Nat.le.dest h
          have := htel i.down t
          rwa [ht] at this
        · refine Ideal.mem_sup_right ?_
          rw [mem_valIdeal']
          obtain ⟨t, ht⟩ := Nat.le.dest h
          have := htel j.down t
          rwa [ht] at this)
  have hzc : ∀ n : ℕ, ((2 ^ n • δ : Γ) : WithTop Γ) ≤ V Γ k (z - c n) := fun n => hz ⟨n⟩
  have hgz : ∀ n : ℕ, ((2 ^ n • δ : Γ) : WithTop Γ) ≤ V Γ k (g.eval z) := by
    intro n
    obtain ⟨r, hr⟩ := Polynomial.sub_dvd_eval_sub z (c n) g
    have hA : ((2 ^ n • δ : Γ) : WithTop Γ) ≤ V Γ k (g.eval z - g.eval (c n)) := by
      rw [hr, AddValuation.map_mul]
      exact le_trans (hzc n) (le_add_of_nonneg_right (V_nonneg r))
    have hB := (main n).1
    rw [show g.eval z = (g.eval z - g.eval (c n)) + g.eval (c n) from by ring]
    exact le_trans (le_min hA hB) (AddValuation.map_add _ _ _)
  have hgz0 : g.eval z = 0 := by
    by_contra hne
    obtain ⟨o, ho⟩ := WithTop.ne_top_iff_exists.mp (V_ne_top hne)
    obtain ⟨n, hn⟩ := Archimedean.arch o hδpos
    have hA : n • δ < (n + 1) • δ := by
      rw [succ_nsmul]
      exact lt_add_of_pos_right _ hδpos
    have hB : ((n + 1) • δ : Γ) ≤ 2 ^ (n + 1) • δ :=
      nsmul_le_nsmul_of_le hδpos.le (Nat.lt_two_pow_self (n := n + 1)).le
    have hlt : o < (2 ^ (n + 1) • δ : Γ) := lt_of_le_of_lt hn (lt_of_lt_of_le hA hB)
    have hge : (2 ^ (n + 1) • δ : Γ) ≤ o := by
      have := hgz (n + 1)
      rw [← ho] at this
      exact_mod_cast this
    exact absurd hge (not_le.mpr hlt)
  refine ⟨z, ?_, hgz0⟩
  rw [res_eq_zero_iff']
  have hlast := hzc 0
  rw [hc0, pow_zero, one_nsmul] at hlast
  refine lt_of_lt_of_le ?_ hlast
  exact_mod_cast hδpos


/-! ### Shifting to a root of the residual polynomial -/

theorem coeff_map_res (g : (Ov Γ k)[X]) (j : ℕ) :
    (g.map (res Γ k)).coeff j = res Γ k (g.coeff j) := Polynomial.coeff_map _ _

theorem map_res_comp_shift (g : (Ov Γ k)[X]) (b : Ov Γ k) :
    (g.comp (X + C b)).map (res Γ k) = (g.map (res Γ k)).comp (X + C (res Γ k b)) := by
  rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]

/-- **Shifting to a root of the residual polynomial.**  If `α` is a root of `ḡ` of multiplicity
`μ`, then `g (X + α)` has residual polynomial vanishing to order exactly `μ` at `0`. -/
theorem level_of_shift (g : (Ov Γ k)[X]) (α : k) (μ : ℕ)
    (hp : g.map (res Γ k) ≠ 0) (hα : (g.map (res Γ k)).eval α = 0)
    (hμ : μ = (g.map (res Γ k)).rootMultiplicity α) :
    1 ≤ μ ∧ (∀ j < μ, res Γ k ((g.comp (X + C (emb α))).coeff j) = 0) ∧
      res Γ k ((g.comp (X + C (emb α))).coeff μ) ≠ 0 := by
  classical
  set p : k[X] := g.map (res Γ k) with hpdef
  set q : k[X] := p /ₘ (X - C α) ^ p.rootMultiplicity α with hqdef
  have hfac : (X - C α) ^ p.rootMultiplicity α * q = p :=
    Polynomial.pow_mul_divByMonic_rootMultiplicity_eq p α
  have hqα : q.eval α ≠ 0 := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero α hp
  have hμpos : 1 ≤ μ := by
    rw [hμ]
    exact (Polynomial.rootMultiplicity_pos hp).mpr hα
  set Q : k[X] := q.comp (X + C α) with hQdef
  have hshift : (g.comp (X + C (emb α))).map (res Γ k) = X ^ μ * Q := by
    rw [map_res_comp_shift, res_emb, ← hpdef, ← hfac, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, hμ]
    congr 1
    rw [add_sub_cancel_right]
  have hcoeff : ∀ j, res Γ k ((g.comp (X + C (emb α))).coeff j) = (X ^ μ * Q).coeff j := by
    intro j
    rw [← coeff_map_res, hshift]
  refine ⟨hμpos, fun j hj => ?_, ?_⟩
  · rw [hcoeff j, mul_comm, Polynomial.coeff_mul_X_pow', ite_eq_right (by omega)]
  · rw [hcoeff μ, mul_comm, Polynomial.coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, hQdef, Polynomial.eval_comp]
    simpa using hqα


/-! ### Newton-polygon scaling -/

theorem eval_mkPoly {R : Type*} [CommRing R] (N : ℕ) (a : ℕ → R) (x : R) :
    (∑ j ∈ Finset.range N, C (a j) * X ^ j).eval x = ∑ j ∈ Finset.range N, a j * x ^ j := by
  simp [Polynomial.eval_finsetSum]

theorem coeff_mkPoly {R : Type*} [CommRing R] (N : ℕ) (a : ℕ → R) (i : ℕ) :
    (∑ j ∈ Finset.range N, C (a j) * X ^ j).coeff i = if i < N then a i else 0 := by
  classical
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range N) i a]
  simp

/-- **The Newton-polygon rescaling** `q(W) = t^{-m} p(tW)` with `t = mono γ`, as a polynomial
over `Ov`. -/
theorem exists_scale (p : (HahnSeries Γ k)[X]) (γ : Γ) (m : ℕ)
    (hint : ∀ j, 0 ≤ HahnSeries.addVal Γ k (p.coeff j * mono (j • γ - m • γ))) :
    ∃ q : (Ov Γ k)[X],
      (∀ j, ((q.coeff j : Ov Γ k) : HahnSeries Γ k) = p.coeff j * mono (j • γ - m • γ)) ∧
      (∀ w : Ov Γ k, ((q.eval w : Ov Γ k) : HahnSeries Γ k) * mono (m • γ)
          = p.eval (mono γ * (w : HahnSeries Γ k))) := by
  classical
  set a : ℕ → Ov Γ k := fun j => ⟨p.coeff j * mono (j • γ - m • γ), hint j⟩ with hadef
  refine ⟨∑ j ∈ Finset.range (p.natDegree + 1), C (a j) * X ^ j, ?_, ?_⟩
  · intro j
    rw [coeff_mkPoly]
    by_cases hj : j < p.natDegree + 1
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj]
      have hz : p.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hz, zero_mul]
      rfl
  · intro w
    rw [eval_mkPoly]
    have hcoe : ((∑ j ∈ Finset.range (p.natDegree + 1), a j * w ^ j : Ov Γ k) :
          HahnSeries Γ k)
        = ∑ j ∈ Finset.range (p.natDegree + 1),
            ((a j : HahnSeries Γ k) * (w : HahnSeries Γ k) ^ j) := by
      push_cast
      rfl
    rw [hcoe, Polynomial.eval_eq_sum_range (p := p), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have haj : ((a j : Ov Γ k) : HahnSeries Γ k) = p.coeff j * mono (j • γ - m • γ) := rfl
    rw [haj]
    have hm : (mono (j • γ - m • γ) : HahnSeries Γ k) * mono (m • γ) = mono (j • γ) := by
      rw [mono_mul, sub_add_cancel]
    calc p.coeff j * mono (j • γ - m • γ) * (w : HahnSeries Γ k) ^ j * mono (m • γ)
        = p.coeff j * (mono (j • γ - m • γ) * mono (m • γ)) * (w : HahnSeries Γ k) ^ j := by ring
      _ = p.coeff j * mono (j • γ) * (w : HahnSeries Γ k) ^ j := by rw [hm]
      _ = p.coeff j * (mono γ * (w : HahnSeries Γ k)) ^ j := by rw [mul_pow, mono_pow]; ring


/-! ### Two combinatorial lemmas about the residual polynomial -/

theorem nsmul_mono {a b : Γ} (h : a ≤ b) (n : ℕ) : n • a ≤ n • b := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact add_le_add ih h

theorem nsmul_nonpos_of_nonpos {a : Γ} (ha : a ≤ 0) (n : ℕ) : n • a ≤ 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul]; exact add_nonpos ih ha

/-- Differentiating drops the level of the residual polynomial by exactly one
(characteristic zero). -/
theorem level_derivative [CharZero k] (g : (Ov Γ k)[X]) (m : ℕ) (hm : 1 ≤ m)
    (hlow : ∀ j < m, res Γ k (g.coeff j) = 0) (hmid : res Γ k (g.coeff m) ≠ 0) :
    (∀ j < m - 1, res Γ k ((derivative g).coeff j) = 0) ∧
      res Γ k ((derivative g).coeff (m - 1)) ≠ 0 := by
  constructor
  · intro j hj
    rw [Polynomial.coeff_derivative, map_mul, hlow (j + 1) (by omega), zero_mul]
  · have hmm : m - 1 + 1 = m := by omega
    have hcast : ((m - 1 : ℕ) : Ov Γ k) + 1 = ((m : ℕ) : Ov Γ k) := by
      have hc := congrArg (fun n : ℕ => ((n : Ov Γ k))) hmm
      simpa using hc
    rw [Polynomial.coeff_derivative, hmm, hcast, map_mul, map_natCast]
    exact mul_ne_zero hmid (Nat.cast_ne_zero.mpr (by omega))

/-- If the residual polynomial has degree `m ≥ 2`, vanishing linear coefficient, and some
nonzero coefficient below `m`, then no root of it has multiplicity `m`. -/
theorem rootMultiplicity_lt_of_coeff_one_eq_zero [CharZero k] {P : k[X]} {m j₁ : ℕ}
    (hm : 2 ≤ m) (hdeg : P.natDegree = m) (hP : P ≠ 0) (h1 : P.coeff 1 = 0)
    (hj₁ : j₁ < m) (hj₁' : P.coeff j₁ ≠ 0) (α : k) :
    P.rootMultiplicity α < m := by
  classical
  by_contra hcon
  push Not at hcon
  set μ := P.rootMultiplicity α with hμ
  have hdvd : (X - Polynomial.C α) ^ μ ∣ P := Polynomial.pow_rootMultiplicity_dvd P α
  have hμle : μ ≤ m := by
    have := Polynomial.natDegree_le_of_dvd hdvd hP
    rwa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, hdeg] at this
  have hμm : μ = m := le_antisymm hμle hcon
  set Q : k[X] := P /ₘ (X - Polynomial.C α) ^ μ with hQ
  have hfac : (X - Polynomial.C α) ^ μ * Q = P :=
    Polynomial.pow_mul_divByMonic_rootMultiplicity_eq P α
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfac
    exact hP hfac.symm
  have hQdeg : Q.natDegree = 0 := by
    have hne : ((X - Polynomial.C α) ^ μ : k[X]) ≠ 0 := pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α)
    have := congrArg Polynomial.natDegree hfac
    rw [Polynomial.natDegree_mul hne hQ0, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, mul_one, hdeg, hμm] at this
    omega
  set c : k := Q.coeff 0 with hc
  have hQc : Q = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hQdeg
  have hc0 : c ≠ 0 := by
    intro h0
    exact hQ0 (by rw [hQc, h0, map_zero])
  have hPfac : P = (X - Polynomial.C α) ^ m * Polynomial.C c := by
    rw [← hfac, hQc, hμm]
  rcases eq_or_ne α 0 with rfl | hα0
  · apply hj₁'
    rw [hPfac]
    simp only [map_zero, sub_zero]
    rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
  · have hd : Polynomial.derivative P
        = Polynomial.C ((m : k)) * (X - Polynomial.C α) ^ (m - 1) * Polynomial.C c := by
      rw [hPfac, Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero,
        Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one]
    have hval : P.coeff 1 = (m : k) * (0 - α) ^ (m - 1) * c := by
      have := Polynomial.coeff_derivative P 0
      rw [hd] at this
      simp only [Nat.cast_zero, zero_add, mul_one] at this
      rw [← this, Polynomial.coeff_zero_eq_eval_zero]
      simp
    rw [h1] at hval
    have : (m : k) * (0 - α) ^ (m - 1) * c ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ?_) hc0
      exact pow_ne_zero _ (by simpa using hα0)
    exact this hval.symm


/-! ### The main induction -/

theorem Ov_coe_eq_zero {x : Ov Γ k} : ((x : Ov Γ k) : HahnSeries Γ k) = 0 ↔ x = 0 :=
  ⟨fun h => Subtype.ext (by rw [h]; rfl), fun h => by rw [h]; rfl⟩

theorem coe_eval_map (h : (Ov Γ k)[X]) (y : Ov Γ k) :
    (h.map (Ov Γ k).toSubring.subtype).eval (y : HahnSeries Γ k)
      = ((h.eval y : Ov Γ k) : HahnSeries Γ k) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply (Ov Γ k).toSubring.subtype y

section Main

variable [IsAlgClosed k] [CharZero k] [Archimedean Γ]

/-- **Main lemma.**  If the residual polynomial of `g` vanishes to order exactly `m ≥ 1` at `0`,
then `g` has a root of strictly positive valuation. -/
theorem exists_root_of_level (hdiv : ∀ (δ : Γ) (n : ℕ), n ≠ 0 → ∃ c : Γ, n • c = δ) (m : ℕ) :
    1 ≤ m → ∀ g : (Ov Γ k)[X],
      (∀ j < m, res Γ k (g.coeff j) = 0) → res Γ k (g.coeff m) ≠ 0 →
      ∃ z : Ov Γ k, res Γ k z = 0 ∧ g.eval z = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  classical
  intro hm g hlow hmid
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · -- `m = 1`: Hensel's lemma at `0`
    have hm1' : m = 1 := by omega
    subst hm1'
    have h0 : res Γ k (g.eval 0) = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      exact hlow 0 (by omega)
    have h1 : res Γ k ((derivative g).eval 0) ≠ 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simpa using hmid
    obtain ⟨z, hz1, hz2⟩ := hensel g 0 h0 h1
    exact ⟨z, by simpa using hz1, hz2⟩
  -- `m ≥ 2`: pass to the derivative, shift, rescale
  obtain ⟨hd1, hd2⟩ := level_derivative g m hm hlow hmid
  obtain ⟨β, hβres, hβroot⟩ := IH (m - 1) (by omega) (by omega) (derivative g) hd1 hd2
  set h : (Ov Γ k)[X] := g.comp (X + Polynomial.C β) with hhdef
  have hmapres : h.map (res Γ k) = g.map (res Γ k) := by
    rw [hhdef, map_res_comp_shift, hβres, Polynomial.C_0, add_zero, Polynomial.comp_X]
  have hhcoeff : ∀ j, res Γ k (h.coeff j) = res Γ k (g.coeff j) := by
    intro j
    rw [← coeff_map_res, hmapres, coeff_map_res]
  have hh0 : h.coeff 0 = g.eval β := by
    rw [hhdef, ← Polynomial.taylor_apply, Polynomial.taylor_coeff_zero]
  have hh1 : h.coeff 1 = 0 := by
    rw [hhdef, ← Polynomial.taylor_apply, Polynomial.taylor_coeff_one, hβroot]
  have hheval : ∀ y : Ov Γ k, h.eval y = g.eval (y + β) := by
    intro y
    rw [hhdef, Polynomial.eval_comp]
    simp
  by_cases hzero : h.coeff 0 = 0
  · exact ⟨β, hβres, by rw [← hh0]; exact hzero⟩
  -- valuations of the coefficients of `h`
  have hposV : ∀ j, j < m → 0 < V Γ k (h.coeff j) := by
    intro j hj
    exact (res_eq_zero_iff' _).mp (by rw [hhcoeff]; exact hlow j hj)
  have hzeroV : V Γ k (h.coeff m) = 0 :=
    (res_ne_zero_iff' _).mp (by rw [hhcoeff]; exact hmid)
  have hoex : ∀ j : ℕ, ∃ o : Γ, h.coeff j ≠ 0 → ((o : Γ) : WithTop Γ) = V Γ k (h.coeff j) := by
    intro j
    by_cases hj : h.coeff j = 0
    · exact ⟨0, fun hc => absurd hj hc⟩
    · obtain ⟨o, ho⟩ := WithTop.ne_top_iff_exists.mp (V_ne_top hj)
      exact ⟨o, fun _ => ho⟩
  choose o ho using hoex
  have honn : ∀ j, h.coeff j ≠ 0 → (0 : Γ) ≤ o j := by
    intro j hj
    have := V_nonneg (h.coeff j)
    rw [← ho j hj] at this
    exact_mod_cast this
  have hopos : ∀ j, j < m → h.coeff j ≠ 0 → (0 : Γ) < o j := by
    intro j hjm hj
    have := hposV j hjm
    rw [← ho j hj] at this
    exact_mod_cast this
  have hgamex : ∀ j : ℕ, ∃ c : Γ, j < m → (m - j) • c = o j := by
    intro j
    by_cases hj : j < m
    · obtain ⟨c, hc⟩ := hdiv (o j) (m - j) (by omega)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun hc => absurd hc hj⟩
  choose gam hgam using hgamex
  set S : Finset ℕ := (Finset.range m).filter (fun j => h.coeff j ≠ 0) with hSdef
  have hmemS : ∀ j, j ∈ S ↔ (j < m ∧ h.coeff j ≠ 0) := by
    intro j
    rw [hSdef, Finset.mem_filter, Finset.mem_range]
  have hS0 : (0 : ℕ) ∈ S := (hmemS 0).mpr ⟨by omega, hzero⟩
  have hSne : S.Nonempty := ⟨0, hS0⟩
  set γ : Γ := S.inf' hSne gam with hγdef
  obtain ⟨j₁, hj₁S, hj₁eq⟩ := Finset.exists_mem_eq_inf' hSne gam
  obtain ⟨hj₁m, hj₁ne⟩ := (hmemS j₁).mp hj₁S
  have hγeq : (m - j₁) • γ = o j₁ := by
    rw [hγdef, hj₁eq]
    exact hgam j₁ hj₁m
  have hγpos : (0 : Γ) < γ := by
    by_contra hc
    push Not at hc
    have hle := nsmul_nonpos_of_nonpos hc (m - j₁)
    rw [hγeq] at hle
    exact absurd (hopos j₁ hj₁m hj₁ne) (not_lt.mpr hle)
  have hγle : ∀ j ∈ S, (m - j) • γ ≤ o j := by
    intro j hj
    have h1 : γ ≤ gam j := by rw [hγdef]; exact Finset.inf'_le _ hj
    have h2 := nsmul_mono h1 (m - j)
    rw [hgam j ((hmemS j).mp hj).1] at h2
    exact h2
  -- the rescaled polynomial
  set H : (HahnSeries Γ k)[X] := h.map (Ov Γ k).toSubring.subtype with hHdef
  have hHcoeff : ∀ j, H.coeff j = ((h.coeff j : Ov Γ k) : HahnSeries Γ k) :=
    fun j => Polynomial.coeff_map _ _
  have hint : ∀ j : ℕ, 0 ≤ HahnSeries.addVal Γ k (H.coeff j * mono (j • γ - m • γ)) := by
    intro j
    by_cases hj0 : h.coeff j = 0
    · have hz : H.coeff j = 0 := by rw [hHcoeff, hj0]; rfl
      rw [hz, zero_mul, AddValuation.map_zero]
      exact le_top
    rw [AddValuation.map_mul, addVal_mono]
    have hv : HahnSeries.addVal Γ k (H.coeff j) = ((o j : Γ) : WithTop Γ) := by
      rw [hHcoeff]
      exact (ho j hj0).symm
    rw [hv, ← WithTop.coe_add]
    have hgoal : (0 : Γ) ≤ o j + (j • γ - m • γ) := by
      rcases Nat.lt_or_ge j m with hjm | hjm
      · have hmem : j ∈ S := (hmemS j).mpr ⟨hjm, hj0⟩
        have hsub : (m - j) • γ = m • γ - j • γ := by
          rw [eq_sub_iff_add_eq, ← add_nsmul]
          congr 1
          omega
        have h' : m • γ - j • γ ≤ o j := by rw [← hsub]; exact hγle j hmem
        rw [show o j + (j • γ - m • γ) = o j - (m • γ - j • γ) from by abel, sub_nonneg]
        exact h'
      · have hge : m • γ ≤ j • γ := nsmul_le_nsmul_of_le hγpos.le hjm
        exact add_nonneg (honn j hj0) (sub_nonneg.mpr hge)
    exact_mod_cast hgoal
  obtain ⟨q, hqcoeff, hqeval⟩ := exists_scale H γ m hint
  have hqV : ∀ j, V Γ k (q.coeff j)
      = V Γ k (h.coeff j) + ((j • γ - m • γ : Γ) : WithTop Γ) := by
    intro j
    rw [V_apply, hqcoeff j, AddValuation.map_mul, addVal_mono, hHcoeff]
    rfl
  have hqm : res Γ k (q.coeff m) ≠ 0 := by
    rw [res_ne_zero_iff', hqV, hzeroV, sub_self]
    simp
  have hq1 : res Γ k (q.coeff 1) = 0 := by
    have : q.coeff 1 = 0 := by
      rw [← Ov_coe_eq_zero, hqcoeff, hHcoeff, hh1]
      simp
    rw [this, map_zero]
  have hqj₁ : res Γ k (q.coeff j₁) ≠ 0 := by
    rw [res_ne_zero_iff', hqV, ← ho j₁ hj₁ne, ← WithTop.coe_add, ← hγeq]
    have hsub : (m - j₁) • γ = m • γ - j₁ • γ := by
      rw [eq_sub_iff_add_eq, ← add_nsmul]
      congr 1
      omega
    rw [hsub]
    norm_cast
    abel_nf
  have hqbig : ∀ j, m < j → res Γ k (q.coeff j) = 0 := by
    intro j hj
    rw [res_eq_zero_iff', hqV]
    have hlt : (0 : Γ) < j • γ - m • γ := by
      rw [sub_pos]
      have h1 : m • γ ≤ (j - 1) • γ := nsmul_le_nsmul_of_le hγpos.le (by omega)
      have h2 : (j - 1) • γ < j • γ := by
        have : j - 1 + 1 = j := by omega
        rw [← this, succ_nsmul]
        exact lt_add_of_pos_right _ hγpos
      exact lt_of_le_of_lt h1 h2
    refine lt_of_lt_of_le ?_ (le_add_of_nonneg_left (V_nonneg (h.coeff j)))
    exact_mod_cast hlt
  -- the residual polynomial of `q`
  set P : k[X] := q.map (res Γ k) with hPdef
  have hPcoeff : ∀ j, P.coeff j = res Γ k (q.coeff j) := fun j => coeff_map_res q j
  have hP0 : P ≠ 0 := by
    intro h0
    exact hqm (by rw [← hPcoeff, h0, Polynomial.coeff_zero])
  have hPdeg : P.natDegree = m := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hPcoeff]; exact hqm))
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hPcoeff]
    exact hqbig j (by exact_mod_cast hj)
  have hPone : P.coeff 1 = 0 := by rw [hPcoeff]; exact hq1
  have hPj₁ : P.coeff j₁ ≠ 0 := by rw [hPcoeff]; exact hqj₁
  obtain ⟨α, hα⟩ : ∃ α : k, P.eval α = 0 := by
    refine IsAlgClosed.exists_root P ?_
    rw [Polynomial.degree_eq_natDegree hP0, hPdeg]
    exact_mod_cast (by omega : m ≠ 0)
  have hμlt : P.rootMultiplicity α < m :=
    rootMultiplicity_lt_of_coeff_one_eq_zero hm2 hPdeg hP0 hPone hj₁m hPj₁ α
  obtain ⟨hμ1, hqlow, hqmid⟩ :=
    level_of_shift q α (P.rootMultiplicity α) hP0 hα rfl
  obtain ⟨u, hures, hueval⟩ :=
    IH (P.rootMultiplicity α) hμlt hμ1 (q.comp (X + Polynomial.C (emb α))) hqlow hqmid
  -- assemble the root
  set w : Ov Γ k := u + emb α with hwdef
  have hqw : q.eval w = 0 := by
    rw [Polynomial.eval_comp] at hueval
    simpa [hwdef] using hueval
  have hTmem : mono γ ∈ Ov Γ k := by
    rw [mem_Ov, addVal_mono]
    exact_mod_cast hγpos.le
  set T : Ov Γ k := ⟨mono γ, hTmem⟩ with hTdef
  have hTw : ((T * w : Ov Γ k) : HahnSeries Γ k) = mono γ * (w : HahnSeries Γ k) := by
    push_cast
    rfl
  have hHzero : H.eval (mono γ * (w : HahnSeries Γ k)) = 0 := by
    rw [← hqeval w, hqw]
    simp
  have hhzero : h.eval (T * w) = 0 := by
    rw [← Ov_coe_eq_zero, ← coe_eval_map, ← hHdef, hTw, hHzero]
  refine ⟨T * w + β, ?_, ?_⟩
  · rw [map_add, hβres, add_zero, res_eq_zero_iff', V_apply, hTw, AddValuation.map_mul,
      addVal_mono]
    refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right (V_nonneg w))
    exact_mod_cast hγpos
  · rw [← hheval]
    exact hhzero

end Main


/-! ### The theorem -/

theorem nsmul_le_nsmul_of_nonpos {a : Γ} (ha : a ≤ 0) {p q : ℕ} (hpq : p ≤ q) :
    q • a ≤ p • a := by
  obtain ⟨t, rfl⟩ := Nat.le.dest hpq
  rw [add_nsmul]
  simpa using add_le_add_left (nsmul_nonpos_of_nonpos ha t) (p • a)

section Closed

variable [IsAlgClosed k] [CharZero k] [Archimedean Γ]

/-- Every monic polynomial of positive degree over `HahnSeries Γ k` has a root. -/
theorem exists_root_monic (hdiv : ∀ (δ : Γ) (n : ℕ), n ≠ 0 → ∃ c : Γ, n • c = δ)
    (p : (HahnSeries Γ k)[X]) (hp : p.Monic) (hdeg : 1 ≤ p.natDegree) :
    ∃ x : HahnSeries Γ k, p.eval x = 0 := by
  classical
  set n : ℕ := p.natDegree with hndef
  set Oset : Finset Γ := (Finset.range n).image (fun j => (p.coeff j).order) with hOset
  have hOne : Oset.Nonempty :=
    ⟨(p.coeff 0).order, by
      rw [hOset]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩
  set γ : Γ := min 0 (Oset.min' hOne) with hγdef
  have hγnonpos : γ ≤ 0 := min_le_left _ _
  have hγmin : ∀ j, j < n → γ ≤ (p.coeff j).order := by
    intro j hj
    refine le_trans (min_le_right _ _) (Finset.min'_le _ _ ?_)
    rw [hOset]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
  have hint : ∀ j : ℕ, 0 ≤ HahnSeries.addVal Γ k (p.coeff j * mono (j • γ - n • γ)) := by
    intro j
    by_cases hj0 : p.coeff j = 0
    · rw [hj0, zero_mul, AddValuation.map_zero]
      exact le_top
    rw [AddValuation.map_mul, addVal_mono]
    rcases Nat.lt_or_ge j n with hjn | hjn
    · rw [HahnSeries.addVal_apply_of_ne hj0, ← WithTop.coe_add]
      have hsub : (n - j) • γ = n • γ - j • γ := by
        rw [eq_sub_iff_add_eq, ← add_nsmul]
        congr 1
        omega
      have h1 : (n - j) • γ ≤ γ := by
        have := nsmul_le_nsmul_of_nonpos hγnonpos (show 1 ≤ n - j by omega)
        rwa [one_nsmul] at this
      have h2 : n • γ - j • γ ≤ (p.coeff j).order := by
        rw [← hsub]
        exact le_trans h1 (hγmin j hjn)
      have hgoal : (0 : Γ) ≤ (p.coeff j).order + (j • γ - n • γ) := by
        rw [show (p.coeff j).order + (j • γ - n • γ)
            = (p.coeff j).order - (n • γ - j • γ) from by abel, sub_nonneg]
        exact h2
      exact_mod_cast hgoal
    · have hjn' : j = n := le_antisymm (Polynomial.le_natDegree_of_ne_zero hj0) hjn
      subst hjn'
      rw [sub_self, hp.coeff_natDegree, AddValuation.map_one]
      simp
  obtain ⟨q, hqcoeff, hqeval⟩ := exists_scale p γ n hint
  have hqn : res Γ k (q.coeff n) ≠ 0 := by
    rw [res_ne_zero_iff', V_apply, hqcoeff, sub_self, hp.coeff_natDegree, mono_zero, mul_one,
      AddValuation.map_one]
  have hqbig : ∀ j, n < j → res Γ k (q.coeff j) = 0 := by
    intro j hj
    have hz : q.coeff j = 0 := by
      rw [← Ov_coe_eq_zero, hqcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    rw [hz, map_zero]
  set P : k[X] := q.map (res Γ k) with hPdef
  have hPcoeff : ∀ j, P.coeff j = res Γ k (q.coeff j) := fun j => coeff_map_res q j
  have hP0 : P ≠ 0 := fun h0 => hqn (by rw [← hPcoeff, h0, Polynomial.coeff_zero])
  have hPdeg : P.natDegree = n := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hPcoeff]; exact hqn))
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hPcoeff]
    exact hqbig j (by exact_mod_cast hj)
  obtain ⟨α, hα⟩ : ∃ α : k, P.eval α = 0 := by
    refine IsAlgClosed.exists_root P ?_
    rw [Polynomial.degree_eq_natDegree hP0, hPdeg]
    exact_mod_cast (by omega : n ≠ 0)
  obtain ⟨hμ1, hqlow, hqmid⟩ := level_of_shift q α (P.rootMultiplicity α) hP0 hα rfl
  obtain ⟨u, -, hueval⟩ :=
    exists_root_of_level hdiv (P.rootMultiplicity α) hμ1
      (q.comp (X + Polynomial.C (emb α))) hqlow hqmid
  set w : Ov Γ k := u + emb α with hwdef
  have hqw : q.eval w = 0 := by
    rw [Polynomial.eval_comp] at hueval
    simpa [hwdef] using hueval
  refine ⟨mono γ * (w : HahnSeries Γ k), ?_⟩
  rw [← hqeval w, hqw]
  simp

/-- **A Hahn series field over an algebraically closed residue field of characteristic zero,
with divisible archimedean value group, is algebraically closed.** -/
theorem isAlgClosed_hahnSeries (hdiv : ∀ (δ : Γ) (n : ℕ), n ≠ 0 → ∃ c : Γ, n • c = δ) :
    IsAlgClosed (HahnSeries Γ k) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  refine exists_root_monic hdiv p hp ?_
  have hd : 0 < p.degree := Polynomial.degree_pos_of_irreducible hirr
  have : 0 < p.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr hd
  omega

end Closed


/-- **`k((x^ℚ))` is algebraically closed** for `k` algebraically closed of characteristic zero. -/
theorem isAlgClosed_hahnSeries_rat {k : Type u₂} [Field k] [IsAlgClosed k] [CharZero k] :
    IsAlgClosed (HahnSeries ℚ k) :=
  isAlgClosed_hahnSeries (fun δ n hn => ⟨δ / n, by
    rw [nsmul_eq_mul]
    field_simp⟩)

end HahnAlgClosed
end DartLean
