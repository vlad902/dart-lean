module

public import DartLean.Slop.OreExtension.OrePolyDegree
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.SimpleRing.Basic

@[expose] public section

namespace DartLean

/-! # Failure of the right Ore condition in `k[t; σ, δ]`

General Ore-extension theory.  Every declaration here is stated for an arbitrary Ore extension
`OrePoly δ`; the `RING_000118` corollaries are in `DartLean/Slop/Rings/R_118/RightOreFailure.lean`.
-/

namespace OrePoly

variable {K : Type u} [DivisionRing K] {σ : K →+* K} (δ : OreDerivation K σ)

/-! ## Proposition 4: `t·R ∩ (c·t)·R = 0` -/

/-- **Proposition 4** — the key lemma.

For `c ∈ K ∖ σ(K)` the right ideals `t·R` and `(c·t)·R` of `R = K[t; σ, δ]` meet in `0`: there is
no equation `t · f = (c·t) · g` with `g ≠ 0`.  (Since `R` is a domain and `c ≠ 0`, `g ≠ 0` is
equivalent to the common value being nonzero, and it forces `f ≠ 0` as well.)

*Proof.* Degrees add (`natDegree_mul`, using that `σ` is injective — automatic over a division
ring), so `1 + deg f = 1 + deg g`.  Leading coefficients multiply by
`lc (fg) = lc f · σ^{deg f}(lc g)` (`leadingCoeff_mul`), so `σ(lc f) = c · σ(lc g)` and therefore
`c = σ(lc f) · σ(lc g)⁻¹ = σ(lc f · (lc g)⁻¹) ∈ σ(K)`, a contradiction. ∎

`δ` never appears: it contributes only strictly below the top term.  This is the exact point at
which non-surjectivity of `σ` enters the `RING_000118` profile — and if `σ` *were* onto, the same
computation would *solve* `σ(lc f) = c · σ(lc g)`, which is the converse half of Rowen's
Prop. 1.6.22. -/
theorem X_mul_ne_C_mul_X_mul {c : K} (hc : c ∉ Set.range σ) {f g : OrePoly δ} (hg : g ≠ 0) :
    X δ * f ≠ C δ c * (X δ * g) := by
  intro h
  have hinj : Function.Injective σ := σ.injective
  have _hnzd : NoZeroDivisors (OrePoly δ) := noZeroDivisors_of_injective δ hinj
  have hc0 : c ≠ 0 := fun h0 => hc ⟨0, by rw [map_zero, h0]⟩
  have hX : X δ ≠ 0 := by
    have h1 := X_pow_ne_zero δ 1
    rwa [pow_one] at h1
  have hCc : C δ c ≠ 0 := C_ne_zero δ hc0
  have hXg : X δ * g ≠ 0 := mul_ne_zero hX hg
  have hrhs : C δ c * (X δ * g) ≠ 0 := mul_ne_zero hCc hXg
  have hf : f ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h
    exact hrhs h.symm
  have hlcX : leadingCoeff δ (X δ) = 1 := leadingCoeff_monomial δ (one_ne_zero (α := K))
  have hlcC : leadingCoeff δ (C δ c) = c := leadingCoeff_monomial δ hc0
  have hL : leadingCoeff δ (X δ * f) = σ (leadingCoeff δ f) := by
    rw [leadingCoeff_mul δ hinj hX hf, hlcX, one_mul, natDegree_X δ, Function.iterate_one]
  have hR : leadingCoeff δ (C δ c * (X δ * g)) = c * σ (leadingCoeff δ g) := by
    rw [leadingCoeff_mul δ hinj hCc hXg, hlcC, natDegree_C δ c, Function.iterate_zero_apply,
      leadingCoeff_mul δ hinj hX hg, hlcX, one_mul, natDegree_X δ, Function.iterate_one]
  rw [h, hR] at hL
  have hgne : σ (leadingCoeff δ g) ≠ 0 := fun h0 =>
    leadingCoeff_ne_zero δ hg (hinj (by rw [h0, map_zero]))
  refine hc ⟨leadingCoeff δ f * (leadingCoeff δ g)⁻¹, ?_⟩
  rw [map_mul, map_inv₀, ← hL, mul_assoc, mul_inv_cancel₀ hgne, mul_one]

/-! ## Route B, step 1: `t⁰(ct), t¹(ct), t²(ct), …` are right linearly independent -/

/-- **The engine of Theorem 5 (Route B).**

For `c ∉ σ(K)`, the family `(tⁿ · (c·t))_{n ∈ ℕ}` is right linearly independent over
`R = K[t; σ, δ]`: a relation `Σ_{n < M} tⁿ(ct)sₙ = 0` forces every `sₙ = 0`.  Equivalently, the
right ideal `Σ_{n ≥ 0} tⁿ(ct)R` is **free of countable rank** — Cohn's Corollary to
*Skew Field Constructions* Prop. 1.3.2, at `a = t`, `b = ct`.

The standard argument phrases the induction as "let `k` be least with `sₖ ≠ 0`, factor `t^k` out on the
left and cancel it".  Formalized, it is cleaner to peel the *first* term instead
(`Finset.sum_range_succ'`), which is the same argument run as an ordinary induction on `M`:

  `Σ_{n < M+1} tⁿ(ct)sₙ = (ct)s₀ + t · (Σ_{n < M} tⁿ(ct)s_{n+1})`,

so a vanishing relation gives `(ct)s₀ = t·(−Σ …) ∈ tR ∩ (ct)R`, whence `s₀ = 0` by
Proposition 4 (`X_mul_ne_C_mul_X_mul`); then `t · (Σ …) = 0` and `R` is a domain with `t ≠ 0`, so
the inner sum vanishes and the induction hypothesis finishes the job.  No "least index" and no
left cancellation of `t^k` is needed. -/
theorem eq_zero_of_sum_X_pow_mul_eq_zero {c : K} (hc : c ∉ Set.range σ) :
    ∀ (M : ℕ) (s : ℕ → OrePoly δ),
      (∑ n ∈ Finset.range M, X δ ^ n * (C δ c * X δ) * s n) = 0 → ∀ n < M, s n = 0 := by
  have hinj : Function.Injective σ := σ.injective
  have _hnzd : NoZeroDivisors (OrePoly δ) := noZeroDivisors_of_injective δ hinj
  have hX : X δ ≠ 0 := by
    have h1 := X_pow_ne_zero δ 1
    rwa [pow_one] at h1
  intro M
  induction M with
  | zero => exact fun s _ n hn => absurd hn (Nat.not_lt_zero n)
  | succ M ih =>
    intro s hs
    rw [Finset.sum_range_succ'] at hs
    have hsplit : (∑ i ∈ Finset.range M, X δ ^ (i + 1) * (C δ c * X δ) * s (i + 1))
        = X δ * ∑ i ∈ Finset.range M, X δ ^ i * (C δ c * X δ) * s (i + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [pow_succ', mul_assoc]
    rw [hsplit, pow_zero, one_mul] at hs
    have hs0 : s 0 = 0 := by
      by_contra hne
      refine X_mul_ne_C_mul_X_mul δ hc hne
        (f := -∑ i ∈ Finset.range M, X δ ^ i * (C δ c * X δ) * s (i + 1)) ?_
      rw [mul_neg, ← mul_assoc, eq_neg_of_add_eq_zero_left hs, neg_neg]
    rw [hs0, mul_zero, add_zero] at hs
    have hinner : (∑ i ∈ Finset.range M, X δ ^ i * (C δ c * X δ) * s (i + 1)) = 0 :=
      (mul_eq_zero.mp hs).resolve_left hX
    have hrest := ih (fun i => s (i + 1)) hinner
    intro n hn
    match n with
    | 0 => exact hs0
    | (m + 1) => exact hrest m (by omega)

/-! ## Route B, step 2: the chain `J_N = Σ_{n ≤ N} tⁿ(ct)R` -/

variable (c : K)

/-- **The ascending chain of right ideals of Theorem 5 (Route B)**:

  `J_N := Σ_{n = 0}^{N} tⁿ · (c·t) · R`,

realized — as it must be, see the module docstring — as a chain of **left** ideals of `Rᵐᵒᵖ`,
since `Mathlib`'s `Ideal` and `IsNoetherianRing` are left-handed and `P.right R` is `P` applied to
`Rᵐᵒᵖ`.

It is built as a `Submodule` by hand rather than as `Ideal.span (op '' …)` so that membership is
*definitionally* the statement Route B argues about (`mem_rightIdealChain : … ↔ … := Iff.rfl`).
The only opposite-ring content is in `smul_mem'`: `(r • x).unop = x.unop * r.unop`, which is
precisely what turns a right ideal of `R` into a left ideal of `Rᵐᵒᵖ`. -/
noncomputable def rightIdealChain (N : ℕ) : Ideal (OrePoly δ)ᵐᵒᵖ where
  carrier := {x | ∃ s : ℕ → OrePoly δ,
    MulOpposite.unop x = ∑ n ∈ Finset.range (N + 1), X δ ^ n * (C δ c * X δ) * s n}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨fun n => s n + t n, ?_⟩
    rw [MulOpposite.unop_add, hs, ht, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => (mul_add _ _ _).symm
  smul_mem' := by
    rintro r x ⟨s, hs⟩
    refine ⟨fun n => s n * MulOpposite.unop r, ?_⟩
    rw [smul_eq_mul, MulOpposite.unop_mul, hs, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => mul_assoc _ _ _

theorem mem_rightIdealChain {N : ℕ} {x : (OrePoly δ)ᵐᵒᵖ} :
    x ∈ rightIdealChain δ c N ↔ ∃ s : ℕ → OrePoly δ,
      MulOpposite.unop x = ∑ n ∈ Finset.range (N + 1), X δ ^ n * (C δ c * X δ) * s n :=
  Iff.rfl

/-- `J_N ⊆ J_{N+1}`, hence the chain is monotone.  This is the trivial half of Route B: pad the
coefficient family with a zero in the new slot. -/
theorem rightIdealChain_mono : Monotone (rightIdealChain δ c) := by
  refine monotone_nat_of_le_succ fun N x => ?_
  rintro ⟨s, hs⟩
  refine ⟨fun n => if n = N + 1 then 0 else s n, ?_⟩
  have hpad : ∑ n ∈ Finset.range (N + 1 + 1),
      X δ ^ n * (C δ c * X δ) * (if n = N + 1 then 0 else s n)
      = ∑ n ∈ Finset.range (N + 1), X δ ^ n * (C δ c * X δ) * s n := by
    rw [Finset.sum_range_succ, ite_eq_left rfl, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [ite_eq_right (by simp only [Finset.mem_range] at hn; omega)]
  rw [hpad, hs]

/-- The `N`-th generator `tᴺ·(c·t)` lies in `J_N`. -/
theorem op_X_pow_mul_mem_rightIdealChain (N : ℕ) :
    MulOpposite.op (X δ ^ N * (C δ c * X δ)) ∈ rightIdealChain δ c N := by
  refine ⟨fun n => if n = N then 1 else 0, ?_⟩
  have hsingle : ∑ n ∈ Finset.range (N + 1),
      X δ ^ n * (C δ c * X δ) * (if n = N then 1 else 0)
      = X δ ^ N * (C δ c * X δ) := by
    rw [Finset.sum_eq_single_of_mem N (Finset.self_mem_range_succ N)
      (fun b _ hb => by rw [ite_eq_right hb, mul_zero]), ite_eq_left rfl, mul_one]
  rw [MulOpposite.unop_op, hsingle]

/-- **Strictness of the chain**: `t^{N+1}·(c·t) ∉ J_N`, so `J_N ⊊ J_{N+1}`.

This is the content of Route B.  A membership `t^{N+1}(ct) = Σ_{n ≤ N} tⁿ(ct)rₙ` becomes the
relation `Σ_{n ≤ N+1} tⁿ(ct)sₙ = 0` with `sₙ = −rₙ` for `n ≤ N` and `s_{N+1} = 1`; right linear
independence (`eq_zero_of_sum_X_pow_mul_eq_zero`, ultimately Proposition 4) then gives
`1 = s_{N+1} = 0`. -/
theorem op_X_pow_mul_notMem_rightIdealChain {c : K} (hc : c ∉ Set.range σ) (N : ℕ) :
    MulOpposite.op (X δ ^ (N + 1) * (C δ c * X δ)) ∉ rightIdealChain δ c N := by
  rintro ⟨s, hs⟩
  rw [MulOpposite.unop_op] at hs
  have hneg : ∑ n ∈ Finset.range (N + 1),
      X δ ^ n * (C δ c * X δ) * (if n = N + 1 then 1 else -s n)
      = -∑ n ∈ Finset.range (N + 1), X δ ^ n * (C δ c * X δ) * s n := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [ite_eq_right (by simp only [Finset.mem_range] at hn; omega), mul_neg]
  have hsum : ∑ n ∈ Finset.range (N + 1 + 1),
      X δ ^ n * (C δ c * X δ) * (if n = N + 1 then 1 else -s n) = 0 := by
    rw [Finset.sum_range_succ, ite_eq_left rfl, mul_one, hneg, ← hs, neg_add_cancel]
  have hone := eq_zero_of_sum_X_pow_mul_eq_zero δ hc (N + 1 + 1)
    (fun n => if n = N + 1 then 1 else -s n) hsum (N + 1) (by omega)
  rw [ite_eq_left rfl] at hone
  exact one_ne_zero hone

/-! ## Theorem 5: `K[t; σ, δ]` is not right Noetherian -/

/-- **Theorem 5** (Route B): if `σ : K → K` is not surjective then the
Ore extension `K[t; σ, δ]` of the division ring `K` is **not right Noetherian**, for every
`α`-derivation `δ`.

Stated, as it must be, as `¬ IsNoetherianRing (OrePoly δ)ᵐᵒᵖ`: Mathlib's `IsNoetherianRing R` is
`IsNoetherian R R`, the ascending chain condition on `Submodule R R = Ideal R`, i.e. on **left**
ideals.  The chain `J_N = Σ_{n ≤ N} tⁿ(ct)R` of `rightIdealChain` is fed straight to
`monotone_stabilizes_iff_noetherian`; it is strictly increasing by
`op_X_pow_mul_notMem_rightIdealChain`, so it never stabilizes.

Compare `OrePoly.isPrincipalIdealRing` (`LeftDivision.lean`): on the **left**, `K[t; σ, δ]` is
always a principal ideal domain, hence always left Noetherian, with no hypothesis on `σ` beyond
injectivity (which is automatic).  Non-surjectivity of `σ` is what breaks the mirror argument, and
it enters here through Proposition 4 only.

Literature: Rowen, *Ring Theory I*, Prop. 1.6.22 p. 95 ((i) ⟺ (iii), `σ` onto ⟺ right Ore) plus
Cohn, *Skew Field Constructions*, Prop. 1.3.2 p. 14 (right Noetherian domain ⟹ right Ore) is the
composite statement; Route B is used instead so that Goldie's theorem is not needed in Lean. -/
theorem not_isNoetherianRing_op_of_not_surjective (hσ : ¬ Function.Surjective σ) :
    ¬ IsNoetherianRing (OrePoly δ)ᵐᵒᵖ := by
  obtain ⟨c, hc⟩ : ∃ c : K, c ∉ Set.range σ := by
    by_contra h
    exact hσ fun c => not_not.mp (not_exists.mp h c)
  intro hN
  obtain ⟨N, hstab⟩ := monotone_stabilizes_iff_noetherian.mpr hN
    ⟨rightIdealChain δ c, rightIdealChain_mono δ c⟩
  have hstab' : rightIdealChain δ c N = rightIdealChain δ c (N + 1) :=
    hstab (N + 1) (Nat.le_succ N)
  have hmem : MulOpposite.op (X δ ^ (N + 1) * (C δ c * X δ)) ∈ rightIdealChain δ c (N + 1) :=
    op_X_pow_mul_mem_rightIdealChain δ c (N + 1)
  rw [← hstab'] at hmem
  exact op_X_pow_mul_notMem_rightIdealChain δ hc N hmem

end OrePoly

end DartLean
