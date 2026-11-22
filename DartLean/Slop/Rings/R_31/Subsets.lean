module

public import DartLean.Slop.Rings.R_31.NonNilpotent
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Tactic.NormNum.GCD
public import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

namespace DartLean

universe u

/-! # `SUBSET_000001` for `RING_000031`: the Jacobson radical is `{0}`

DaRT records the Jacobson radical of `RING_000031` as `{0}`, i.e. the ring is **semiprimitive**.
This is implicit in Chatters & Hajarnavis, *Rings with Chain Conditions*, Research Notes in
Mathematics **44**, Pitman (1980), Example 1.36, **p. 30**, where it is the first half of the
proof that `R` is right primitive: the maximal right ideal `M` used there exists exactly because
`1 + g` is *not* a unit for a non-nilpotent `g ∈ T*`.

The proof here is self-contained and does not go through primitivity.  Suppose `0 ≠ x ∈ J(R)`.

1. **Absorption** (`exists_mul_left_eq_basisElem`, Chatters–Hajarnavis p. 29): some `r x` is a
   basis element `t ∈ T`, and `J` is a left ideal, so `t ∈ J`.
2. **Upgrade to a non-nilpotent basis element** (`exists_nonnilpotent_mem_T`): there is `v ∈ T`
   with `vᵐ ∈ T` for all `m` and `valP v > valP t`; then `v = t · s` for some `s ∈ T`, so
   `1 - v = 1 + t·(-s)` is a unit by the elementwise description of the radical
   (`TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right`).
3. **A non-nilpotent basis element never has `1 - v` invertible.**  From `(1 - v) y = 1` we get
   `y = 1 + v y`, hence `y = ∑_{i<n} vⁱ + vⁿ y` for every `n`.  Now `vʲ` cannot occur in `vⁿ y`
   when `j < n`: `vⁿ · s` has `valP (vⁿ s) ≥ valP (vⁿ) > valP (vʲ)` for every `s ∈ S`.  So
   `Tcoeff_{vʲ} y = 1` for **every** `j < n`, and the `vʲ` are pairwise distinct — with
   `n = card (support of a representative of y) + 1` this is a contradiction.

Step 3 is the replacement for Chatters–Hajarnavis' one-line *"from which it follows that `1 + g`
is not a unit of `R`"*.
-/

namespace R_31

variable {prm : Param.{u}}

/-- The geometric expansion of a right inverse: if `y = 1 + x y` then
`y = ∑_{i<n} xⁱ + xⁿ y` for every `n`. -/
theorem geom_expand {x y : R_31 prm} (h : y = 1 + x * y) (n : ℕ) :
    y = (∑ i ∈ Finset.range n, x ^ i) + x ^ n * y := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      calc y = (∑ i ∈ Finset.range n, x ^ i) + x ^ n * y := ih
        _ = (∑ i ∈ Finset.range n, x ^ i) + x ^ n * (1 + x * y) := by rw [← h]
        _ = (∑ i ∈ Finset.range n, x ^ i) + x ^ n + x ^ (n + 1) * y := by noncomm_ring

/-- **A non-nilpotent basis element `v` never has `1 - v` right invertible.** -/
theorem one_sub_basisElem_mul_ne_one {v : S prm} (hvT : ∀ m : ℕ, v ^ m ∈ T prm)
    (hvmono : StrictMono (fun m : ℕ => valP (v ^ m))) (y : R_31 prm) :
    (1 - basisElem prm v) * y ≠ 1 := by
  classical
  intro hy
  have hy' : y = 1 + basisElem prm v * y := by
    have h1 : y - basisElem prm v * y = 1 := by rw [← hy]; noncomm_ring
    have h2 : y = basisElem prm v * y + 1 := sub_eq_iff_eq_add'.1 h1
    exact h2.trans (add_comm _ _)
  set N : ℕ := (rep prm y).coeff.support.card with hN
  have hinj : Function.Injective (fun m : ℕ => v ^ m) := by
    intro i j hij
    exact hvmono.injective (congrArg valP hij)
  have hkey : ∀ j ∈ Finset.range (N + 1), Tcoeff (v ^ j) y = 1 := by
    intro j hj
    have hjlt : j < N + 1 := Finset.mem_range.1 hj
    have hexp := geom_expand hy' (N + 1)
    have h1 : Tcoeff (v ^ j) y
        = Tcoeff (v ^ j) (∑ i ∈ Finset.range (N + 1), basisElem prm v ^ i)
          + Tcoeff (v ^ j) (basisElem prm v ^ (N + 1) * y) := by
      conv_lhs => rw [hexp]
      exact Tcoeff_add (hvT j) _ _
    have h2 : Tcoeff (v ^ j) (basisElem prm v ^ (N + 1) * y) = 0 := by
      rw [basisElem_pow]
      refine Tcoeff_basisElem_mul (hvT j) y fun q heq => ?_
      have hv1 : valP (v ^ j) = ((v ^ (N + 1) : S prm) : AnalyticTrans) (valP q) := by
        rw [heq, valP_mul]
      have hge : valP (v ^ (N + 1)) ≤ ((v ^ (N + 1) : S prm) : AnalyticTrans) (valP q) :=
        AnalyticTrans.le_iff_le.mpr (p_le_valP q)
      have hlt : valP (v ^ j) < valP (v ^ (N + 1)) := hvmono hjlt
      rw [hv1] at hlt
      exact absurd hge (not_le.2 hlt)
    have h3 : Tcoeff (v ^ j) (∑ i ∈ Finset.range (N + 1), basisElem prm v ^ i) = 1 := by
      rw [Tcoeff_sum (hvT j), Finset.sum_eq_single j]
      · rw [basisElem_pow]
        exact Tcoeff_basisElem_self (hvT j)
      · intro i _ hij
        rw [basisElem_pow]
        exact Tcoeff_basisElem_of_ne (hvT j) fun heq => hij (hinj heq)
      · intro h
        exact absurd hj h
    rw [h1, h2, h3, add_zero]
  -- the `N + 1` distinct elements `vʲ` all lie in a support of size `N`
  have hsub : (Finset.range (N + 1)).image (fun j => v ^ j) ⊆ (rep prm y).coeff.support := by
    intro s hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hs
    refine Tcoeff_ne_zero_mem_support ?_
    rw [hkey j hj]
    exact one_ne_zero
  have hcard : N + 1 ≤ N := by
    calc N + 1 = (Finset.range (N + 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (N + 1)).image (fun j => v ^ j)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (rep prm y).coeff.support.card := Finset.card_le_card hsub
  omega

/-- **A non-nilpotent basis element `v` never has `1 - v` invertible** (not even right
invertible: `one_sub_basisElem_mul_ne_one`). -/
theorem not_isUnit_one_sub_basisElem {v : S prm} (hvT : ∀ m : ℕ, v ^ m ∈ T prm)
    (hvmono : StrictMono (fun m : ℕ => valP (v ^ m))) :
    ¬ IsUnit (1 - basisElem prm v) := fun hunit =>
  let ⟨y, hy⟩ := hunit.exists_right_inv
  one_sub_basisElem_mul_ne_one hvT hvmono y hy

end R_31

/-- **`SUBSET_000001` for `RING_000031`: the Jacobson radical is `{0}`.**

Chatters & Hajarnavis, *Rings with Chain Conditions*, Research Notes in Mathematics **44**,
Pitman (1980), Example 1.36, pp. 29–30. -/
@[dart_ring_fact]
theorem R_31_jacobson_eq (prm : R_31.Param.{u}) : Ring.jacobson (R_31 prm) = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hx0
  -- a basis element of `T` lies in the radical
  obtain ⟨t, htT, r, hr⟩ := R_31.exists_mul_left_eq_basisElem hx0
  have ht_mem : R_31.basisElem prm t ∈ Ring.jacobson (R_31 prm) := by
    rw [← hr]
    exact (Ring.jacobson (R_31 prm)).smul_mem r hx
  -- upgrade it to a non-nilpotent one
  obtain ⟨v, hvT, hvgt, hvmono⟩ :=
    R_31.exists_nonnilpotent_mem_T prm (a := R_31.valP t) (R_31.valP_lt_of_mem_T htT)
  obtain ⟨s, hs⟩ := R_31.basisElem_eq_mul_left (t := v) (u := t) (le_of_lt hvgt)
  refine R_31.not_isUnit_one_sub_basisElem hvT hvmono ?_
  have h1 := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.1 ht_mem (-s)
  rw [mul_neg, ← hs] at h1
  rwa [sub_eq_add_neg]

end DartLean
