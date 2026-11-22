module

public import DartLean.Slop.RingProperties.P_155.Def
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.Ring.Idempotent

@[expose] public section

universe u

namespace DartLean

namespace P155

/-! # Generic refutations of `PROP_000155` (Armendariz)

Three reusable refutations, in increasing order of convenience:

* `P155.not_P_155_of_linearWitness` — the raw witness: four elements `a₀, a₁, b₀, b₁` with
  `a₀b₀ = 0`, `a₀b₁ + a₁b₀ = 0`, `a₁b₁ = 0` and `a₀b₁ ≠ 0` make `(a₀ + a₁x)(b₀ + b₁x) = 0` a
  counterexample.  This is the polynomial bookkeeping of `Triangular.not_P_155`, factored out.

* `P155.not_P_155_of_offDiag` — **an "off-diagonal" element kills Armendariz-ness**: if `e` is
  idempotent and `n ≠ 0` satisfies `e n = n`, `n e = 0` (i.e. `0 ≠ n ∈ eR(1-e)`), then `R` is not
  Armendariz, via `a₀ = e`, `a₁ = e + n`, `b₀ = 1 - e`, `b₁ = (1 - e) - n`, which is DART's own
  recorded witness `([[1,1],[0,0]]x + [[1,0],[0,0]])([[0,-1],[0,1]]x + [[0,0],[0,1]]) = 0` written
  in terms of `e = E₁₁` and `n = E₁₂`.  In particular it applies to any ring containing a copy of
  `M₂(F)` (take `e = E₁₁`, `n = E₁₂`) *without* needing that copy to be a unital subring.

* `P155.not_P_155_of_not_commute` / `P155.commute_of_P_155` — the classical consequence:
  **an Armendariz ring is abelian** (every idempotent is central).  If `e r ≠ r e` then one of
  `e r (1-e)` and `(1-e) r e` is a nonzero off-diagonal element for `e` resp. `1 - e`.
  (Rege–Chhawchharia, *Armendariz rings*, Proc. Japan Acad. **73** (1997) 14–17;
  Kim–Lee, *Armendariz rings and reduced rings*, J. Algebra **223** (2000) 477–488.)
-/

open Polynomial

variable {R : Type u} [Ring R]

/-- **The raw Armendariz counterexample.**  If `a₀b₀ = 0`, `a₀b₁ + a₁b₀ = 0`, `a₁b₁ = 0` but
`a₀b₁ ≠ 0`, then `(a₀ + a₁x)(b₀ + b₁x) = 0` while the coefficient product `a₀ b₁` is nonzero, so
`R` is not Armendariz. -/
theorem not_P_155_of_linearWitness (a₀ a₁ b₀ b₁ : R)
    (h00 : a₀ * b₀ = 0) (h01 : a₀ * b₁ + a₁ * b₀ = 0) (h11 : a₁ * b₁ = 0)
    (hne : a₀ * b₁ ≠ 0) : ¬ P_155 R := by
  intro h
  set f : Polynomial R := C a₀ + C a₁ * X with hf
  set g : Polynomial R := C b₀ + C b₁ * X with hg
  have hswap : ∀ c d : R, C c * X * C d = C (c * d) * X := by
    intro c d
    rw [mul_assoc, X_mul, ← mul_assoc, ← C_mul]
  have hfg : f * g = 0 := by
    rw [hf, hg, add_mul, mul_add, mul_add, ← mul_assoc (C a₁ * X),
      hswap a₁ b₁, h11, map_zero, zero_mul, zero_mul, add_zero, hswap a₁ b₀,
      ← mul_assoc (C a₀), ← C_mul, ← C_mul, h00, map_zero,
      zero_add, ← add_mul, ← C_add, h01, map_zero, zero_mul]
  have hf0 : f.coeff 0 = a₀ := by rw [hf]; simp
  have hg1 : g.coeff 1 = b₁ := by rw [hg]; simp
  have hcoeff := h f g hfg 0 1
  rw [hf0, hg1] at hcoeff
  exact hne hcoeff

/-- **A nonzero element of `eR(1-e)` refutes Armendariz-ness.**  With `e` idempotent and
`n ≠ 0` satisfying `e n = n`, `n e = 0`, the pair
`(e + (e + n)x) ((1-e) + ((1-e) - n)x) = 0` has `e · ((1-e) - n) = -n ≠ 0`. -/
theorem not_P_155_of_offDiag {e n : R} (he : IsIdempotentElem e)
    (hen : e * n = n) (hne0 : n * e = 0) (hn : n ≠ 0) : ¬ P_155 R := by
  have hnn : n * n = 0 := by
    nth_rewrite 2 [← hen]
    rw [← mul_assoc, hne0, zero_mul]
  have hA : e * ((1 - e) - n) = -n := by
    rw [mul_sub, mul_sub, mul_one, he, sub_self, hen, zero_sub]
  have hB : (e + n) * (1 - e) = n := by
    rw [add_mul, mul_sub, mul_sub, mul_one, mul_one, he, sub_self, hne0, sub_zero, zero_add]
  refine not_P_155_of_linearWitness e (e + n) (1 - e) ((1 - e) - n) ?_ ?_ ?_ ?_
  · rw [mul_sub, mul_one, he, sub_self]
  · rw [hA, hB, neg_add_cancel]
  · rw [mul_sub, hB, add_mul, hen, hnn, add_zero, sub_self]
  · rw [hA]
    exact neg_ne_zero.mpr hn

/-- **Transport along an injective ring hom.**  An off-diagonal witness in a ring `T` that embeds
into `R` refutes Armendariz-ness of `R` (the embedding need not be onto a `Subring` in the
`MP_3` sense — any injective ring hom will do). -/
theorem not_P_155_of_ringHom {T : Type u} [Ring T] (φ : T →+* R) (hφ : Function.Injective φ)
    {e n : T} (he : IsIdempotentElem e) (hen : e * n = n) (hne0 : n * e = 0) (hn : n ≠ 0) :
    ¬ P_155 R :=
  not_P_155_of_offDiag (e := φ e) (n := φ n)
    (he.map φ) (by rw [← map_mul, hen]) (by rw [← map_mul, hne0, map_zero])
    (fun h => hn (hφ (by rw [h, map_zero])))

/-- **A ring with a non-central idempotent is not Armendariz.** -/
theorem not_P_155_of_not_commute {e : R} (he : IsIdempotentElem e) (r : R)
    (hr : e * r ≠ r * e) : ¬ P_155 R := by
  by_cases h1 : e * r * (1 - e) = 0
  · have he' : IsIdempotentElem (1 - e) := IsIdempotentElem.one_sub he
    refine not_P_155_of_offDiag he' (n := (1 - e) * r * e) ?_ ?_ ?_
    · rw [← mul_assoc, ← mul_assoc, he']
    · rw [mul_assoc, mul_assoc,
        show e * (1 - e) = 0 by rw [mul_sub, mul_one, he, sub_self], mul_zero, mul_zero]
    · intro h2
      refine hr ?_
      have h1' : e * r - e * r * e = 0 := by rw [← h1]; noncomm_ring
      have h2' : r * e - e * r * e = 0 := by rw [← h2]; noncomm_ring
      rw [sub_eq_zero.mp h1', sub_eq_zero.mp h2']
  · refine not_P_155_of_offDiag he (n := e * r * (1 - e)) ?_ ?_ h1
    · rw [← mul_assoc, ← mul_assoc, he]
    · rw [mul_assoc, mul_assoc,
        show (1 - e) * e = 0 by rw [sub_mul, one_mul, he, sub_self], mul_zero, mul_zero]

/-- **Armendariz rings are abelian**: every idempotent of an Armendariz ring is central. -/
theorem commute_of_P_155 (h : P_155 R) {e : R} (he : IsIdempotentElem e) (r : R) :
    e * r = r * e := by
  by_contra hr
  exact not_P_155_of_not_commute he r hr h

end P155

end DartLean
