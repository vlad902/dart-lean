module

public import DartLean.Slop.Rings.R_153.Def
public import DartLean.Slop.Idealization.TrivialExtensionOverInt
public import DartLean.Slop.RingProperties.P_154.Def

@[expose] public section

namespace DartLean

open Complex SkewPowerSeries

/-! # `RING_000153` is a **uniserial domain** (`PROP_000154`), on both sides

DART records `has_on_left = has_on_right = true`, both cited to `CITE_000559`, Puninski's
*Projective modules over the endomorphism ring of a biuniform module*, §7 p. 18, where the
assertion appears as

> It is easily seen that `R` is a uniserial domain of (left and right) Krull dimension 2.

with no proof and no onward citation.  What follows is that proof.

## The argument

Write `S = ℚ(i)[[x; σ]]` for the ambient skew power series ring (`σ` = complex conjugation) and
`R = V₁ + xS` for DART's subring, i.e. the series whose **constant** term lies in the discrete
valuation ring `V₁ = ℤ[i]_{(2-i)}`; every higher coefficient is unconstrained.  Every left ideal
is the union of the principal ones it contains, so it suffices to compare `Ra` and `Rb`
(`submodule_le_total_of_cyclic_comparable`).

For `f ≠ 0` let `ord f` be the least `n` with `fₙ ≠ 0`.  Multiplying `∑ₚ xᵖ hₚ` by `f` on the right
sends the leading datum `(m, h_m)` to `(m + n, σⁿ(h_m)·f_n)`, and `h_m` ranges over `V₁` when
`m = 0` but over all of `ℚ(i)` when `m ≥ 1`.  Hence

`R f = {g : ord g ≥ n} ∩ {g : g_n ∈ σⁿ(V₁)·f_n}`,  `f R = {g : ord g ≥ n} ∩ {g : g_n ∈ f_n·V₁}`,

so principal left (resp. right) ideals are classified by the pair `(ord f, v(f_n))` ordered
lexicographically — a chain.  Concretely, the two facts that have to be checked are:

* **division** in `S` — solvable coefficientwise because `ℚ(i)` is a field and `σ` is bijective
  (`SkewPowerSeries.exists_mul_eq_left` / `exists_mul_eq_right`), with the *constant coefficient*
  of the quotient computed explicitly, since that is exactly what decides membership in `R`;
* **`V₁` is a valuation ring of `ℚ(i)`** (`V₁_total`), which settles the remaining case
  `ord a = ord b`: one of `a_n/b_n`, `b_n/a_n` lies in `V₁`.

When `ord a > ord b` the quotient has constant coefficient `0 ∈ V₁`, so it lands in `R` for free;
this is the "two-step" shape of the valuation: the `x`-adic step is unconditional and only the
tie is broken by `V₁`.

Note that the left-hand statement needs the `σ⁻¹`-twist (`σ` is an involution here, so
`τ := σ`), while the right-hand one does not — the asymmetry visible in `xR ≠ Rx`.
-/

namespace R_153

/-- Iterated conjugation commutes with the inclusion `ℚ(i) ⊆ ℂ`. -/
theorem coe_gaussConj_iterate (m : ℕ) (t : GaussRat) :
    (((⇑gaussConj)^[m] t : GaussRat) : ℂ) = (starRingEnd ℂ)^[m] ((t : GaussRat) : ℂ) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, coe_gaussConj]

/-- **Left division inside `R`.**  If `b` has order `m`, `a` has order at least `m`, and the
`m`-th coefficient ratio `a_m / b_m`, twisted by `σ^m`, lies in `V₁`, then `a ∈ R·b`. -/
theorem exists_mul_left {a b : ↥R_153Sub} {m : ℕ}
    (hbm : (b : R_153Series).coeff m ≠ 0)
    (hblt : ∀ q < m, (b : R_153Series).coeff q = 0)
    (halt : ∀ q < m, (a : R_153Series).coeff q = 0)
    (hV : (starRingEnd ℂ)^[m] ((((a : R_153Series).coeff m : GaussRat) : ℂ) *
      (((b : R_153Series).coeff m : GaussRat) : ℂ)⁻¹) ∈ V₁) :
    ∃ c : ↥R_153Sub, c * b = a := by
  have hbmC : (((b : R_153Series).coeff m : GaussRat) : ℂ) ≠ 0 := fun h => hbm (Subtype.ext h)
  obtain ⟨cs, hcs, hc0⟩ := SkewPowerSeries.exists_mul_eq_left (τ := ⇑gaussConj)
    (fun y => gaussConj_gaussConj y) (a : R_153Series) (b : R_153Series) m
    (gaussRatInv ((b : R_153Series).coeff m)) (gaussRatInv_mul hbmC) hblt halt
  have hmem : cs ∈ R_153Sub := by
    rw [mem_R_153Sub, hc0, coe_gaussConj_iterate]
    rwa [Subring.coe_mul, coe_gaussRatInv hbmC]
  exact ⟨⟨cs, hmem⟩, Subtype.ext hcs⟩

/-- **Right division inside `R`.**  If `b` has order `m`, `a` has order at least `m`, and
`b_m⁻¹ · a_m ∈ V₁`, then `a ∈ b·R`.  No twist is involved on this side. -/
theorem exists_mul_right {a b : ↥R_153Sub} {m : ℕ}
    (hbm : (b : R_153Series).coeff m ≠ 0)
    (hblt : ∀ q < m, (b : R_153Series).coeff q = 0)
    (halt : ∀ q < m, (a : R_153Series).coeff q = 0)
    (hV : (((b : R_153Series).coeff m : GaussRat) : ℂ)⁻¹ *
      (((a : R_153Series).coeff m : GaussRat) : ℂ) ∈ V₁) :
    ∃ c : ↥R_153Sub, b * c = a := by
  have hbmC : (((b : R_153Series).coeff m : GaussRat) : ℂ) ≠ 0 := fun h => hbm (Subtype.ext h)
  obtain ⟨cs, hcs, hc0⟩ := SkewPowerSeries.exists_mul_eq_right
    (a : R_153Series) (b : R_153Series) m
    (gaussRatInv ((b : R_153Series).coeff m)) (mul_gaussRatInv hbmC) hblt halt
  have hmem : cs ∈ R_153Sub := by
    rw [mem_R_153Sub, hc0]
    rwa [Subring.coe_mul, coe_gaussRatInv hbmC]
  exact ⟨⟨cs, hmem⟩, Subtype.ext hcs⟩

/-- **Principal left ideals of `R` form a chain.** -/
theorem left_comparable (a b : ↥R_153Sub) :
    (∃ c : ↥R_153Sub, c * b = a) ∨ (∃ c : ↥R_153Sub, c * a = b) := by
  by_cases hb : b = 0
  · exact Or.inr ⟨0, by rw [zero_mul, hb]⟩
  by_cases ha : a = 0
  · exact Or.inl ⟨0, by rw [zero_mul, ha]⟩
  have hA : (a : R_153Series) ≠ 0 := fun h => ha (Subtype.ext h)
  have hB : (b : R_153Series) ≠ 0 := fun h => hb (Subtype.ext h)
  obtain ⟨n, hn, hnlt⟩ := SkewPowerSeries.exists_ord hA
  obtain ⟨m, hm, hmlt⟩ := SkewPowerSeries.exists_ord hB
  rcases lt_trichotomy n m with h | h | h
  · -- `ord a < ord b`: the quotient of `b` by `a` has constant coefficient `0`
    refine Or.inr (exists_mul_left hn hnlt (fun q hq => hmlt q (by omega)) ?_)
    rw [hmlt n h]
    simp
  · subst h
    have hbnC : (((b : R_153Series).coeff n : GaussRat) : ℂ) ≠ 0 := fun hh => hm (Subtype.ext hh)
    have hanC : (((a : R_153Series).coeff n : GaussRat) : ℂ) ≠ 0 := fun hh => hn (Subtype.ext hh)
    have huG : (((a : R_153Series).coeff n : GaussRat) : ℂ) *
        (((b : R_153Series).coeff n : GaussRat) : ℂ)⁻¹ ∈ GaussRat :=
      GaussRat.mul_mem ((a : R_153Series).coeff n).property
        (inv_mem_GaussRat ((b : R_153Series).coeff n).property hbnC)
    have hu0 : (((a : R_153Series).coeff n : GaussRat) : ℂ) *
        (((b : R_153Series).coeff n : GaussRat) : ℂ)⁻¹ ≠ 0 :=
      mul_ne_zero hanC (inv_ne_zero hbnC)
    rcases V₁_total (conj_iterate_mem_GaussRat huG n)
      (fun hh => hu0 (conj_iterate_eq_zero.mp hh)) with hV | hV
    · exact Or.inl (exists_mul_left hm hmlt hnlt hV)
    · refine Or.inr (exists_mul_left hn hnlt hmlt ?_)
      have hswap : (((b : R_153Series).coeff n : GaussRat) : ℂ) *
          (((a : R_153Series).coeff n : GaussRat) : ℂ)⁻¹ =
          ((((a : R_153Series).coeff n : GaussRat) : ℂ) *
            (((b : R_153Series).coeff n : GaussRat) : ℂ)⁻¹)⁻¹ := by
        field_simp
      rw [hswap, conj_iterate_inv]
      exact hV
  · refine Or.inl (exists_mul_left hm hmlt (fun q hq => hnlt q (by omega)) ?_)
    rw [hnlt m h]
    simp

/-- **Principal right ideals of `R` form a chain.** -/
theorem right_comparable (a b : ↥R_153Sub) :
    (∃ c : ↥R_153Sub, b * c = a) ∨ (∃ c : ↥R_153Sub, a * c = b) := by
  by_cases hb : b = 0
  · exact Or.inr ⟨0, by rw [mul_zero, hb]⟩
  by_cases ha : a = 0
  · exact Or.inl ⟨0, by rw [mul_zero, ha]⟩
  have hA : (a : R_153Series) ≠ 0 := fun h => ha (Subtype.ext h)
  have hB : (b : R_153Series) ≠ 0 := fun h => hb (Subtype.ext h)
  obtain ⟨n, hn, hnlt⟩ := SkewPowerSeries.exists_ord hA
  obtain ⟨m, hm, hmlt⟩ := SkewPowerSeries.exists_ord hB
  rcases lt_trichotomy n m with h | h | h
  · refine Or.inr (exists_mul_right hn hnlt (fun q hq => hmlt q (by omega)) ?_)
    rw [hmlt n h]
    simp
  · subst h
    have hbnC : (((b : R_153Series).coeff n : GaussRat) : ℂ) ≠ 0 := fun hh => hm (Subtype.ext hh)
    have hanC : (((a : R_153Series).coeff n : GaussRat) : ℂ) ≠ 0 := fun hh => hn (Subtype.ext hh)
    have huG : (((b : R_153Series).coeff n : GaussRat) : ℂ)⁻¹ *
        (((a : R_153Series).coeff n : GaussRat) : ℂ) ∈ GaussRat :=
      GaussRat.mul_mem (inv_mem_GaussRat ((b : R_153Series).coeff n).property hbnC)
        ((a : R_153Series).coeff n).property
    have hu0 : (((b : R_153Series).coeff n : GaussRat) : ℂ)⁻¹ *
        (((a : R_153Series).coeff n : GaussRat) : ℂ) ≠ 0 :=
      mul_ne_zero (inv_ne_zero hbnC) hanC
    rcases V₁_total huG hu0 with hV | hV
    · exact Or.inl (exists_mul_right hm hmlt hnlt hV)
    · refine Or.inr (exists_mul_right hn hnlt hmlt ?_)
      have hswap : (((a : R_153Series).coeff n : GaussRat) : ℂ)⁻¹ *
          (((b : R_153Series).coeff n : GaussRat) : ℂ) =
          ((((b : R_153Series).coeff n : GaussRat) : ℂ)⁻¹ *
            (((a : R_153Series).coeff n : GaussRat) : ℂ))⁻¹ := by
        field_simp
      rw [hswap]
      exact hV
  · refine Or.inl (exists_mul_right hm hmlt (fun q hq => hnlt q (by omega)) ?_)
    rw [hnlt m h]
    simp

end R_153

/-- `RING_000153` is a **uniserial domain** on the left (`PROP_000154`,
`has_on_left = true`). -/
@[dart_ring_property]
theorem P_154_left_R_153 : P_154.left R_153 := by
  refine ⟨inferInstance, fun I J => submodule_le_total_of_cyclic_comparable ?_ I J⟩
  intro x y
  rcases R_153.left_comparable y x with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact Or.inl ⟨c, hc⟩
  · exact Or.inr ⟨c, hc⟩

/-- `RING_000153` is a **uniserial domain** on the right (`PROP_000154`,
`has_on_right = true`). -/
@[dart_ring_property]
theorem P_154_right_R_153 : P_154.right R_153 := by
  refine ⟨inferInstance, fun I J => submodule_le_total_of_cyclic_comparable ?_ I J⟩
  intro x y
  rcases R_153.right_comparable (a := x.unop) (b := y.unop) with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact Or.inr ⟨MulOpposite.op c, MulOpposite.unop_injective hc⟩
  · exact Or.inl ⟨MulOpposite.op c, MulOpposite.unop_injective hc⟩

end DartLean
