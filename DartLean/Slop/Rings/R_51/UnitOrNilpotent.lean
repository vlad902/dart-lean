module

public import DartLean.Slop.MonoidAlgebra.MonoidAlgebraChain
public import DartLean.Slop.Rings.R_51.Def
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

open NNReal AddMonoidAlgebra

namespace DartLean

/-! # `RING_000051` (the interval monoid ring) is a chain ring of units and nilpotents

`R_51 = 𝔽₂[ℝ≥0] / (X^g : g > 1)` is a chain ring (DART's `PROP_000076`, see
Norton), by the same route as `RING_000047` (`MonoidAlgebraChain.preValuationRing_of_quotient`):

* the exponent monoid `ℝ≥0` is linearly ordered with `a ≤ b → b = a + (b - a)`;
* `𝔽₂` has all nonzero elements invertible;
* the augmentation ideal is **nil**: if `g` has no constant term then all its exponents are at
  least `m = min (supp g) > 0`, so all exponents of `gⁿ` are at least `n·m`, which exceeds `1`
  for large `n` — i.e. `gⁿ ∈ I_51`.  (This is DART's note "`J(R)` is idempotent and nil".) -/

/-- **The Jacobson radical of `R_51` is nil.**  If `g` has vanishing constant coefficient then
every exponent of `gⁿ` is at least `n · min (supp g)`, which exceeds `1` for `n` large. -/
theorem R_51_isNilpotent_of_coeff_zero (g : AddMonoidAlgebra (ZMod 2) ℝ≥0)
    (hg : g.coeff 0 = 0) : IsNilpotent (Ideal.Quotient.mk I_51 g) := by
  classical
  rcases Finset.eq_empty_or_nonempty g.coeff.support with hsupp | hne
  · have hg0 : g = 0 := AddMonoidAlgebra.coeff_eq_zero.mp (Finsupp.support_eq_empty.mp hsupp)
    exact ⟨1, by rw [hg0]; simp⟩
  set m := g.coeff.support.min' hne with hmdef
  have hmmem : m ∈ g.coeff.support := Finset.min'_mem _ _
  have hm0 : 0 < m := by
    refine pos_iff_ne_zero.mpr fun h => ?_
    rw [h] at hmmem
    exact Finsupp.mem_support_iff.mp hmmem hg
  -- every exponent of `g ^ (n+1)` is at least `(n+1) · m`
  have key : ∀ n : ℕ, ∀ a ∈ (g ^ (n + 1)).coeff.support, ((n : ℝ≥0) + 1) * m ≤ a := by
    intro n
    induction n with
    | zero =>
      intro a ha
      simpa using Finset.min'_le _ a (by simpa using ha)
    | succ n ih =>
      intro a ha
      rw [pow_succ] at ha
      obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset _ _ ha)
      have h1 : ((n : ℝ≥0) + 1) * m ≤ b := ih b hb
      have h2 : m ≤ c := Finset.min'_le _ c hc
      have : (((n : ℕ) + 1 : ℕ) : ℝ≥0) + 1 = ((n : ℝ≥0) + 1) + 1 := by push_cast; ring
      rw [this, add_mul, one_mul]
      exact add_le_add h1 h2
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / m : ℝ≥0)
  have hNm : 1 < ((N : ℝ≥0) + 1) * m := by
    have h1 : (1 : ℝ≥0) = (1 / m) * m := by
      rw [one_div, inv_mul_cancel₀ hm0.ne']
    calc (1 : ℝ≥0) = (1 / m) * m := h1
      _ < (N : ℝ≥0) * m := by exact mul_lt_mul_of_pos_right hN hm0
      _ ≤ ((N : ℝ≥0) + 1) * m := by
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le) zero_le
  refine ⟨N + 1, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, I_51_eq_J_51, mem_J_51]
  intro a ha
  exact lt_of_lt_of_le hNm (key N a ha)

/-- **`RING_000051` is a chain ring.** -/
theorem preValuationRing_R_51 : PreValuationRing R_51 := by
  refine MonoidAlgebraChain.preValuationRing_of_quotient (Ideal.Quotient.mk I_51)
    (fun c hc => ?_) (fun a b h => ⟨b - a, add_tsub_cancel_of_le h⟩)
    R_51_isNilpotent_of_coeff_zero Ideal.Quotient.mk_surjective
  have h2 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  rw [h2 c hc]
  exact isUnit_one

/-- **Every element of `R_51` is a unit or nilpotent.**  `𝔽₂` has only the coefficients `0` and
`1`, and an element of `𝔽₂[ℝ≥0]` with vanishing constant coefficient is nilpotent in the quotient
(`R_51_isNilpotent_of_coeff_zero`): its exponents are bounded below by a positive `m`, so a high
enough power has all exponents `> 1` and dies in `I_51`.  An element with constant coefficient `1`
is therefore `1 + nilpotent`, hence a unit. -/
theorem R_51_isUnit_or_isNilpotent (x : R_51) : IsUnit x ∨ IsNilpotent x := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective (I := I_51) x
  by_cases hg : g.coeff 0 = 0
  · exact Or.inr (R_51_isNilpotent_of_coeff_zero g hg)
  · left
    have hg1 : g.coeff 0 = 1 := by
      have h2 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
      exact h2 _ hg
    have hone : ((1 : AddMonoidAlgebra (ZMod 2) ℝ≥0)).coeff 0 = 1 := by
      simp [AddMonoidAlgebra.one_def]
    have h1 : (g - 1).coeff 0 = 0 := by
      change (g.coeff - (1 : AddMonoidAlgebra (ZMod 2) ℝ≥0).coeff) 0 = 0
      rw [Finsupp.sub_apply, hg1, hone, sub_self]
    have hn := R_51_isNilpotent_of_coeff_zero (g - 1) h1
    have hsplit : Ideal.Quotient.mk I_51 g = 1 + Ideal.Quotient.mk I_51 (g - 1) := by
      rw [map_sub, map_one]; ring
    rw [hsplit]
    exact hn.isUnit_one_add

end DartLean
