module

public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.Distributive.DistributiveSemiprimeSquareZero

@[expose] public section

universe u

namespace DartLean

/-! # `T_101341` — semiprime ∧ right distributive ∧ left nonsingular ⟹ reduced

**Statement.**  If `R` is semiprime (`P_11`), its right ideals form a distributive lattice
(`P_104.right`) and its left singular ideal is zero (`P_73.left`), then `R` has no nonzero
nilpotent elements (`P_10`).  The prime case (prime ∧ right
distributive ∧ left nonsingular ⟹ domain,
`DistributivePrimeSquareZero.isDomain_of_P_104_right_of_P_73_left`) is subsumed and is not a
separate rule.  The mirror (semiprime ∧ left distributive ∧ right nonsingular ⟹ reduced) follows
via `Rᵐᵒᵖ`.

**Proof.**  No published source is known (Tuganbaev, *Semidistributive Modules and Rings*
(1998) 5.12, 7.12 cover only the same-sided case, right distributive ∧ right nonsingular).
It suffices to show `c² = 0 ⟹ c = 0`.
For `c ≠ 0`, left nonsingularity gives `b ≠ 0` with `Rb ∩ l(c) = 0`
(`DistributivePrimeSquareZero.exists_of_isLeftNonsingular`).  Then
`DistributiveSemiprimeSquareZero.eq_zero_of_mul_self_eq_zero_of_semiprime_right`: in a semiprime
right distributive ring every square-zero element is left singular.  That lemma
1. passes to a countable semiprime right distributive subring containing `b, c`;
2. builds a *generic* prime ideal `P` there (refine a nonzero element along an enumeration of all
   pairs) which is a union of annihilators of ideals, so `y b c ∈ P ⟹ y b ∈ P` and `c b ∉ P`;
3. applies the prime case to `R₀ / P`: a prime right distributive ring in which every square-zero
   element is left singular (`DistributivePrimeSquareZero.eq_zero_of_mul_self_eq_zero`, a
   right-chain calculus localised at a maximal right ideal containing all left zero-divisors).

The generic prime avoids a Pierce-stalk reduction (Beidar–Martindale–Mikhalev,
*Rings with Generalized Identities* (1996), Thm 3.2.7, applied to the orthogonal completion).
-/

variable {R : Type u} [Ring R]

/-- **T_101341** (side codes `0:11 ∧ 3:104 ∧ 2:73 ⟹ 0:10`): *semiprime ∧ right distributive ∧
left nonsingular ⟹ reduced.* -/
@[dart_ring_theorem]
theorem T_101341 : P_11 R ∧ P_104.right R ∧ P_73.left R → P_10 R := fun ⟨h11, h104, h73⟩ =>
  DuoDistributive.isReduced_of_sq fun c hc => by
    by_contra hc0
    obtain ⟨b, hb, hbc⟩ := DistributivePrimeSquareZero.exists_of_isLeftNonsingular h73 hc0
    exact hc0 (DistributiveSemiprimeSquareZero.eq_zero_of_mul_self_eq_zero_of_semiprime_right
      h104 h11 hc hb hbc)

end DartLean
