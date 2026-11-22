module

public import DartLean.Slop.Radicals.NITwoPrimal
public import DartLean.Slop.Radicals.CampsDicksWF
public import DartLean.Slop.RingProperties.P_89.Def


@[expose] public section

universe u

namespace DartLean

/-! # `T_100835` — an NI ring with ACC on left annihilators is 2-primal

**Citation** (`T_100835/CITE.yaml`): I. N. Herstein, L. Small, *Nil rings satisfying certain chain
conditions*, Canad. J. Math. **16** (1964) 771–776, Lemma 1: a nil ring with ACC on left
annihilators has a nonzero nilpotent ideal in every nonzero homomorphic image.  (Their later
addendum refutes a *conjecture* of the paper, not Lemma 1.)  The formalization runs the proof of
Lemma 1 directly modulo a prime ideal of `R`, which avoids passing to the subring of nilpotents and
the heredity of the prime radical.

**Proof** (`NilRightIdealPrime.subset_of_P_89`).  Let `R` have ACC on left annihilators, `P` a prime
ideal and `N` a nil right ideal; suppose `N ⊄ P`.  Pick `a ∈ N ∖ P` with `l(a)` maximal among
`{l(x) : x ∈ N ∖ P}`.  For `r ∈ R` put `x = a r ∈ N`.  If `x² ∉ P`, then `x² = a (r a r) ∈ N ∖ P`
and `l(a) ⊆ l(x²)`, so `l(x²) = l(a)`; with `k` least such that `xᵏ = 0` (`k ≥ 3`),
`x^(k-2) ∈ l(x²) = l(a)`, so `x^(k-1) = x^(k-2) a r = 0`, a contradiction.  Thus `(a r)² ∈ P` for all
`r`; with `r = 1` and `r ↦ 1 + r` this gives `a r a ∈ P` for all `r`, so `a ∈ P` by primeness.

Applied to `N` = the nilpotent elements (an ideal, by NI), every nilpotent lies in every prime,
and `NITwoPrimal.P_34_of_P_33` (Shin's Prop. 1.11 direction) gives 2-primal.  Only ACC on left
annihilators *of elements of `N`* is used. -/

namespace NilRightIdealPrime

variable {R : Type u} [Ring R]

open CampsDicks

/-- **ACC on left annihilators puts every nil right ideal into every prime ideal**
(Herstein–Small, Lemma 1, run modulo `P`). -/
theorem subset_of_P_89 (h89 : P_89.left R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {N : Set R} (hnil : ∀ x ∈ N, IsNilpotent x) (hN : ∀ x ∈ N, ∀ r : R, x * r ∈ N) :
    ∀ x ∈ N, x ∈ P := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀N, hx₀P⟩ := hcon
  obtain ⟨a, ⟨haN, haP⟩, hmin⟩ :=
    (wellFounded_lAnn_gt h89).has_min {x | x ∈ N ∧ x ∉ P} ⟨x₀, hx₀N, hx₀P⟩
  have hsq : ∀ r : R, a * r * (a * r) ∈ P := by
    intro r
    by_contra hx2
    set x := a * r with hxdef
    have hxN : x ∈ N := hN a haN r
    have hx2N : x * x ∈ N := by
      have := hN a haN (r * (a * r))
      rwa [← mul_assoc, ← hxdef] at this
    have hle : lAnn a ≤ lAnn (x * x) := fun s hs => by
      rw [mem_lAnn] at hs ⊢
      rw [hxdef, show s * (a * r * (a * r)) = s * a * (r * (a * r)) by noncomm_ring, hs, zero_mul]
    have hge : lAnn (x * x) ≤ lAnn a := by
      by_contra hne
      exact hmin _ ⟨hx2N, hx2⟩ (lt_of_le_not_ge hle hne)
    classical
    have hex : ∃ n, x ^ n = 0 := hnil x hxN
    set k := Nat.find hex with hkdef
    have hk : x ^ k = 0 := Nat.find_spec hex
    have hkmin : ∀ m < k, x ^ m ≠ 0 := fun m hm => Nat.find_min hex hm
    have hk3 : 3 ≤ k := by
      by_contra hlt
      push Not at hlt
      apply hx2
      have : x * x = x ^ k * x ^ (2 - k) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega), pow_two]
      rw [this, hk, zero_mul]
      exact P.zero_mem
    have hy : x ^ (k - 2) ∈ lAnn (x * x) := by
      rw [mem_lAnn, ← pow_two, ← pow_add, Nat.sub_add_cancel (by omega), hk]
    have hya : x ^ (k - 2) * a = 0 := mem_lAnn.mp (hge hy)
    apply hkmin (k - 1) (by omega)
    have : x ^ (k - 1) = x ^ (k - 2) * x := by
      rw [← pow_succ]; congr 1; omega
    rw [this, hxdef, ← mul_assoc, hya, zero_mul]
  have haa : a * a ∈ P := by simpa using hsq 1
  have hara : ∀ r : R, a * r * a ∈ P := by
    intro r
    have h1 := hsq (1 + r)
    have h2 := hsq r
    have h3 : a * a * r ∈ P := P.mul_mem_right _ _ haa
    have : a * r * a = a * (1 + r) * (a * (1 + r)) - a * a - a * a * r - a * r * (a * r) := by
      noncomm_ring
    rw [this]
    exact P.sub_mem (P.sub_mem (P.sub_mem h1 haa) h3) h2
  exact haP ((hP.2 a a hara).elim id id)

end NilRightIdealPrime

variable {R : Type u} [Ring R]

/-- **T_100835** (`LOG.yaml`, DaRT side codes `0:33 ∧ 2:89 ⟹ 0:34`): *NI ∧ ACC on left annihilators ⟹
2-primal*. -/
@[dart_ring_theorem]
theorem T_100835 : P_33 R ∧ P_89.left R → P_34 R := by
  rintro ⟨h33, h89⟩
  refine NITwoPrimal.P_34_of_P_33 h33 fun P hP x hx => ?_
  exact NilRightIdealPrime.subset_of_P_89 h89 hP (N := {x | IsNilpotent x}) (fun _ h => h)
    (fun y hy r => h33.2.2 y r hy) x hx

/-- The mirror of `T_100835`: *NI ∧ ACC on right annihilators ⟹ 2-primal*. -/
theorem T_100835_right : P_33 R ∧ P_89.right R → P_34 R := fun ⟨h33, h89⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_34).mpr
    (T_100835 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_33).mp h33, h89⟩)

end DartLean
