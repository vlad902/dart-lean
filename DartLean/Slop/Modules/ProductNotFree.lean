module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

@[expose] public section

/-!
# A complete module of infinite rank is not free

This file isolates the module-theoretic half of P. M. Cohn's Exercise 3.3.9 (*Free Ideal Rings
and Localization in General Rings*, CUP 2006, p. 207): over a ring `R`
carrying a "shrinking" sequence of elements `q n` with `⋂ₙ q n · R = 0`, a module in which every
series `∑ᵢ p i • v i` converges cannot be free unless it is finitely generated.

The mechanism is the classical one behind "the `p`-adic completion of an infinite-rank free
module is not free": a free module `F = R^(B)` is *never* complete when `B` is infinite, because
for distinct basis vectors `b₀, b₁, b₂, …` a limit `z` of `∑ᵢ p i • bᵢ` would have to have
`i`-th coordinate exactly `p i ≠ 0` for every `i` — an infinite support, which no element of a
free module has.

The hypotheses are deliberately elementary (no topology, no ideals): `q` shrinks in the sense
that `q (n+1) ∈ q n · R`, separation is `⋂ₙ q n · R = 0`, and completeness is the bare
existence of limits of the series `∑ᵢ p i • v i` with an explicit `q n`-divisible remainder.

Used by `DartLean/Slop/Rings/R_192/P_93.lean` (the Magnus algebra `ℚ⟪X, Y⟫` is not a fir).
-/

namespace DartLean

/-- **A `q`-complete module of infinite rank is not free.**

* `hp` : the coefficients `p i` of the test series are nonzero;
* `hq` : `q (n+1) ∈ q n · R`, so the "remainder" filtration `q n · R` is decreasing;
* `hsep` : `⋂ₙ q n · R = 0` (separation);
* `hcomp` : every series `∑ᵢ p i • v i` converges, with a remainder divisible by `q n`;
* `hfin` : `M` is not finitely generated.

Then `M` is not a free `R`-module. (Cohn, *Free Ideal Rings and Localization in General Rings*,
CUP 2006, Exercises 3.3.9–3.3.10, p. 207.) -/
theorem not_free_of_seriesComplete {R : Type*} [Ring R] {M : Type*} [AddCommGroup M]
    [Module R M] (p q : ℕ → R) (hp : ∀ n, p n ≠ 0)
    (hq : ∀ n, ∃ c, q (n + 1) = q n * c)
    (hsep : ∀ r : R, (∀ n, ∃ s, r = q n * s) → r = 0)
    (hcomp : ∀ v : ℕ → M, ∃ z : M, ∀ n, ∃ y : M,
      z - ∑ i ∈ Finset.range n, p i • v i = q n • y)
    (hfin : ¬ Module.Finite R M) :
    ¬ Module.Free R M := by
  classical
  intro hfree
  -- `q (n + k) ∈ q n · R`
  have hqle : ∀ m k : ℕ, ∃ d, q (m + k) = q m * d := by
    intro m k
    induction k with
    | zero => exact ⟨1, by simp⟩
    | succ k ih =>
      obtain ⟨d, hd⟩ := ih
      obtain ⟨c, hc⟩ := hq (m + k)
      exact ⟨d * c, by rw [← Nat.add_assoc, hc, hd, mul_assoc]⟩
  set B := Module.Free.ChooseBasisIndex R M with hBdef
  set b := Module.Free.chooseBasis R M with hbdef
  -- a finite basis would make `M` finitely generated
  have hBinf : Infinite B := by
    rw [← not_finite_iff_infinite]
    intro hBfin
    exact hfin (Module.Finite.of_basis b)
  set ι : ℕ ↪ B := Infinite.natEmbedding B with hιdef
  -- the limit of `∑ᵢ p i • b (ι i)`
  obtain ⟨z, hz⟩ := hcomp fun i => b (ι i)
  have hcoord : ∀ m j : ℕ, j < m →
      (b.coord (ι j)) (∑ i ∈ Finset.range m, p i • b (ι i)) = p j := by
    intro m j hm
    rw [map_sum, Finset.sum_eq_single j]
    · rw [map_smul, Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro i _ hij
      rw [map_smul, Module.Basis.coord_apply, b.repr_self]
      simp [ι.injective.ne hij]
    · intro h
      exact absurd (Finset.mem_range.mpr hm) h
  -- every `ι j` lies in the support of `z`
  have key : ∀ j : ℕ, b.repr z (ι j) = p j := by
    intro j
    have hdvd : ∀ n : ℕ, ∃ s, b.repr z (ι j) - p j = q n * s := by
      intro n
      obtain ⟨y, hy⟩ := hz (n + (j + 1))
      obtain ⟨d, hd⟩ := hqle n (j + 1)
      refine ⟨d * (b.coord (ι j)) y, ?_⟩
      have h1 : (b.coord (ι j)) (z - ∑ i ∈ Finset.range (n + (j + 1)), p i • b (ι i))
          = b.repr z (ι j) - p j := by
        rw [map_sub, hcoord _ j (by omega), Module.Basis.coord_apply]
      rw [← h1, hy, map_smul, smul_eq_mul, hd, mul_assoc]
    exact sub_eq_zero.mp (hsep _ hdvd)
  have hmem : ∀ j : ℕ, ι j ∈ (b.repr z).support := by
    intro j
    rw [Finsupp.mem_support_iff, key j]
    exact hp j
  exact Set.not_infinite.mpr (b.repr z).support.finite_toSet
    (Set.infinite_of_injective_forall_mem ι.injective hmem)

end DartLean
