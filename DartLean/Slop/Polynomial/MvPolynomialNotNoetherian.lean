module

public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

universe u

namespace DartLean

open MvPolynomial

/-! # A polynomial ring in infinitely many variables is not Noetherian

`not_isNoetherianRing_mvPolynomial_nat`: `k[X₀, X₁, X₂, …]` fails ACC on ideals, via the strictly
ascending chain `Jₙ = (X₀, …, X_{n−1})`.  Strictness is witnessed by the evaluation
`Xᵢ ↦ [i = n]`, which kills `Jₙ` but sends `Xₙ` to `1`.

Mathlib has the Hilbert basis theorem (`MvPolynomial.isNoetherianRing` for a `Finite` variable
type) but not this converse direction, and DART needs it whenever a ring is shown non-Noetherian
by surjecting onto a polynomial ring in infinitely many variables. -/

variable {k : Type u} [CommRing k] [Nontrivial k]

/-- `Jₙ = (X₀, …, X_{n−1})` in `k[X₀, X₁, …]`. -/
noncomputable def mvNatChain (k : Type u) [CommRing k] (n : ℕ) : Ideal (MvPolynomial ℕ k) :=
  Ideal.span ((fun i => (X i : MvPolynomial ℕ k)) '' {i | i < n})

omit [Nontrivial k] in
theorem mvNatChain_mono : Monotone (mvNatChain k) := by
  intro m n hmn
  refine Ideal.span_mono (Set.image_mono ?_)
  intro i hi
  exact lt_of_lt_of_le hi hmn

/-- `Xₙ ∉ Jₙ`: evaluate at `Xᵢ ↦ [i = n]`. -/
theorem X_notMem_mvNatChain (n : ℕ) : (X n : MvPolynomial ℕ k) ∉ mvNatChain k n := by
  intro hmem
  set φ : MvPolynomial ℕ k →+* k :=
    (MvPolynomial.aeval (fun i => if i = n then (1 : k) else 0) :
      MvPolynomial ℕ k →ₐ[k] k).toRingHom with hφ
  have hle : ∀ p ∈ mvNatChain k n, φ p = 0 := by
    have : mvNatChain k n ≤ Ideal.comap φ ⊥ := by
      rw [mvNatChain, Ideal.span_le]
      rintro p ⟨i, hi, rfl⟩
      simp only [Set.mem_ofPred_eq] at hi
      simp only [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_bot, hφ,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      exact ite_eq_right (by omega)
    intro p hp
    simpa using this hp
  have h1 : φ (X n) = 0 := hle _ hmem
  simp only [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, ite_true, ite_true] at h1
  exact one_ne_zero h1

theorem mvNatChain_strictMono : StrictMono (mvNatChain k) := by
  refine strictMono_nat_of_lt_succ fun n => lt_of_le_of_ne (mvNatChain_mono (Nat.le_succ n)) ?_
  intro heq
  refine X_notMem_mvNatChain (k := k) n ?_
  rw [heq]
  exact Ideal.subset_span ⟨n, by simp, rfl⟩

/-- **`k[X₀, X₁, X₂, …]` is not Noetherian** for any nontrivial commutative ring `k`. -/
theorem not_isNoetherianRing_mvPolynomial_nat :
    ¬ IsNoetherianRing (MvPolynomial ℕ k) := by
  intro h
  rw [isNoetherianRing_iff] at h
  exact not_strictMono_of_wellFoundedGT (mvNatChain k) mvNatChain_strictMono

end DartLean
