module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

namespace DartLean

open Polynomial

/-! # Recovering "double" polynomial coefficients via a single central substitution

The classical trick (Anderson–Camillo, *Armendariz rings and Gaussian rings*, Comm. Algebra **26** (1998), Theorem 2) for reducing a statement about
`p, q : Polynomial (Polynomial R)` (i.e. about `(R[X])[T]`) to one about `Polynomial R`: pick `k`
strictly larger than the `natDegree` of every coefficient of `p` (and `q`), then substitute
`T ↦ X ^ k`. Since `X ^ k` is *central* in `Polynomial R` (`Polynomial.commute_X_pow`, true even
when `R` is noncommutative), this substitution is a ring hom `blockSubst k`, and because the
blocks `[k * n, k * n + k)` for distinct `n` cannot overlap (`k` exceeds every coefficient's
degree), `blockSubst k p` recovers `p.coeff n` as an isolated block of its own coefficients:
`(blockSubst k p).coeff (k * n + a) = (p.coeff n).coeff a` for every `a < k`.

Used by `DartLean/Slop/RingProperties/P_155/Meta.lean` (`MP_12_P_155`, Armendariz) and
`DartLean/Slop/RingProperties/P_156/Meta.lean` (`MP_12_P_156`, McCoy). -/

variable {R : Type*} [Ring R]

/-- The ring hom `(R[X])[T] →+* R[X]` substituting `T ↦ X ^ k`. A ring hom (rather than merely an
additive map) because `X ^ k` is central in `R[X]`, so `eval₂RingHom'` applies even when `R`, and
hence `R[X]`, is noncommutative. -/
noncomputable def blockSubst (k : ℕ) : Polynomial (Polynomial R) →+* Polynomial R :=
  Polynomial.eval₂RingHom' (RingHom.id (Polynomial R)) (X ^ k)
    (fun a => (Polynomial.commute_X_pow a k).symm)

/-- **The key coefficient-recovery lemma.** If every coefficient of `p` has `natDegree < k`, then
`blockSubst k p` reproduces `p.coeff n` verbatim as the block of coefficients at positions
`[k * n, k * n + k)`. -/
theorem blockSubst_coeff {k : ℕ} (p : Polynomial (Polynomial R))
    (hp : ∀ m, (p.coeff m).natDegree < k) (n a : ℕ) (ha : a < k) :
    (blockSubst k p).coeff (k * n + a) = (p.coeff n).coeff a := by
  have hpsum : blockSubst k p = p.sum (fun e c => c * X ^ (k * e)) := by
    change Polynomial.eval₂ (RingHom.id (Polynomial R)) (X ^ k) p = _
    rw [Polynomial.eval₂_eq_sum]
    simp only [RingHom.id_apply, pow_mul]
  rw [hpsum, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single n]
  · rw [Polynomial.coeff_mul_X_pow']
    simp
  · intro m _ hmn
    rw [Polynomial.coeff_mul_X_pow']
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have h2 : k * (m + 1) ≤ k * n := Nat.mul_le_mul (le_refl k) hlt
      have h3 : k * m + k ≤ k * n := by rw [Nat.mul_add, Nat.mul_one] at h2; exact h2
      split_ifs with hc
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hp m; omega)
      · rfl
    · have h2 : k * (n + 1) ≤ k * m := Nat.mul_le_mul (le_refl k) hgt
      have h3 : k * n + k ≤ k * m := by rw [Nat.mul_add, Nat.mul_one] at h2; exact h2
      split_ifs with hc
      · omega
      · rfl
  · intro hni
    rw [Polynomial.notMem_support_iff.mp hni]
    simp

/-- The natural bound to feed `blockSubst_coeff`: strictly larger than every coefficient's
`natDegree`, computed from the (finite) support. -/
noncomputable def blockDegreeBound (p : Polynomial (Polynomial R)) : ℕ :=
  1 + p.support.sup (fun m => (p.coeff m).natDegree)

theorem lt_blockDegreeBound (p : Polynomial (Polynomial R)) (m : ℕ) :
    (p.coeff m).natDegree < blockDegreeBound p := by
  unfold blockDegreeBound
  by_cases hm : m ∈ p.support
  · have := Finset.le_sup (f := fun m => (p.coeff m).natDegree) hm
    omega
  · rw [Polynomial.notMem_support_iff.mp hm]
    simp

end DartLean
