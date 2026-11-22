module

public import DartLean.Slop.Rings.R_100.Def
public import Mathlib.Algebra.MvPolynomial.Variables

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # "Set the variables in `s` to zero" on `ℚ[x_0, x_1, …]`

`R_100.ε s` is the `ℚ`-algebra endomorphism of `R_100Poly` killing the variables indexed by
`s`; its kernel is `(x_j ∣ j ∈ s)` (`mem_span_iff_ε_eq_zero`). -/

namespace R_100

/-- "Set the variables indexed by `s` to `0`". -/
noncomputable def ε (s : Set ℕ) : R_100Poly →ₐ[ℚ] R_100Poly :=
  aeval fun j => by classical exact if j ∈ s then 0 else X j

theorem ε_X_of_mem {s : Set ℕ} {j : ℕ} (hj : j ∈ s) : ε s (X j) = 0 := by
  classical
  simp [ε, hj]

theorem ε_X_of_notMem {s : Set ℕ} {j : ℕ} (hj : j ∉ s) : ε s (X j) = X j := by
  classical
  simp [ε, hj]

/-- `(x_j ∣ j ∈ s)` is the kernel of `ε s`. -/
theorem mem_span_iff_ε_eq_zero {s : Set ℕ} {g : R_100Poly} :
    g ∈ Ideal.span (X '' s : Set R_100Poly) ↔ ε s g = 0 := by
  classical
  set J := Ideal.span (X '' s : Set R_100Poly)
  constructor
  · intro hg
    have hle : J ≤ RingHom.ker (ε s) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact ε_X_of_mem hj
    exact hle hg
  · intro hg
    have h : (Ideal.Quotient.mkₐ ℚ J).comp (ε s) = Ideal.Quotient.mkₐ ℚ J := by
      refine MvPolynomial.algHom_ext fun j => ?_
      simp only [AlgHom.comp_apply, ε, aeval_X]
      split_ifs with hj
      · rw [map_zero, eq_comm, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span ⟨j, hj, rfl⟩
      · rfl
    have := congrArg (fun F : R_100Poly →ₐ[ℚ] R_100Poly ⧸ J => F g) h
    simp only [AlgHom.comp_apply, hg, map_zero] at this
    rw [Ideal.Quotient.mkₐ_eq_mk, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this

/-- `ε s` fixes a polynomial none of whose variables lies in `s`. -/
theorem ε_eq_self {s : Set ℕ} {g : R_100Poly} (hg : ∀ j ∈ g.vars, j ∉ s) : ε s g = g := by
  classical
  have h : (fun j => if j ∈ s then (0 : R_100Poly) else X j) =
      fun j => if j ∈ sᶜ then X j else 0 := by
    funext j; by_cases hj : j ∈ s <;> simp [hj]
  change aeval (fun j => if j ∈ s then (0 : R_100Poly) else X j) g = g
  rw [h]
  convert aeval_ite_mem_eq_self g (s := sᶜ) fun j hj => hg j hj

/-- Killing commutes. -/
theorem ε_comm (s t : Set ℕ) : (ε s).comp (ε t) = (ε t).comp (ε s) := by
  classical
  refine MvPolynomial.algHom_ext fun j => ?_
  simp only [AlgHom.comp_apply, ε, aeval_X]
  split_ifs <;> simp_all

end R_100

end DartLean
