module

public import DartLean.Slop.Products.UltrafilterPiPrime
public import DartLean.Slop.RingProperties.P_141.Def
public import Mathlib.Data.Nat.Prime.Int

@[expose] public section

universe u

namespace DartLean

/-! # A fixed non-principal ultrafilter on `ℕ`

`PiIntJ1.Uf` (`Filter.hyperfilter ℕ`) and its cofinite tails, shared by the ultrafilter-germ prime
arguments over countable products (e.g. `∏_ℕ ℤ = R_100054` is not J-1,
`DartLean/Slop/Rings/R_100054/Def.lean`), together with the fact that the regular locus of a
regular ring is everything. -/

namespace PiIntJ1

open Filter

/-- A fixed non-principal ultrafilter on `ℕ`. -/
noncomputable def Uf : Ultrafilter ℕ := hyperfilter ℕ

/-- Every cofinite tail `{i | n ≤ i}` is `𝒰`-large — the only place non-principality is used. -/
theorem tail_mem_Uf (n : ℕ) : {i : ℕ | n ≤ i} ∈ Uf := by
  have h : ({i : ℕ | i < n}ᶜ) ∈ hyperfilter ℕ := (Set.finite_Iio n).compl_mem_hyperfilter
  have he : ({i : ℕ | i < n}ᶜ) = {i : ℕ | n ≤ i} := by
    ext i; simp
  rwa [he] at h

/-- Over a regular ring every point of `Spec` is regular. -/
theorem regularLocus_eq_univ_of_isRegularRing (A : Type*) [CommRing A] [IsRegularRing A] :
    regularLocus A = Set.univ := by
  rw [regularLocus_eq_tauCeti]
  exact TauCeti.Excellence.regularLocus_eq_univ A

end PiIntJ1

end DartLean
