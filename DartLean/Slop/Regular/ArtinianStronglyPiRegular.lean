module

public import Mathlib.RingTheory.Artinian.Module

@[expose] public section

/-!
# Artinian algebras are strongly π-regular

`isStronglyPiRegular_of_isArtinian`: if `A` is an algebra over a commutative ring `k` and `A` is
Artinian *as a `k`-module* (in particular: any finite-dimensional algebra over a field), then for
every `x : A` there are `n > 0` and `y` with `xⁿ = xⁿ⁺¹ * y` — the predicate of DART's
`PROP_000045` (strongly π-regular).

The proof is the usual one: the `k`-submodules `xⁿ · A = range (mulLeft k (xⁿ))` form a descending
chain, which stabilises by `IsArtinian.monotone_stabilizes`; `xⁿ = xⁿ · 1` then lies in `xⁿ⁺¹ · A`.

DART's own `P_45` file (`DartLean/Slop/Regular/Azumaya.lean`,
`DartLean/Slop/Regular/AraExchange.lean`, …) develops the *consequences* of the property rather than sources of it,
so this is the reusable "the ring is small enough" entry point.
-/

namespace DartLean

open LinearMap

/-- The descending chain of `k`-submodules `xⁿ · A`. -/
private def powRange (k : Type*) {A : Type*} [CommRing k] [Ring A] [Algebra k A] (x : A) :
    ℕ →o (Submodule k A)ᵒᵈ where
  toFun n := (OrderDual.toDual (LinearMap.range (LinearMap.mulLeft k (x ^ n))))
  monotone' := by
    intro a b hab
    refine OrderDual.toDual_le_toDual.mpr ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨x ^ (b - a) * z, by
      simp only [mulLeft_apply, ← mul_assoc, ← pow_add]
      rw [Nat.add_sub_cancel' hab]⟩

/-- **An Artinian algebra is strongly π-regular.** -/
theorem isStronglyPiRegular_of_isArtinian (k : Type*) {A : Type*} [CommRing k] [Ring A]
    [Algebra k A] [IsArtinian k A] (x : A) :
    ∃ (n : ℕ) (y : A), 0 < n ∧ x ^ n = x ^ (n + 1) * y := by
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes (powRange k x)
  have hstep : (LinearMap.range (LinearMap.mulLeft k (x ^ (N + 1))) : Submodule k A)
      = LinearMap.range (LinearMap.mulLeft k (x ^ (N + 2))) := by
    have h1 := hN (N + 1) (Nat.le_succ _)
    have h2 := hN (N + 2) (by omega)
    exact h1.symm.trans h2
  have hmem : x ^ (N + 1) ∈ LinearMap.range (LinearMap.mulLeft k (x ^ (N + 1))) :=
    ⟨1, by simp⟩
  rw [hstep] at hmem
  obtain ⟨y, hy⟩ := hmem
  exact ⟨N + 1, y, Nat.succ_pos _, by simpa [mulLeft_apply] using hy.symm⟩

end DartLean
