module

public import Mathlib.FieldTheory.Separable
public import TauCeti.FieldTheory.Separable.Expand

@[expose] public section

namespace DartLean

/-!
# Substituting `X ↦ X^d` preserves separability away from the origin

Over a field in which `d` is invertible, `expand K d p = p(X^d)` is separable as soon as `p` is
separable and `p(0) ≠ 0`.  (Both hypotheses are needed: `expand K p` in characteristic `p` kills
separability, and `expand K d X = X^d` is not separable.)

Geometrically: the `d`-th roots of the `d` distinct nonzero roots of `p` are `d·deg p` distinct
points.  The *tame* half is TauCeti's `Polynomial.separable_expand_iff` (for `1 < d`); the wrapper
below adds the trivial `d = 1` case.

The intended use is **ramification**: in `k[t, t⁻¹] ⊆ k[s, s⁻¹]`, `t = s^d`, an irreducible `p(t)`
stays squarefree, so every prime of the smaller ring is unramified in the larger one.  That is
what makes `k[ℚ]` (`RING_000117`, `k` of characteristic zero) an *almost Dedekind* domain, and
what fails in characteristic `p`.
-/

open Polynomial

/-- **`p(X^d)` is separable** when `p` is separable, `p(0) ≠ 0`, and `d` is invertible in `K`.

For `d = 1` this is `expand K 1 p = p`; for `1 < d` it is TauCeti's
`Polynomial.separable_expand_iff`. -/
theorem separable_expand {K : Type*} [Field K] {p : K[X]} (hp : p.Separable)
    (h0 : p.coeff 0 ≠ 0) {d : ℕ} (hd : (d : K) ≠ 0) :
    (Polynomial.expand K d p).Separable := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd (by simp)
  rcases Nat.lt_or_eq_of_le (Nat.one_le_iff_ne_zero.mpr hd0) with h | hd1
  · exact (Polynomial.separable_expand_iff h hd).mpr ⟨hp, h0⟩
  · subst hd1
    simpa using hp

end DartLean
