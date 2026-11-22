module

public import DartLean.Slop.CommutativeAlgebra.CuspNotIntegrallyClosed
public import TauCeti.RingTheory.AdicCompletion.LocalRing

@[expose] public section

universe u

namespace DartLean

open IsLocalRing

/-! # A cusp in the completion forces the Krull dimension to drop

Two entirely general facts, packaged for the situation where a Noetherian local ring `A` is only
*visibly* singular after completing (the `𝔪`-adic completion `Â` carries a relation `b² = a³`
with `a ∤ b`, but nothing of the sort is visible in `A` itself).

* `not_isRegularLocalRing_of_cusp_dvd` — the divisibility form of
  `CuspNotIntegrallyClosed.lean`'s `not_isRegularLocalRing_of_cusp`, with the `IsDomain`
  hypothesis dropped (a regular local ring is a domain, `MathlibPRs.PR28683`).
* `ringKrullDim_lt_spanFinrank_maximalIdeal` — a Noetherian local ring that is **not** regular has
  `dim < emb.dim`.  This is nothing but `IsRegularLocalRing`'s definition together with Krull's
  height theorem, but it is the cheap way to turn "not regular" into an upper bound on the
  dimension, and it avoids the Cohen structure theorem entirely.
* `not_isRegularLocalRing_of_adicCompletion_cusp` — the two combined with Stacks 07NY
  (TauCeti's `IsRegularLocalRing (AdicCompletion (maximalIdeal A) A)` instance): a cusp in `Â`
  bounds `dim A`.
-/

/-- **The divisibility form of the cusp obstruction.**  A commutative ring containing `a ≠ 0` and
`b` with `b² = a³` and `a ∤ b` is not a regular local ring.  (No `IsDomain` hypothesis: a regular
local ring is automatically a domain.) -/
theorem not_isRegularLocalRing_of_cusp_dvd {A : Type u} [CommRing A] {a b : A}
    (ha : a ≠ 0) (hb : b ^ 2 = a ^ 3) (h : ¬ a ∣ b) : ¬ IsRegularLocalRing A := by
  intro hreg
  exact not_isRegularLocalRing_of_cusp ha hb (fun y hy => h ⟨y, by rw [← hy]; ring⟩) hreg

/-- **A Noetherian local ring that is not regular has `dim < emb.dim`.** -/
theorem ringKrullDim_lt_spanFinrank_maximalIdeal {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (h : ¬ IsRegularLocalRing A) :
    ringKrullDim A < ((maximalIdeal A).spanFinrank : WithBot ℕ∞) :=
  lt_of_le_of_ne (ringKrullDim_le_spanFinrank_maximalIdeal A)
    fun hc => h ((isRegularLocalRing_iff A).2 hc.symm)

/-- **A cusp in the completion bounds the dimension of the ring.**  If the `𝔪`-adic completion of
a Noetherian local ring `A` contains `a ≠ 0` and `b` with `b² = a³` and `a ∤ b`, then `A` is not
regular (Stacks 07NY), so `dim A < emb.dim A`. -/
theorem ringKrullDim_lt_spanFinrank_of_adicCompletion_cusp {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A]
    {a b : AdicCompletion (maximalIdeal A) A} (ha : a ≠ 0) (hb : b ^ 2 = a ^ 3) (h : ¬ a ∣ b) :
    ringKrullDim A < ((maximalIdeal A).spanFinrank : WithBot ℕ∞) :=
  ringKrullDim_lt_spanFinrank_maximalIdeal fun _ =>
    not_isRegularLocalRing_of_cusp_dvd ha hb h inferInstance

end DartLean
