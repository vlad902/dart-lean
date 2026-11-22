module

public import DartLean.Slop.Completion.AdicTowerDomain
public import DartLean.Slop.Rings.R_91.Def

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # DART `RING_000092`: the `I`-adic completion of `ℝ[x, y]` at `I = (x² + y² − 1)`

`I = (f)` with `f = x² + y² − 1` a nonzero nonunit, so this is the inverse limit
`lim_n ℝ[x, y]/(fⁿ)`, which is exactly Mathlib's `AdicCompletion I R` for the commutative ring
`R = ℝ[x, y]`. The ideal is the one already set up for `RING_000091`
(`I_91 = (x² + y² − 1)`, prime by `f_91_prime`), whose quotient is the real circle ring `R_91`.

`AdicCompletion.evalOneₐ` is the projection onto the first stage `R ⧸ I = R_91`; it is what
makes the completion nontrivial and uncountable here. -/

/-- DART `RING_000092`, `ℝ[x, y]` completed `I`-adically at `I = (x² + y² − 1)`. -/
@[implicit_reducible]
noncomputable def R_92 := AdicCompletion I_91 (MvPolynomial (Fin 2) ℝ)

noncomputable instance : CommRing R_92 := by unfold R_92; infer_instance

theorem nontrivial_quotient_I_91 : Nontrivial (MvPolynomial (Fin 2) ℝ ⧸ I_91) :=
  isDomain_quotient_I_91.toNontrivial

theorem nontrivial_adicCompletion_I_91 :
    Nontrivial (AdicCompletion I_91 (MvPolynomial (Fin 2) ℝ)) := by
  have hq : Nontrivial (MvPolynomial (Fin 2) ℝ ⧸ I_91) := nontrivial_quotient_I_91
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h1 := congrArg (AdicCompletion.evalOneₐ I_91) h
  rw [map_zero, map_one] at h1
  exact zero_ne_one h1

instance : Nontrivial R_92 := nontrivial_adicCompletion_I_91

/-- The map `ℝ[x, y] → R_92` sending a polynomial to its constant Cauchy sequence, followed by
the projection to the first stage `ℝ[x, y]/(x² + y² − 1) = R_91`, is the residue map `π_91`. -/
theorem evalOneₐ_of_92 (p : MvPolynomial (Fin 2) ℝ) :
    AdicCompletion.evalOneₐ I_91 (AdicCompletion.of I_91 (MvPolynomial (Fin 2) ℝ) p) = π_91 p :=
  rfl

/-- `R_92` is uncountable: it contains a copy of `ℝ` (the constants), because already their
images in the first stage `R_91` are distinct. -/
theorem R_92_not_countable : ¬ Countable R_92 := by
  intro h
  have hc : Countable (AdicCompletion I_91 (MvPolynomial (Fin 2) ℝ)) := h
  have hinj : Function.Injective
      (fun r : ℝ ↦ AdicCompletion.of I_91 (MvPolynomial (Fin 2) ℝ) (C r)) := by
    intro a b hab
    have h1 := congrArg (AdicCompletion.evalOneₐ I_91) hab
    rw [evalOneₐ_of_92, evalOneₐ_of_92] at h1
    exact π_91_C_injective h1
  exact Uncountable.not_countable (α := ℝ) hinj.countable

/-! ### Subsets and Krull dimension

DART records `R_92` as a domain (hence `nilpotents = {0}`, `zeroDivisors = {0}`,
`idempotents = {0, 1}`) of Krull dimension `2`.  The domain statement is proved below; the Krull
dimension is `R_92_krullDim_eq` in `DartLean/Slop/Rings/R_92/Dimension.lean`, via the
isomorphism `R_92 ≅ R_91⟦T⟧` (`R_92_equivPowerSeries`, `PowerSeries.lean`). -/

/-- `I_91 = (x² + y² − 1)` is strictly multiplicative: its associated graded ring is
`R_91[T]`, a domain.  Concretely this is only "`p` prime in a domain", from `f_91_prime`. -/
theorem strictPow_I_91 : AdicTower.StrictPow I_91 :=
  AdicTower.strictPow_span_singleton f_91_prime

/-- **`R_92` is a domain.**  The completion is separated and its associated graded ring is
`gr_{(f)}(ℝ[x, y]) ≅ R_91[T]`, a domain; `AdicTower.isDomain_adicCompletion` packages the
classical "separated + `gr` a domain ⟹ domain" argument (Atiyah–Macdonald Ex. 10.6) in the
only form it is needed, namely `AdicTower.StrictPow`. -/
theorem R_92_isDomain : IsDomain R_92 :=
  have : Nontrivial (AdicCompletion I_91 (MvPolynomial (Fin 2) ℝ)) :=
    nontrivial_adicCompletion_I_91
  AdicTower.isDomain_adicCompletion I_91 strictPow_I_91

attribute [dart_ring] R_92

end DartLean
