module

public import DartLean.RingProperties.P_151.Def
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

universe u

open IntermediateField

namespace DartLean

/-! # Algebraic extensions of a finite field are periodic

DART's reason for `RING_000106` (`\bar F_2`) having `PROP_000151` (periodic): "every element is
algebraic over `F_2`, thus living in a finite (periodic) field".  That argument is formalized here
in the general form: if `L / K` is algebraic and `K` is finite, then every `x : L` generates a
*finite* field `K⟮x⟯`, and `x ^ (card K⟮x⟯) = x` by `FiniteField.pow_card`.

Note this is genuinely the "lives in a finite subfield" argument and not the (false) implication
"finite ⟹ periodic": what makes a finite **field** periodic is `x ^ q = x`, which fails badly for
finite rings with nilpotents (`2 : ZMod 4`). -/

/-- Every element of an algebraic extension of a finite field satisfies `x ^ n = x` for some
`n > 1`: it lies in the finite subfield `K⟮x⟯`, of some cardinality `q ≥ 2`, and `x ^ q = x`
there. -/
theorem exists_pow_eq_self_of_isAlgebraic {K L : Type*} [Field K] [Finite K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] (x : L) : ∃ n : ℕ, 1 < n ∧ x ^ n = x := by
  have hx : IsIntegral K x := (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  have : FiniteDimensional K K⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  have : Finite K⟮x⟯ := Module.finite_of_finite K
  have : Fintype K⟮x⟯ := Fintype.ofFinite _
  refine ⟨Fintype.card K⟮x⟯, Fintype.one_lt_card, ?_⟩
  have h := FiniteField.pow_card (⟨x, IntermediateField.mem_adjoin_simple_self K x⟩ : K⟮x⟯)
  exact congrArg (Subtype.val) h

/-- An algebraic extension of a finite field is a **periodic** field (`PROP_000151`). -/
theorem P_151_of_isAlgebraic_over_finite (K : Type*) {L : Type u} [Field K] [Finite K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] : P_151 L :=
  fun x => exists_pow_eq_self_of_isAlgebraic (K := K) x

end DartLean
