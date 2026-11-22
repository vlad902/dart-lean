module

public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.RingTheory.Nilpotent.Basic

@[expose] public section

namespace DartLean

open Polynomial

/-! # Reducedness passes to polynomial rings, noncommutatively

The commutative case
is available via `Polynomial.isNilpotent_iff`
(`Mathlib/RingTheory/Polynomial/Nilpotent.lean`, gated `[CommRing R]`): `IsNilpotent P ↔ ∀ i,
IsNilpotent (P.coeff i)`, whose proof genuinely uses commutativity (a `recOnHorner` induction
expanding `(p + C r * X ^ n) ^ k`).

The literature route to the noncommutative statement goes through the Armendariz property: N.K.
Kim and Y. Lee, *Armendariz rings and reduced rings*, J. Algebra **223** (2000) 477–488, prove that
a reduced ring is Armendariz (`p * q = 0` in `R[X]` forces `a_i * b_j = 0` for *all* pairs of
coefficients), which gives reducedness of `R[X]` as a corollary. That is the right route for the
Armendariz property itself, but it is far more than is needed for reducedness alone.

The short argument below needs neither Armendariz nor even subtraction, so it is stated for an
arbitrary `Semiring`. The point is that `X` is *central* in `R[X]` for any `R`
(`Polynomial.commute_X`), so nilpotency can be peeled off one degree at a time:

* it suffices to kill squares (`isReduced_iff_pow_one_lt 2`);
* if `f ^ 2 = 0` then reading off the constant coefficient gives `f.coeff 0 ^ 2 = 0`
  (`Polynomial.mul_coeff_zero`), so `f.coeff 0 = 0` because `R` is reduced;
* hence `f = X * g` with `g = f.divX` (`Polynomial.X_mul_divX_add`) and
  `g.natDegree = f.natDegree - 1`;
* centrality of `X` turns `f ^ 2 = 0` into `X ^ 2 * g ^ 2 = 0`, and `X ^ 2 * -` is injective on
  coefficients (`Polynomial.coeff_X_pow_mul`), so `g ^ 2 = 0`;
* strong induction on `natDegree` finishes, the degree-zero case being `f = C (f.coeff 0) = 0`.
-/

/-- **Reducedness passes to polynomial rings**, with no commutativity hypothesis on `R` (and, in
fact, over an arbitrary `Semiring`). Compare `MP_12_P_10`, the `RingMetaProperty` packaging of this
statement. Not registered as an instance, to leave typeclass search unchanged. -/
theorem isReduced_polynomial (R : Type*) [Semiring R] [IsReduced R] : IsReduced R[X] := by
  rw [isReduced_iff_pow_one_lt 2 one_lt_two]
  intro f
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    intro hf
    -- The constant coefficient of `f ^ 2 = f * f` is `f.coeff 0 * f.coeff 0`.
    have h0 : f.coeff 0 = 0 := by
      refine (isReduced_iff_pow_one_lt 2 one_lt_two).mp inferInstance _ ?_
      have := congrArg (fun p => p.coeff 0) hf
      simpa [pow_two, Polynomial.mul_coeff_zero] using this
    rcases Nat.eq_zero_or_pos n with h | h
    · -- Degree zero: `f = C (f.coeff 0) = 0`.
      subst h
      rw [Polynomial.eq_C_of_natDegree_eq_zero hn, h0, map_zero]
    · -- Positive degree: peel off the central variable `X`.
      obtain ⟨g, hg, hgdeg⟩ : ∃ g : R[X], f = X * g ∧ g.natDegree = n - 1 :=
        ⟨f.divX, by simpa [h0] using (Polynomial.X_mul_divX_add f).symm,
          by rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, hn]⟩
      subst hg
      have hg2 : g ^ 2 = 0 := by
        have hX : X ^ 2 * g ^ 2 = 0 := by
          rw [← hf, pow_two, pow_two, pow_two,
            (Polynomial.commute_X g).symm.mul_mul_mul_comm X g]
        ext d
        have := congrArg (fun p => p.coeff (d + 2)) hX
        simpa [Polynomial.coeff_X_pow_mul] using this
      rw [ih (n - 1) (by omega) g hgdeg hg2, mul_zero]

end DartLean
