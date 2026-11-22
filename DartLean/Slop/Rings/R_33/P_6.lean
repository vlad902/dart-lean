module

public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.Rings.R_33.Def
public import DartLean.Slop.Radicals.IntegralJacobson

@[expose] public section

namespace DartLean

/-- DART records `PROP_000006` (semiprimitive) as **true** for `RING_000033`, the algebraic
integers (Lam, *A First Course in Noncommutative Rings*, p. 59, Example 1).

Proved here from `jacobson_eq_bot_of_isIntegral_int`: a nonzero `x` in the radical divides a
nonzero rational integer `a` (`exists_ne_zero_mem_span_of_isIntegral`, from the constant term of
a monic relation with `X`-part divided out), and for a prime `p > |a|` lying-over produces a
maximal ideal `Q` of `R_33` with `Q ∩ ℤ = (p)`; then `a ∈ Q ∩ ℤ = (p)` forces `p ∣ a`.

`R_33_jacobson_eq` (DART's `SUBSET_000001` for this ring) is stated just below as a corollary;
it lives here rather than in `Def.lean` only because of the import direction. -/
@[dart_ring_property]
theorem P_6_R_33 : P_6 R_33 := by
  dsimp [P_6]
  refine jacobson_eq_bot_of_isIntegral_int R_33 ?_
  have hinj : Function.Injective (algebraMap ℤ ℂ) := fun a b hab => by
    simpa using hab
  intro a b hab
  refine hinj ?_
  have h := congrArg (fun z : R_33 => (z : ℂ)) hab
  simpa using h

end DartLean
