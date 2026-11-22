module

public import DartLean.RingProperties.P_114.Def
public import DartLean.Rings.R_6.Def
public import DartLean.RingProperties.P_116.Def
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.CommutativeAlgebra.IntJacobson
public import DartLean.Slop.Excellence.IntExcellent
public import DartLean.Slop.RingProperties.P_166.Meta

@[expose] public section

/-! # `R_6`: ring-property facts

Proofs of `P_m` facts about `R_6` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_114_R_6 : P_114 R_6 := by
  dsimp [P_114, R_6]
  refine ⟨⟨⟨mul_comm⟩⟩, ?_, ?_⟩ <;> infer_instance

end

section

@[dart_ring_property]
theorem P_116_R_6 : P_116 R_6 := by
  dsimp [P_116, R_6]
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  infer_instance

end

section

@[dart_ring_property]
theorem P_125_R_6 : P_125 R_6 := by
  dsimp [P_125, R_6]
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  infer_instance

end

section

/-- `ℤ[x]` is excellent: DART's reason is "finite extension of an excellent ring (the integers)".
It is a finitely generated `ℤ`-algebra, and each conjunct of excellence ascends along a
finite-type map (Stacks 07PV / 07QU). -/
@[dart_ring_property]
theorem P_136_R_6 : P_136 R_6 := by
  dsimp [R_6]
  exact P_136_of_finiteType_int (Polynomial ℤ) inferInstance

end

section

open Polynomial

/-! ### `RING_000006` (`ℤ[x]`) is not an `h`-local domain

DART's reason for `PROP_000166` failing on `ℤ[x]` is *"`x` is contained in infinitely many primes
of the form `(p, x)`"*.  We use the (strictly cheaper) second clause of `IsHLocal` instead: `(x)`
is a nonzero prime — it is the kernel of the surjection `eval₀ : ℤ[x] ↠ ℤ` — and it is contained in
*two* distinct maximal ideals `(2, x)` and `(3, x)`, which already contradicts "every nonzero prime
lies under a unique maximal ideal".  This is `not_isHLocal_of_surjective`
(`DartLean/Slop/RingProperties/P_166/Meta.lean`), the same engine that refutes `MP_12` for
`P_166`. -/

/-- `ℤ[x]` is not `h`-local: `(x) = ker (eval 0)` is a nonzero prime lying in both `(2, x)` and
`(3, x)`. -/
theorem not_isHLocal_R_6 : ¬ IsHLocal R_6 := by
  refine not_isHLocal_of_surjective (S := R_6) (B := ℤ)
    (Polynomial.evalRingHom (0 : ℤ)) (fun r => ⟨Polynomial.C r, by simp⟩) (fun hbot => ?_)
    (PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible)
    (PrincipalIdealRing.isMaximal_of_irreducible Int.prime_three.irreducible)
    span_two_ne_span_three
  have hX : (Polynomial.X : ℤ[X]) ∈ RingHom.ker (Polynomial.evalRingHom (0 : ℤ)) := by
    simp [RingHom.mem_ker]
  rw [hbot, Ideal.mem_bot] at hX
  exact Polynomial.X_ne_zero hX

/-- `PROP_000166` (`h`-local domain) fails for `RING_000006` (`ℤ[x]`). -/
@[dart_ring_property]
theorem not_P_166_R_6 : ¬ P_166 R_6 := by
  rintro ⟨hcomm, hdom, hhl⟩
  exact not_isHLocal_R_6 hhl

end

end DartLean
