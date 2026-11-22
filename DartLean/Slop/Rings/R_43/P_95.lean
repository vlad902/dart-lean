module

public import DartLean.Slop.Rings.R_43.Def
public import DartLean.Slop.Injectivity.PInjective

@[expose] public section

open TrivSqZeroExt

namespace DartLean

namespace R_43

/-- The `ℤ/2`-component of `M = ⨁_p ℤ/p`. -/
noncomputable def c2 : R_43M →+ ZMod 2 :=
  DFinsupp.evalAddMonoidHom (β := fun p : Nat.Primes => ZMod (p : ℕ)) R_43M.primeTwo

theorem c2_two_zsmul (m : R_43M) : c2 ((2 : ℤ) • m) = 0 := by
  rw [map_zsmul, zsmul_eq_mul]
  generalize c2 m = z
  revert z
  decide

/-- The generator `e₂` of the `ℤ/2` summand. -/
noncomputable def e2 : R_43M := R_43M.single R_43M.primeTwo 1

theorem c2_e2 : c2 e2 = 1 :=
  DirectSum.of_eq_same (β := fun p : Nat.Primes => ZMod (p : ℕ)) R_43M.primeTwo 1

end R_43

/-- **`RING_000043` is not (left) principally injective** (`PROP_000095`).  With `a = (2, 0)` and
`b = (2, e₂)`: `x a = 0` forces `x = (0, m)` with `2m = 0`, and then `x b = (0, 2m) = 0`; so
`r a ↦ r b` is a well-defined map `Ra → R`.  It extends to `R` only if `b ∈ aR = {(2r₀, 2r₁)}`,
which fails on the `ℤ/2`-component (`PInjective.P_95_iff`). -/
@[dart_ring_property]
theorem not_P_95_left_R_43 : ¬ P_95.left R_43 := by
  intro h
  have h2 := (P_95_iff (TrivSqZeroExt ℤ R_43M)).mp h (inl 2) (inl 2 + inr R_43.e2)
    (fun x hx => by
      have hf := congrArg TrivSqZeroExt.fst hx
      have hs := congrArg TrivSqZeroExt.snd hx
      rw [fst_mul, fst_inl, fst_zero] at hf
      have hx0 : x.fst = 0 := (mul_eq_zero.mp hf).resolve_right (by decide)
      rw [TrivInt.snd_mul', snd_inl, smul_zero, zero_add, fst_inl, snd_zero] at hs
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [fst_mul, hx0, zero_mul, fst_zero]
      · rw [TrivInt.snd_mul', hx0, zero_smul, zero_add, fst_add, fst_inl, fst_inr, add_zero, hs,
          snd_zero])
  obtain ⟨c, hc⟩ := h2
  have h1 := congrArg (fun y : TrivSqZeroExt ℤ R_43M => R_43.c2 y.snd) hc
  simp only [TrivInt.snd_mul', fst_inl, snd_inl, smul_zero, zero_add, snd_add, snd_inr,
    map_add, R_43.c2_two_zsmul, R_43.c2_e2] at h1
  exact one_ne_zero h1

end DartLean
