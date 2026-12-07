module

public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

public import DartLean.Slop.RingProperties.P_16.Def
public import Mathlib.Algebra.DualNumber
public import DartLean.Slop.Rings.R_59.P_27
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

namespace DartLean

open Polynomial DualNumber TrivSqZeroExt

/-- The composite `ℚ[M] ↠ ℚ[X] → ℚ[ε] = ℚ[X]/(X²)`: every monoid generator goes to `ε`. -/
noncomputable def R_59ToDual : R_59 →+* DualNumber ℚ :=
  ((Polynomial.aeval (ε : DualNumber ℚ)).toRingHom).comp R_59ToPoly

theorem R_59ToDual_g : R_59ToDual g_59 = ε := by
  simp [R_59ToDual, R_59ToPoly_g]

theorem eps_ne_zero_Q : (ε : DualNumber ℚ) ≠ 0 := by
  intro h
  have := congrArg TrivSqZeroExt.snd h
  rw [DualNumber.eps, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at this
  exact one_ne_zero this

/-- **`PROP_000016` ("fully semiprime") fails for `RING_000059`.** DART's reason: *"quotients of
fully semiprime rings are fully semiprime, and this ring has `ℚ[x]` as a quotient (not fully
semiprime)"*.

Formalized in one step rather than through `MP_4`: the length surjection `ℚ[M] ↠ ℚ[X]`
(`R_59ToPoly`, from `P_27.lean`) composed with `ℚ[X] ↠ ℚ[X]/(X²) = ℚ[ε]` gives a ring map
`ψ` with `ψ a = ε` for the generator `a`.  Its kernel `I` is a proper two-sided ideal with
`a ∉ I` yet `a r a ∈ I` for every `r` (because `ε z ε = z ε² = 0`), so `ℚ[M] ⧸ I` is not
semiprime.

Independent of `R_59_isDomain`. -/
@[dart_ring_property]
theorem not_P_16_R_59 : ¬ P_16 R_59 := by
  intro h
  set I : TwoSidedIdeal R_59 := TwoSidedIdeal.ker R_59ToDual with hI
  have hne : I ≠ ⊤ := by
    intro htop
    have : (1 : R_59) ∈ I := htop ▸ TwoSidedIdeal.mem_top _
    rw [hI, TwoSidedIdeal.mem_ker, map_one] at this
    exact one_ne_zero this
  have hsp := (semiprime_quotient_iff I).mp (h I hne)
  have hmem : g_59 ∈ I := by
    refine hsp g_59 fun r ↦ ?_
    rw [hI, TwoSidedIdeal.mem_ker, map_mul, map_mul, R_59ToDual_g]
    rw [show (ε : DualNumber ℚ) * R_59ToDual r * ε = R_59ToDual r * (ε * ε) by ring,
      DualNumber.eps_mul_eps, mul_zero]
  rw [hI, TwoSidedIdeal.mem_ker, R_59ToDual_g] at hmem
  exact eps_ne_zero_Q hmem

end DartLean
