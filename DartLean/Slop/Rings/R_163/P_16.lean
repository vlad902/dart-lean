module

public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

public import DartLean.Slop.RingProperties.P_16.Def
public import DartLean.Slop.Rings.R_163.P_27
public import Mathlib.Algebra.DualNumber

@[expose] public section

namespace DartLean

open Polynomial DualNumber TrivSqZeroExt

/-- The composite `R₁₆₃ ↠ 𝔽₂[X] → 𝔽₂[ε]`: `a₀ ↦ ε`, every other variable `↦ 0`. -/
noncomputable def toDual163 : R_163 →+* DualNumber (ZMod 2) :=
  ((Polynomial.aeval (ε : DualNumber (ZMod 2))).toRingHom).comp toPoly163.toRingHom

theorem toDual163_a0 : toDual163 (v163 (va 0)) = ε := by
  simp [toDual163]

theorem eps_ne_zero_zmod2 : (ε : DualNumber (ZMod 2)) ≠ 0 := by
  intro h
  have := congrArg TrivSqZeroExt.snd h
  rw [DualNumber.eps, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at this
  exact one_ne_zero this

/-- **`PROP_000016` ("fully semiprime") fails for `RING_000163`**: the kernel `I` of
`R₁₆₃ → 𝔽₂[ε]` is a proper two-sided ideal, `a₀ ∉ I` but `a₀ r a₀ ∈ I` for all `r`
(`ε z ε = 0`), so `R₁₆₃/I` is not semiprime. -/
@[dart_ring_property]
theorem not_P_16_R_163 : ¬ P_16 R_163 := by
  intro h
  set I : TwoSidedIdeal R_163 := TwoSidedIdeal.ker toDual163 with hI
  have hne : I ≠ ⊤ := by
    intro htop
    have : (1 : R_163) ∈ I := htop ▸ TwoSidedIdeal.mem_top _
    rw [hI, TwoSidedIdeal.mem_ker, map_one] at this
    exact one_ne_zero this
  have hsp := (semiprime_quotient_iff I).mp (h I hne)
  have hmem : v163 (va 0) ∈ I := by
    refine hsp (v163 (va 0)) fun r ↦ ?_
    rw [hI, TwoSidedIdeal.mem_ker, map_mul, map_mul, toDual163_a0]
    rw [show (ε : DualNumber (ZMod 2)) * toDual163 r * ε = toDual163 r * (ε * ε) by ring,
      DualNumber.eps_mul_eps, mul_zero]
  rw [hI, TwoSidedIdeal.mem_ker, toDual163_a0] at hmem
  exact eps_ne_zero_zmod2 hmem

end DartLean
