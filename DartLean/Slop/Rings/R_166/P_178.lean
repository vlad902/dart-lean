module

public import DartLean.Slop.RingProperties.P_178.MetaRefutations
public import DartLean.Slop.Rings.R_166.Def

@[expose] public section

namespace DartLean

/-! # `RING_000166` (`ℤ⟨x₀, x₁, …⟩`) is not subdirectly irreducible (`PROP_000178`)

The two-sided ideals `J n` of elements all of whose coefficients are divisible by `n + 1`
(kernels of the reduction maps `ℤ⟨x⟩ → (ℤ/(n+1))⟨x⟩`) are nonzero and have zero intersection. -/

namespace R_166

open MonoidAlgebra

/-- Reduction of coefficients mod `m`. -/
noncomputable def red (m : ℕ) : DartLean.R_166.A →+* MonoidAlgebra (ZMod m) (FreeMonoid ℕ) :=
  MonoidAlgebra.mapRingHom (FreeMonoid ℕ) (Int.castRingHom (ZMod m))

theorem not_P_178_A : ¬ P_178 DartLean.R_166.A := by
  refine SubdirectlyIrreducibleChain.not_P_178 (fun n => TwoSidedIdeal.ker (red (n + 1)))
    (fun n h => ?_) (fun f hf => ?_)
  · have hmem : (single 1 (((n + 1 : ℕ)) : ℤ) : DartLean.R_166.A) ∈ TwoSidedIdeal.ker (red (n + 1)) := by
      rw [TwoSidedIdeal.mem_ker, red, mapRingHom_single]
      simp
    rw [h, TwoSidedIdeal.mem_bot] at hmem
    exact (single_ne_zero.mpr (by positivity)) hmem
  · have hs : f.coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h0
      exact hf (coeff_inj.mp (by simpa using h0))
    obtain ⟨w, hw⟩ := hs
    have hw' : f.coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
    refine ⟨(f.coeff w).natAbs, fun h => ?_⟩
    rw [TwoSidedIdeal.mem_ker] at h
    have h1 := congrArg (fun g => g.coeff w) h
    simp only [red, coeff_mapRingHom, Int.coe_castRingHom] at h1
    have h2 : (((f.coeff w).natAbs + 1 : ℕ) : ℤ) ∣ f.coeff w := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff w) ((f.coeff w).natAbs + 1)).mp (by
        simpa using h1)
      exact this
    have h3 := Int.natAbs_dvd_natAbs.mpr h2
    simp only [Int.natAbs_natCast] at h3
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hw') h3
    omega

end R_166

/-- `PROP_000178` (subdirectly irreducible) fails for `RING_000166`. -/
@[dart_ring_property]
theorem not_P_178_R_166 : ¬ P_178 R_166 := fun h =>
  R_166.not_P_178_A
    (P_178.well_defined (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := ℕ)).toRingEquiv h)

end DartLean
