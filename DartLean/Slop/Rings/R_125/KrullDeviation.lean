module

public import DartLean.Slop.OreExtension.KrullDeviation
public import DartLean.Slop.Rings.R_66.DifferentialModel
public import DartLean.Slop.Rings.R_125.Def

@[expose] public section

/-! # A left Krull deviation bound for the second Weyl algebra -/

namespace DartLean.R_125

open Polynomial KrullDev

private theorem ratKLE : KLE (0 : Ordinal) (⊥ : Ideal ℚ) ⊤ := by
  rw [KLE_iff]
  intro f hf _
  by_cases h : ∃ n, f n = ⊥
  · obtain ⟨n, hn⟩ := h
    refine ⟨n, fun i hi => Or.inl ?_⟩
    have hbot : f i ≤ ⊥ := hn ▸ hf hi
    rw [le_bot_iff.mp hbot]
    exact bot_le
  · refine ⟨0, fun i _ => Or.inl ?_⟩
    rw [(IsSimpleOrder.eq_bot_or_eq_top (f (i + 1))).resolve_left (fun hi => h ⟨_, hi⟩)]
    exact le_top

private theorem polynomialKLE {R : Type} [Ring R] [IsNoetherianRing R]
    {α : Ordinal} (h : KLE α (⊥ : Ideal R) ⊤) :
    KLE (α + 1) (⊥ : Ideal R[X]) ⊤ :=
  KLE.of_surjective_ringHom (WeylDiv.ofZeroDer R) (WeylDiv.ofZeroDer_surjective R)
    (DiffPoly.krullDev_le h)

/-- The left-ideal lattice of the second Weyl algebra has Krull deviation at most four. -/
theorem leftKrullDev_le_four : KLE (4 : Ordinal) (⊥ : Ideal R_125) ⊤ := by
  have h₁ : KLE (1 : Ordinal) (⊥ : Ideal ℚ[X]) ⊤ := by
    simpa only [zero_add] using polynomialKLE ratKLE
  have h₂ : KLE (2 : Ordinal) (⊥ : Ideal (WeylK.A1 ℚ)) ⊤ := by
    simpa only [one_add_one_eq_two] using (DiffPoly.krullDev_le (d := WeylK.dq ℚ) h₁)
  have hR : KLE (2 : Ordinal) (⊥ : Ideal R_66) ⊤ :=
    KLE.of_surjective_ringHom R_66.differentialModelEquiv.toRingHom
      R_66.differentialModelEquiv.surjective h₂
  let := R_66_isNoetherianRing
  let := WeylDiv.isNoetherianRing_polynomial R_66
  have h₃ : KLE (3 : Ordinal) (⊥ : Ideal R_66[X]) ⊤ := by
    convert polynomialKLE hR using 1
    norm_num
  change KLE (4 : Ordinal) (⊥ : Ideal (DiffPoly derivative)) ⊤
  convert DiffPoly.krullDev_le (d := derivative) h₃ using 1
  norm_num

end DartLean.R_125
