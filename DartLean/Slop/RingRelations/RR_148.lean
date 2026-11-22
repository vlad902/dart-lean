module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.PiFactorwise
public import DartLean.Slop.Rings.R_168.Def
public import DartLean.Slop.Rings.R_96.Def

@[expose] public section

namespace DartLean

namespace RR_148

/-- Pointwise cast `ℤ → ℚ`, applied to sequences. -/
noncomputable def ψ : (ℕ → ℤ) →+* (ℕ → ℚ) := RingHom.piFactorwise fun _ : ℕ => Int.castRingHom ℚ

theorem ψ_injective : Function.Injective ψ :=
  RingHom.piFactorwise_injective _ fun _ => Int.cast_injective

theorem ψ_mem (a : ℕ → ℤ) (ha : a ∈ evConstIntSubring) : ψ a ∈ EvConst S_96 := by
  obtain ⟨b, N, hN⟩ := mem_evConstIntSubring.mp ha
  exact ⟨(b : ℚ), ⟨b, rfl⟩, N, fun i hi => by simp [ψ, hN i hi]⟩

/-- The induced ring hom `R_168 → R_96`, sending an eventually-constant integer sequence to its
pointwise rational cast. -/
noncomputable def toR96 : R_168 →+* R_96 :=
  RingHom.codRestrict (ψ.comp evConstIntSubring.subtype) (EvConst S_96)
    fun x => ψ_mem x.val x.property

theorem toR96_injective : Function.Injective toR96 := by
  intro x y h
  have h' : ψ x.val = ψ y.val := congrArg Subtype.val h
  exact Subtype.ext (ψ_injective h')

end RR_148

/-- `RINGRELATION_000148`: `RING_000168` (eventually constant sequences in `ℤ`) `SUBRING_OF`
`RING_000096` (`R(ℚ, ℤ)`, a reduced `I₀` ring that is not exchange), via the pointwise cast
`ℤ → ℚ`: an eventually-constant integer sequence with eventual value `b` maps to an
eventually-constant rational sequence with eventual value `(b : ℚ) ∈ S_96`. -/
@[dart_ring_rel]
theorem RR_148 : SubringOf R_168 R_96 := ⟨RR_148.toR96, RR_148.toR96_injective⟩

end DartLean
