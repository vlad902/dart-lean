module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.PiFactorwise
public import DartLean.Slop.Rings.R_168.Def
public import DartLean.Slop.Rings.R_209.Def

@[expose] public section

namespace DartLean

namespace RR_215

/-- Pointwise cast `ℤ → ℚ`, applied to sequences. -/
noncomputable def ψ : (ℕ → ℤ) →+* (ℕ → ℚ) := RingHom.piFactorwise fun _ : ℕ => Int.castRingHom ℚ

theorem ψ_injective : Function.Injective ψ :=
  RingHom.piFactorwise_injective _ fun _ => Int.cast_injective

theorem ψ_mem (a : ℕ → ℤ) (ha : a ∈ evConstIntSubring) : ψ a ∈ evConstSubring := by
  obtain ⟨b, N, hN⟩ := mem_evConstIntSubring.mp ha
  exact ⟨(b : ℚ), N, fun i hi => by simp [ψ, hN i hi]⟩

/-- The induced ring hom `R_168 → R_209`, sending an eventually-constant integer sequence to its
pointwise rational cast. -/
noncomputable def toR209 : R_168 →+* R_209 :=
  RingHom.codRestrict (ψ.comp evConstIntSubring.subtype) evConstSubring fun x => ψ_mem x.val x.property

theorem toR209_injective : Function.Injective toR209 := by
  intro x y h
  have h' : ψ x.val = ψ y.val := congrArg Subtype.val h
  exact Subtype.ext (ψ_injective h')

end RR_215

/-- `RINGRELATION_000215`: `RING_000168` (eventually constant sequences in `ℤ`) `SUBRING_OF`
`RING_000209` (eventually constant sequences in `ℚ`), via the pointwise cast `ℤ → ℚ`. -/
@[dart_ring_rel]
theorem RR_215 : SubringOf R_168 R_209 := ⟨RR_215.toR209, RR_215.toR209_injective⟩

end DartLean
