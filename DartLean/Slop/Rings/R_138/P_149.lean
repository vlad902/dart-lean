module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_138.Def

@[expose] public section

namespace DartLean

/-- A localization of a countable ring is countable (it is a quotient of `M × A`-pairs). -/
theorem countable_of_isLocalization_138 {A : Type*} [CommRing A] [Countable A] (M : Submonoid A)
    (B : Type*) [CommRing B] [Algebra A B] [IsLocalization M B] : Countable B := by
  have hs := IsLocalization.mk'_surjective M (S := B)
  have : Countable (A × M) := inferInstance
  exact Function.Surjective.countable (f := fun p : A × M => IsLocalization.mk' B p.1 p.2)
    (fun b => by obtain ⟨p, h⟩ := hs b; exact ⟨p, h⟩)

instance : Countable L_138 :=
  countable_of_isLocalization_138 (nonZeroDivisors S_138) L_138

instance : Countable Bsub_138 :=
  inferInstanceAs (Countable {x : L_138 // x ∈ Bsub_138})

/-- `RING_000138` is countable (`PROP_000149`). -/
@[dart_ring_property]
theorem P_149_R_138 : P_149 R_138 := by
  dsimp [P_149, R_138]
  exact countable_of_isLocalization_138 M_138.primeCompl _

end DartLean
