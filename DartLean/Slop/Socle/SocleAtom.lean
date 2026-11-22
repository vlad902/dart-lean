module

public import DartLean.Slop.Socle.Socle

/-! # Minimal ideals inside the socle

`SocleAtom.exists_isAtom_le_of_le_socle`: a nonzero left ideal contained in `Ring.socle R`
contains a minimal left ideal.
-/

@[expose] public section

universe u

namespace DartLean

namespace SocleAtom

variable {R : Type u} [Ring R]

/-- A nonzero left ideal inside the socle contains a minimal left ideal. -/
theorem exists_isAtom_le_of_le_socle {K : Ideal R} (hK : K ≤ Ring.socle R) (h0 : K ≠ ⊥) :
    ∃ A : Ideal R, IsAtom A ∧ A ≤ K := by
  set S := Ring.socle R
  set K' : Submodule R S := Submodule.comap S.subtype K
  rcases IsSemisimpleModule.eq_bot_or_exists_simple_le (R := R) (M := S) K' with h | ⟨m, hmK, hm⟩
  · exfalso
    apply h0
    rw [eq_bot_iff]
    intro x hx
    have : (⟨x, hK hx⟩ : S) ∈ K' := Submodule.mem_comap.2 hx
    rw [h] at this
    simpa using congrArg Subtype.val ((Submodule.mem_bot R).1 this)
  · refine ⟨m.map S.subtype, ?_, ?_⟩
    · rw [← isSimpleModule_iff_isAtom]
      exact .congr (m.equivMapOfInjective _ S.subtype_injective).symm
    · rintro _ ⟨y, hy, rfl⟩
      exact Submodule.mem_comap.1 (hmK hy)

end SocleAtom

end DartLean
