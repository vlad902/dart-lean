module

public import DartLean.RingProperties.P_2.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingTheorems.T_100929

@[expose] public section

universe u

namespace DartLean

/-! # `T_100930`: semiprime ∧ simple left socle ∧ directly irreducible ⟹ division ring

**Proof.**  By `SemiprimeSimpleSocle.exists_central` (the engine of `T_100929`) the left socle is
`R e` for a nonzero *central* idempotent `e`.  Directly irreducible forces `e = 1`, so `R` itself is
a minimal left ideal, and `exists_corner_inverse` at `e = 1` gives every nonzero element a two-sided
inverse.  No hypothesis can be dropped: `D × ℤ` (`D` a division ring) is semiprime with simple left
socle `D × 0`; `k[x]/(x²)` is directly irreducible with simple socle; `ℤ` is semiprime and directly
irreducible with zero socle.  No published source stating the rule is
known; it is a corollary of the standard Brauer-lemma argument.
-/

variable {R : Type u} [Ring R]

/-- **T_100930** (matching `T_100930/LOG.yaml`, side codes `0:11 ∧ 2:98 ∧ 0:38 ⟹ 0:2`):
*semiprime ∧ simple left socle ∧ directly irreducible ⟹ division ring.* -/
@[dart_ring_theorem]
theorem T_100930 : P_11 R ∧ P_98.left R ∧ P_38 R → P_2 R := by
  rintro ⟨hsemi, h98, h38⟩
  have hat : IsAtom (Ring.socle R) := isSimpleModule_iff_isAtom.mp h98
  obtain ⟨e, he, he0, hc, hS, -⟩ := SemiprimeSimpleSocle.exists_central hsemi hat
  obtain rfl : e = 1 := (h38 e he hc).resolve_left he0
  rw [hS] at hat
  have hnt : Nontrivial R := ⟨⟨1, 0, he0⟩⟩
  refine ⟨hnt, fun a ha => ?_⟩
  obtain ⟨b, hba, hab⟩ := exists_corner_inverse he hat (a := a) (by simpa using ha)
  simp only [one_mul, mul_one] at hba hab
  exact ⟨⟨a, b, hab, hba⟩, rfl⟩

/-- The mirror of **T_100930**: *semiprime ∧ simple right socle ∧ directly irreducible ⟹ division
ring.* -/
theorem T_100930_mirror : P_11 R ∧ P_98.right R ∧ P_38 R → P_2 R := fun ⟨h11, h98, h38⟩ =>
  (P_2.symmetric_iff R).mpr (T_100930 (R := Rᵐᵒᵖ) ⟨P_11.symmetric h11, h98, P_38.symmetric h38⟩)

end DartLean
