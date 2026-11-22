module

public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.RingProperties.P_78.Def
public import DartLean.Slop.Modules.FinitelyCogenerated
public import DartLean.Slop.RingProperties.P_19.Basic

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000081`: *"ring is quasi-Frobenius `===>` ring is pseudo-Frobenius on the left and
right."*

`P_19` (quasi-Frobenius) is a `SymmetricRingProperty` (`IsNoetherianRing R ∧ Module.Injective R R`)
so it is written `P_19 R`. `P_78` (pseudo-Frobenius) is a plain `RingProperty`, written `P_78.left R`
per this repo's left-handed convention; DART's two-sided conclusion follows by instantiating this
theorem at `R := Rᵐᵒᵖ` (`P_78.right R` is `P_78.left Rᵐᵒᵖ`) and using `P_19.symmetric_iff` on the
hypothesis, so nothing is lost by stating only the left half.

Unfolded, the statement is
`(IsNoetherianRing R ∧ Module.Injective R R) → (Module.Injective R R ∧ P_103.left R)`,
so the self-injectivity conjunct is literally shared and the whole content is

> left Noetherian + left self-injective ⟹ `R` is finitely cogenerated as a left module.

The proof runs through Artinian-ness: a left Noetherian left self-injective ring is left Artinian
by Faith's theorem plus Hopkins–Levitzki (`isArtinianRing_of_P_19`, from `T_80`), and an Artinian
module is finitely cogenerated (`P_103_left_of_isArtinianRing`, from
`DartLean.Slop.Modules.FinitelyCogenerated`).
Cf. Nicholson–Yousif, *Quasi-Frobenius Rings*, Lemma 1.51 and Theorem 1.56. -/
@[dart_ring_theorem]
theorem T_81 : P_19 R → P_78.left R ∧ P_78.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P_19, P_64, P_78, P_80, P_103]
  rintro ⟨hnoeth, hinj⟩
  refine ⟨hinj, ?_⟩
  -- `R` is finitely cogenerated as a left module over itself, because it is left Artinian.
  have : IsArtinianRing R := isArtinianRing_of_P_19 ⟨hnoeth, hinj⟩
  exact P_103_left_of_isArtinianRing R

end DartLean
