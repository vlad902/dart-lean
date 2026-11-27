module

public import DartLean.Slop.Modules.SemifirProjectiveFree
public import DartLean.Slop.RingProperties.P_93.Def
public import DartLean.Slop.RingTheorems.T_139
public import DartLean.RingProperties.P_70.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100146` — a semifir is a right fir iff it is right hereditary

**Citation** (`T_100146/CITE.yaml`): P. M. Cohn, *Free Ideal Rings and Localization in General
Rings*, Cambridge University Press (2006), Exercise 2.3.9 (p. 123): a semifir is a right fir iff it
is right hereditary. The entry reads "ring is free ideal ring on the right <==> ring is hereditary
on the right AND ring is semi free ideal ring"; Cohn's semifir hypothesis on the left is implied
by being a right fir (`T_139`).

**Proof.** A fir's ideals are free, hence projective. Conversely, over a semifir *every*
projective module is free (Cohn, op. cit., Theorem 2.3.2), proved in
`DartLean/Slop/Modules/SemifirProjectiveFree.lean` (`SemifirProjectiveFree.free_of_projective_of_fg_free`)
by Kaplansky's transfinite argument folded into one Zorn's lemma, with the countable case
(Albrecht / Cohn Thm 2.1.4) done by filtering along basis coordinates. Right ideals of a right
hereditary semifir are projective, hence free, and IBN comes with `P_15`.

**Strengthening.** None in the statement (it is the entry's iff). The left version
`T_100146_left` is also proved, and the underlying helper is stronger than needed: it only uses
that f.g. one-sided ideals are free (no IBN) and gives freeness of all projective modules. -/

variable {R : Type u} [Ring R]

/-- Left version of **T_100146**: a semifir is a left fir iff it is left hereditary. -/
theorem T_100146_left (h : P_15 R) : P_93.left R ↔ P_70.left R := by
  refine ⟨fun h93 I => ?_, fun h70 => ⟨fun I => ?_, h.2⟩⟩
  · have := h93.1 I
    exact Module.Projective.of_free
  · have := h70 I
    exact SemifirProjectiveFree.free_of_projective_of_fg_free h.1 I

/-- **T_100146** (Cohn, *Free Ideal Rings and Localization in General Rings*, Ex. 2.3.9): a ring
is a right fir (`PROP_000093`, right) iff it is a right hereditary (`PROP_000070`, right) semifir
(`PROP_000015`). -/
@[dart_ring_theorem]
theorem T_100146 : P_93.right R ↔ P_15 R ∧ P_70.right R :=
  ⟨fun h => have h15 := T_139 (Or.inr h)
    ⟨h15, (T_100146_left (R := Rᵐᵒᵖ) (P_15.symmetric h15)).mp h⟩,
   fun ⟨h15, h70⟩ => (T_100146_left (R := Rᵐᵒᵖ) (P_15.symmetric h15)).mpr h70⟩

end DartLean
