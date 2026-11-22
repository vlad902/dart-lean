module

public import DartLean.Slop.Radicals.FisherNilSubring
public import DartLean.Slop.Radicals.NITwoPrimal
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_22.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100270` — right Goldie ∧ nil radical ⟹ nilpotent radical

**Citation** (`T_100270/CITE.yaml`): A. W. Chatters and C. R. Hajarnavis, *Rings with Chain
Conditions*, Pitman Research Notes 44 (1980), Theorem 1.35 (Lanski): in a right Goldie ring every
nil subring is nilpotent.  Proof via J. W. Fisher's Lemmas 1.32–1.33
(`DartLean/Slop/Radicals/FisherNilSubring.lean`, `FisherNil.isNilpotent_of_goldie`), stated for nil
two-sided ideals and applied to `J(R)`.

**Statement vs. the entry.**  Same row.  `LOG.yaml` records `symmetric: false` (the entry said
`true`): the hypothesis is one-sided and the mirror, *left Goldie ∧ nil radical ⟹ nilpotent
radical*, holds too (`T_100270_left`).

**Companion row (beyond the source).**  `T_100270/LOG_2.yaml` records *NI ∧ right
Goldie ⟹ 2-primal* (`T_100270_2`): Lanski makes the ideal of nilpotents of an NI ring
nilpotent, hence contained in every prime, and `NITwoPrimal.P_34_of_isNilpotent_nilIdeal` (Shin's
"nilpotents = prime radical ⟹ 2-primal", via `T_195`'s word descent modulo the nilpotents)
finishes. -/

variable {R : Type u} [Ring R]

/-- Mirror of `T_100270`: *left Goldie ∧ nil radical ⟹ nilpotent radical*. -/
theorem T_100270_left : P_86.left R ∧ P_22 R → P_21 R :=
  fun ⟨hg, hnil⟩ => FisherNil.isNilpotent_of_goldie hg (Ring.jacobson R) hnil

/-- **T_100270** (DaRT side codes `3, 0 ⟹ 0`): *right Goldie ∧ nil radical ⟹ nilpotent radical*. -/
@[dart_ring_theorem]
theorem T_100270 : P_86.right R ∧ P_22 R → P_21 R :=
  fun ⟨hg, hnil⟩ => (P_21.symmetric_iff R).mpr
    (T_100270_left (R := Rᵐᵒᵖ) ⟨hg, (P_22.symmetric_iff R).mp hnil⟩)

/-- Mirror of `T_100270_2`: *NI ∧ left Goldie ⟹ 2-primal*. -/
theorem T_100270_2_left : P_33 R ∧ P_86.left R → P_34 R :=
  fun ⟨hNI, hg⟩ => NITwoPrimal.P_34_of_isNilpotent_nilIdeal hNI
    (FisherNil.isNilpotent_of_goldie hg _ fun _ hx => hx)

/-- **Companion row** (`T_100270/LOG_2.yaml`, side codes `0, 3 ⟹ 0`): *NI ∧ right Goldie ⟹
2-primal*. -/
@[dart_ring_theorem]
theorem T_100270_2 : P_33 R ∧ P_86.right R → P_34 R :=
  fun ⟨hNI, hg⟩ => (P_34.symmetric_iff R).mpr
    (T_100270_2_left (R := Rᵐᵒᵖ) ⟨(P_33.symmetric_iff R).mp hNI, hg⟩)

end DartLean
