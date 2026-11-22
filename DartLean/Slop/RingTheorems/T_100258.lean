module

public import DartLean.Slop.Radicals.FisherNilSubring
public import DartLean.Slop.Radicals.NITwoPrimal
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_22.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100258` — ACC on left and right annihilators ∧ nil radical ⟹ nilpotent radical

**Citation** (`T_100258/CITE.yaml`): F. W. Anderson and K. R. Fuller, *Rings and Categories of
Modules*, 2nd ed., GTM 13, Springer (1992), Exercise 29.2.  The proof follows A. W. Chatters and
C. R. Hajarnavis, *Rings with Chain Conditions*, Pitman Research Notes 44 (1980), Theorem 1.34
(Herstein–Small: ACC on left and right annihilators ⟹ every nil subring is nilpotent), via
J. W. Fisher's Lemmas 1.32–1.33 (`DartLean/Slop/Radicals/FisherNilSubring.lean`).

**Statement vs. the entry.**  Same row.  The hub lemma `FisherNil.isNilpotent_of_acc_both` is
stated for an arbitrary nil two-sided ideal (Herstein–Small for nil ideals), and is applied here
to `J(R)`; it is nil by `P_22`.  `Nontrivial R` is not needed.

**Companion row (beyond the source).**  `T_100258/LOG_2.yaml` records *NI ∧ ACC on left and right
annihilators ⟹ 2-primal* (`T_100258_2`): same hub lemma applied to the ideal of nilpotents
of an NI ring. -/

variable {R : Type u} [Ring R]

/-- **T_100258** (DaRT side codes `1, 0 ⟹ 0`): *ACC on left and right annihilators ∧ nil radical ⟹
nilpotent radical*. -/
@[dart_ring_theorem]
theorem T_100258 : (P_89.left R ∧ P_89.right R) ∧ P_22 R → P_21 R :=
  fun ⟨⟨hl, hr⟩, hnil⟩ => FisherNil.isNilpotent_of_acc_both hl hr (Ring.jacobson R) hnil

/-- **Companion row** (`T_100258/LOG_2.yaml`, side codes `0, 1 ⟹ 0`): *NI ∧ ACC on left and right
annihilators ⟹ 2-primal* — Herstein–Small makes the ideal of nilpotents nilpotent, so it lies in
every prime, and `NITwoPrimal.P_34_of_isNilpotent_nilIdeal` finishes. -/
@[dart_ring_theorem]
theorem T_100258_2 : P_33 R ∧ (P_89.left R ∧ P_89.right R) → P_34 R :=
  fun ⟨hNI, hl, hr⟩ => NITwoPrimal.P_34_of_isNilpotent_nilIdeal hNI
    (FisherNil.isNilpotent_of_acc_both hl hr _ fun _ hx => hx)

end DartLean
