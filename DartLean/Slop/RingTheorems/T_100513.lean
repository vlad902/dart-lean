module

public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.Socle.VRingLeftNonsingular

@[expose] public section

universe u

namespace DartLean

/-! # `T_100513` — a right V-ring is left nonsingular

**Citation** (`T_100513/CITE.yaml`, upstream `PUB_000065`): A. A. Tuganbaev, *Rings Close to
Regular*, Kluwer MAIA **545** (2002), **Proposition 22.2** (a right V-ring is right weakly
regular, i.e. `a ∈ aRaR`) and **Remark 20.6(1)** (a right weakly regular ring is left
nonsingular; the argument is that of Remark 20.5(3)).  Same fact: Michler–Villamayor,
*On rings whose simple modules are injective*, J. Algebra **25** (1973), Cor. 2.2 + Lemma 2.3(b).

**Statement vs. the entry.**  Same row.  The proof only uses full right idempotence
(`a ∈ aRaR`), which is not a DaRT property; the conclusion cannot be made two-sided with current
knowledge ("right V ⟹ right nonsingular" is open).
The Lean proof is `isLeftNonsingular_of_P_75_right`. -/

variable {R : Type u} [Ring R]

/-- **T_100513** (DaRT side codes `3 ⟹ 2`): a right V-ring (`PROP_000075` right) is left
nonsingular (`PROP_000073` left). -/
@[dart_ring_theorem]
theorem T_100513 (hV : P_75.right R) : P_73.left R :=
  isLeftNonsingular_of_P_75_right hV

end DartLean
