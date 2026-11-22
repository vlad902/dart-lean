module

public import DartLean.Slop.Distributive.NoetherianSerial
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingProperties.P_77.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100127` — Warfield: a Noetherian, non-Artinian, indecomposable serial ring is prime and
hereditary

**Citation** (`T_100127/CITE.yaml`): G. Puninski, *Serial Rings*, Kluwer (2001), Corollary 7.25,
p. 90: *"Let R be a Noetherian not Artinian serial indecomposable ring.  Then R is prime and
hereditary."* (R. B. Warfield, *Serial rings and finitely presented modules*, J. Algebra 37
(1975), with Kirichenko's structure theorem.)

**Sides.**  DaRT's engine reads `lacks` on side `1` as `¬ (left Artinian ∧ right Artinian)`, which
is the hypothesis below.  (For serial rings the two sides agree anyway, Puninski Cor. 1.31, but the
proof does not need that.)

**Proof** (`DartLean/Slop/Distributive/NoetherianSerial.lean`, no structure theorem): Puninski proves it via the
classification `R ≅ Hₙ(V)`.  Here, for a complete family of local idempotents `eᵢ` with every
`eᵢR`, `Reᵢ` uniserial, call `i` a `Dm` row if `eᵢReᵢ` has a non-nilpotent non-unit `p`.  ACC on
one-sided ideals gives: `p` acts without torsion on `eᵢR`; every `0 ≠ r ∈ eᵢR` divides a power of
`p`; hence `0 ≠ r ∈ eᵢReⱼ`, `0 ≠ s ∈ eⱼR` ⟹ `rs ≠ 0`.  Lemma 7.15 propagates `Dm` along nonzero
`eᵢReⱼ` both ways, so `∑_{Dm} eᵢ` is central.  If it is `0`, every corner has a normal nilpotent
generator of its non-units and `R` is Artinian on both sides; so it is `1`, and then non-singularity
plus indecomposability give primeness (all `eᵢReⱼ ≠ 0`) and, via the Peirce-column filtration,
projectivity of every one-sided ideal. -/

variable {R : Type u} [Ring R]

/-- **T_100127** (Puninski, *Serial Rings*, Cor. 7.25): a left and right Noetherian, left and right
serial, directly irreducible ring which is not (left and right) Artinian is prime and left and
right hereditary. -/
@[dart_ring_theorem]
theorem T_100127 :
    P_64.left R ∧ P_64.right R ∧ ¬ (P_63.left R ∧ P_63.right R) ∧ P_77.left R ∧ P_77.right R ∧
      P_38 R → P_9 R ∧ P_70.left R ∧ P_70.right R :=
  fun ⟨h64l, h64r, h63, h77l, h77r, h38⟩ =>
    NoethSerial.prime_and_hereditary h64l h64r h77l h77r h38 h63

end DartLean
