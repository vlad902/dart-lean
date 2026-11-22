module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.RingProperties.P_173.Def
public import DartLean.Slop.RingTheorems.T_4
public import DartLean.Slop.RingTheorems.T_71
public import DartLean.Slop.RingTheorems.T_75
public import DartLean.Slop.RingTheorems.T_101
public import DartLean.Slop.RingTheorems.T_134
public import DartLean.Slop.RingTheorems.T_149
public import DartLean.Slop.RingTheorems.T_178
public import DartLean.Slop.RingTheorems.T_179
public import DartLean.Slop.RingTheorems.T_180
public import DartLean.Slop.RingTheorems.T_380
public import DartLean.Slop.RingTheorems.T_528


@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000334`: *"ring is commutative AND ring is directly irreducible AND ring is serial
on the left and right `<==>` ring is valuation ring."*

`PROP_000001` (commutative) and `PROP_000038` (directly irreducible) carry side code `0` and are
`SymmetricRingProperty`s; `PROP_000077` (serial) carries side code `1` ("on the left and right"),
formalized as `P_77.left R ∧ P_77.right R`; `PROP_000173` (valuation ring) carries side code `0`
and is symmetric.

**Extra hypothesis `[Nontrivial R]`, not flagged per this repo's policy for it.** Every step below
that produces or consumes locality (`P_23`, Mathlib's `IsLocalRing`, which extends `Nontrivial`)
needs it; `T_71`/`T_380` already carry the same side condition. DART's rule is not exercised
against the zero ring in its data.

**Forward direction** (`⟹`), composing eight already-formalized theorems:

1. `T_4` (commutative `⟹` symmetric) → `T_178` (symmetric `⟹` reversible) → `T_179` (reversible
   `⟹` semicommutative) → `T_180` (semicommutative `⟹` Abelian) chain commutativity down to
   `P_40 R` (every idempotent central — automatic for a commutative ring, routed through the same
   four theorems the redundancy certificate names).
2. `T_149` (strongly connected `⟺` Abelian ∧ directly irreducible), used backwards, gives
   `P_37 R`.
3. `T_75` (serial `⟹` semiperfect) → `T_101` (semiperfect `⟹` clean) → `T_134` (clean `⟹`
   exchange) chain the left-serial hypothesis down to `P_47 R`.
4. `T_380` (exchange ∧ strongly connected `⟺` local), used forwards, gives `P_23 R`.
5. `T_71` (uniserial `⟺` local ∧ serial), used backwards on each side (`R` and `Rᵐᵒᵖ`, the latter
   via `P_23.symmetric`), gives `P_76.left R` and `P_76.right R`.
6. `T_528` (uniserial on both sides ∧ commutative `⟺` valuation ring — itself `LOG_000525` read
   with a redundant two-sided hypothesis), used forwards, finishes.

**Backward direction** (`⟸`):

1. `T_528`, used backwards, gives `P_76.left R`, `P_76.right R` and `P_1 R`.
2. `T_71`, used forwards on each side, gives `P_23 R`/`P_23 Rᵐᵒᵖ` and `P_77.left R`/`P_77.right R`.
3. Directly irreducibility is not part of the certificate's route here: a local ring's only
   idempotents are `0` and `1` (`IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing`),
   which is in particular `P_38 R` (centrality of the idempotent is unused). -/
@[dart_ring_theorem]
theorem T_334 [Nontrivial R] :
    P_1 R ∧ P_38 R ∧ (P_77.left R ∧ P_77.right R) ↔ P_173 R := by
  have hntop : Nontrivial Rᵐᵒᵖ :=
    ⟨MulOpposite.op 0, MulOpposite.op 1, fun h => zero_ne_one (MulOpposite.op_injective h)⟩
  have := hntop
  constructor
  · rintro ⟨hcomm, hdi, hserialL, hserialR⟩
    have hab : P_40 R := T_180 (T_179 (T_178 (T_4 hcomm)))
    have hstrong : P_37 R := T_149.mpr ⟨hab, hdi⟩
    have hsp : P_25 R := T_75_of_left hserialL
    have hclean : P_52 R := T_101 hsp
    have hexch : P_47 R := T_134 hclean
    have hlocal : P_23 R := T_380.mp ⟨hexch, hstrong⟩
    have huniL : P_76.left R := T_71.mpr ⟨hlocal, hserialL⟩
    have hlocalOp : P_23 Rᵐᵒᵖ := P_23.symmetric hlocal
    have huniR : P_76.left Rᵐᵒᵖ := (T_71 (R := Rᵐᵒᵖ)).mpr ⟨hlocalOp, hserialR⟩
    exact T_528.mp ⟨⟨huniL, huniR⟩, hcomm⟩
  · intro hval
    obtain ⟨⟨huniL, huniR⟩, hcomm⟩ := T_528.mpr hval
    obtain ⟨hlocal, hserialL⟩ := T_71.mp huniL
    obtain ⟨hlocalOp, hserialR⟩ := (T_71 (R := Rᵐᵒᵖ)).mp huniR
    have : IsLocalRing R := hlocal
    have hdi : P_38 R := fun e he _ =>
      IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing he
    exact ⟨hcomm, hdi, hserialL, hserialR⟩

end DartLean
