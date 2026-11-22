module

public import DartLean.Slop.RingProperties.P_135.Def
public import DartLean.RingProperties.P_140.Def
public import DartLean.Slop.Excellence.UniversallyJapanese

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000358`: *"ring is quasi-excellent ===> ring is Nagata."*

Both properties are `SymmetricRingProperty`s built with
`SymmetricRingProperty.ofCommRingProperty` (DART marks `PROP_000135` and `PROP_000140`
`commutative_only`), so there is no handedness question here at all: no side codes, both sides
appear unsuffixed, and the shared `IsMulCommutative` witness is simply passed through.

Unfolded, the statement is: if `R` is Noetherian, all its formal fibres are geometrically
regular (`IsGrothendieckRing`, `PROP_000133`) and `R` is J-2 (`PROP_000134`), then `R` is
universally Japanese (`P_139`, i.e. every finite-type `R`-algebra that is a domain is N-2) and
Noetherian (`P_64.left`). This is Stacks 07QV / EGA IV 7.8.6.

**Noetherianity is not an extra hypothesis.** `P_140` demands a Noetherian conjunct that DART's
hypothesis `PROP_000135` does not name, but `P_133`'s `IsGrothendieckRing` *bundles*
`IsNoetherianRing R` (a G-ring is by definition Noetherian with geometrically regular formal
fibres), so `hG.1` discharges it. DART's rule therefore needs no hypothesis it does not state,
and the second conjunct of the conclusion is free.

The whole content is the first conjunct, universal Japanese-ness. It is genuine and deep
commutative algebra, and it is reduced in `DartLean/Slop/Excellence/UniversallyJapanese.lean` to the
*single* named obligation `isN1_of_isGrothendieckRing_of_finiteType` — *a finite-type algebra
over a G-ring which is a J-2 domain is N-1* — now **proved** (`#print axioms DartLean.T_358`
reports only `propext, Classical.choice, Quot.sound`; see `DartLean/Slop/Excellence/UniversallyJapanese.lean`
for the route).
Two of the four steps of the classical proof are proved there: `IsJ2.of_finiteType` (the J-2
half of the ascent step) and `P139.isJapanese_of_isN1` (Stacks 0351, which reduces N-2 to N-1
and so disposes of the inseparable case). -/
@[dart_ring_theorem]
theorem T_358 : P_135 R → P_140 R := by
  dsimp [P_135, P_140]
  rintro ⟨hcomm, hG, hJ2⟩
  refine ⟨hcomm, ⟨hcomm, ?_⟩, hG.1⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  intro A _ _ hft hdom
  exact P139.isJapanese_of_isGrothendieckRing_of_finiteType hG hft (hJ2.of_finiteType hft)

end DartLean
