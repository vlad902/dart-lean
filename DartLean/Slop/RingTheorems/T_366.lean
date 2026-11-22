module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.RingProperties.P_119.Def
public import DartLean.Slop.RingProperties.P_135.Def
public import DartLean.Slop.CommutativeAlgebra.NormalAscent

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The localness half of `T_366`, which is immediate: `P_23` is literally the first component of
`P_119`. -/
theorem T_366_isLocalRing : P_23 R ∧ P_118 R ∧ P_135 R → P_23 R := fun h ↦ h.1

/-- DART's `LOG_000366`: "ring is local AND ring is normal AND ring is quasi-excellent ===> ring
is analytically normal" (`PROP_000023` ∧ `PROP_000118` ∧ `PROP_000135` ⟹ `PROP_000119`,
`variety = 0`, side code `0` throughout).

All four properties are `SymmetricRingProperty`s, so no sidedness is involved, and no hypothesis
beyond DART's is needed — in particular Noetherianity is *not* missing: `P_135` is
Grothendieck ∧ J-2 and `IsGrothendieckRing` has `IsNoetherianRing` as its first conjunct
(cf. `T_465`).

**Mathematical content.** This is the standard "quasi-excellent normal local ⟹ analytically
normal" theorem (EGA IV 7.8.3 (v); Matsumura, *Commutative Ring Theory*, Corollary to Thm 23.9,
p. 184; Stacks [0C23](https://stacks.math.columbia.edu/tag/0C23)).  Being a G-ring makes the
formal fibres of `R` geometrically regular, hence regular, hence *normal*; `R → R̂` is flat with
`R̂` Noetherian; and the fibre criterion for normality (Stacks
[0C22](https://stacks.math.columbia.edu/tag/0C22)) concludes.

All of that is packaged as `DartLean.isNormalRing_localCompletion` in
`DartLean/Slop/CommutativeAlgebra/NormalAscent.lean`, and the whole chain is closed: `IsNoetherianRing R̂` comes from
mathlib PR #38331, flatness from `AdicCompletion.flat_of_isNoetherian`, "regular ⟹ normal" from
`IsRegularLocalRing.isIntegrallyClosed` (itself unlocked by this repo's Auslander–Buchsbaum
theorem `T_316`, `DartLean/Slop/CommutativeAlgebra/RegularLocalUFD.lean`), and the fibre criterion from
`DartLean/Slop/Excellence/NormalFiberCriterion.lean`, which proves Stacks 0C22 in full generality without
Serre's criterion, `(Rk)`/`(Sk)` or depth theory.

Note that `IsJ2` is unused: only the Grothendieck half of quasi-excellence is needed, and of that
only the formal fibres of `R` itself.  The trivial special case where `R` is *already* complete is proved
unconditionally in `T_510`. -/
@[dart_ring_theorem]
theorem T_366 : P_23 R ∧ P_118 R ∧ P_135 R → P_119 R := by
  dsimp [P_23, P_118, P_135, P_119]
  rintro ⟨hloc, ⟨hcomm, hnorm⟩, _, hG, _⟩
  refine ⟨hcomm, hloc, ?_⟩
  let : CommRing R := IsMulCommutative.instCommRing
  have := hloc
  have := hG.1
  exact isNormalRing_localCompletion hnorm hG.hasGeometricallyRegularFormalFibers

end DartLean
