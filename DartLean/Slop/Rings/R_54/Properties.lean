module

public import DartLean.Slop.Rings.R_54.Def
public import DartLean.Slop.RingTheorems.T_156
public import DartLean.Slop.Rings.R_54.Socle
public import DartLean.Slop.RingTheorems.T_159
public import DartLean.Slop.RingTheorems.T_229
public import DartLean.Slop.Idealization.NilKernelTransfer
public import DartLean.Slop.Rings.R_69.Properties
public import DartLean.Slop.RingTheorems.T_348
public import DartLean.Slop.RingTheorems.T_358
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Distributive.PreValuationDistributive
public import DartLean.Slop.RingTheorems.T_252
public import DartLean.Slop.QuasiFrobenius.ChainDualRing
public import DartLean.Slop.RingTheorems.T_200

@[expose] public section

/-! # `R_54`: ring-property facts

Proofs of `P_m` facts about `R_54` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `T(D, V)` is commutative because `D` is and `V` is a central `D`-bimodule. -/
@[dart_ring_property]
theorem P_1_R_54 : P_1 R_54 := by
  dsimp [P_1, R_54]
  exact ⟨⟨mul_comm⟩⟩

end

section

/-! ### `RING_000054` is **local** (`PROP_000023`, `has_on_left = has_on_right = true`)

DART's recorded reason is
`Logic 71: valuation ring on the right <==> local and serial on the right`.
The `IsLocalRing R_54` instance is already established in `DartLean/Slop/Rings/R_54/Def.lean`;
`P_23` is a `SymmetricRingProperty`, so this covers both recorded sides. -/

/-- **`PROP_000023` holds for `RING_000054`.** -/
@[dart_ring_property]
theorem P_23_R_54 : P_23 R_54 := inferInstanceAs (IsLocalRing R_54)

end

section

/-! ### `RING_000054`, Clark's uniserial ring, is uniserial (`PROP_000076`)

DART records `PROP_000076` true on both sides (Nicholson–Yousif, *Quasi-Frobenius Rings*, p. 133);
this is the ring's defining feature and its DART name.

`R_54 = T(D, V)` with `D = ℤ_(2)` and `V = ℚ/ℤ_(2) = ℤ(2^∞)`.  `preValuationRing_trivSqZeroExt`
reduces the chain condition on `T(D, V)` to three inputs: `D` is a chain ring (a DVR), `V` is
**divisible** (`Zpinf.exists_r69_smul_eq`), and the cyclic `D`-submodules of `V` are
**comparable** (`Zpinf.cyclic_comparable_r69`: `ℤ` is `2`-adically dense in `ℤ_[2]`). -/

/-- **Clark's ring is a chain ring.** -/
instance R_54.preValuationRing : PreValuationRing R_54 :=
  preValuationRing_trivSqZeroExt (D := R_69) (M := Zpinf)
    (fun _ hd y ↦ Zpinf.exists_r69_smul_eq hd y) Zpinf.cyclic_comparable_r69

theorem R_54.chain : ∀ I J : Ideal R_54, I ≤ J ∨ J ≤ I :=
  fun I J ↦ (PreValuationRing.iff_ideal_total.mp R_54.preValuationRing).total I J

/-- `PROP_000076` (uniserial) holds on the left for `RING_000054`. -/
@[dart_ring_property]
theorem P_76_left_R_54 : P_76.left R_54 :=
  P_76_left_of_preValuationRing R_54

/-- `PROP_000076` (uniserial) holds on the right for `RING_000054`. -/
@[dart_ring_property]
theorem P_76_right_R_54 : P_76.right R_54 :=
  RingProperty.right_of_isMulCommutative CommMagma.to_isCommutative P_76_left_R_54

end

section

/-! ### Clark's ring has an essential socle (`PROP_000101`, recorded **true** on the right)

The socle is the minimum nonzero ideal `(inr [1/2])` (see `Socle.lean`), so it is contained in —
a fortiori meets — every nonzero ideal. -/

/-- `PROP_000101` (essential socle) holds on the left for `RING_000054`. -/
@[dart_ring_property]
theorem P_101_left_R_54 : P_101.left R_54 :=
  P_101_of_isAtom_of_chain P_76_left_R_54 R_54.isAtom_span_half

/-- `PROP_000101` (essential socle) holds on the right for `RING_000054`. -/
@[dart_ring_property]
theorem P_101_right_R_54 : P_101.right R_54 :=
  RingProperty.right_of_isMulCommutative CommMagma.to_isCommutative P_101_left_R_54

end

section

/-- `PROP_000100` (nonzero socle) holds on the left for `RING_000054`: the socle is essential
(`P_101_left_R_54`), hence nonzero (`T_156`). -/
@[dart_ring_property]
theorem P_100_left_R_54 : P_100.left R_54 := T_156 P_101_left_R_54

/-- `PROP_000100` (nonzero socle) holds on the right for `RING_000054`. -/
@[dart_ring_property]
theorem P_100_right_R_54 : P_100.right R_54 :=
  RingProperty.right_of_isMulCommutative CommMagma.to_isCommutative P_100_left_R_54

end

section

/-- `PROP_000081` (Kasch) holds on the left for `RING_000054`: a local ring with nonzero socle is
Kasch (`T_252_mirror`). -/
@[dart_ring_property]
theorem P_81_left_R_54 : P_81.left R_54 := T_252_mirror ⟨P_23_R_54, P_100_left_R_54⟩

/-- `PROP_000081` (Kasch) holds on the right for `RING_000054`. -/
@[dart_ring_property]
theorem P_81_right_R_54 : P_81.right R_54 :=
  RingProperty.right_of_isMulCommutative CommMagma.to_isCommutative P_81_left_R_54

end

section

/-! ### Clark's ring is a dual ring (`PROP_000091`, recorded **true** on the left)

DART cites Nicholson–Yousif, *Quasi-Frobenius Rings*, p. 133.  Nothing about the ideal lattice of
`T(D, V)` needs to be classified: `P_91_of_chain_of_isEssential_socle` derives the dual-ring
identity `ann(ann B) = B` from just two facts already established for `R_54`, namely that it is a
local chain ring (`R_54.preValuationRing`) with **essential socle** (`P_101_left_R_54`, the socle
being the minimal ideal `(inr [1/2])`). -/

/-- `PROP_000091` (dual ring) holds on the left for `RING_000054`. -/
@[dart_ring_property]
theorem P_91_left_R_54 : P_91.left R_54 :=
  P_91_of_chain_of_isEssential_socle P_76_left_R_54 P_101_left_R_54

/-- `PROP_000091` (dual ring) holds on the right for `RING_000054`. -/
@[dart_ring_property]
theorem P_91_right_R_54 : P_91.right R_54 :=
  RingProperty.right_of_isMulCommutative CommMagma.to_isCommutative P_91_left_R_54

end

section

/-! ### `PROP_000092` (continuous) for `RING_000054`

`R_54` is a dual ring on both sides (`P_91_left_R_54`, `P_91_right_R_54`), hence continuous on both sides (`T_200`,
DaRT's reason "Logic 200: dual on the left and right ===> continuous on the left and right").
Its `2 × 2` matrix ring is **not** continuous, not even CS (`R_54.not_P_92_M2`,
`DartLean/Slop/Rings/R_100114/Properties.lean`). -/

/-- **`PROP_000092` (continuous) holds on the left for `RING_000054`.** -/
@[dart_ring_property]
theorem P_92_left_R_54 : P_92.left R_54 := (T_200 ⟨P_91_left_R_54, P_91_right_R_54⟩).1

/-- **`PROP_000092` (continuous) holds on the right for `RING_000054`.** -/
@[dart_ring_property]
theorem P_92_right_R_54 : P_92.right R_54 := (T_200 ⟨P_91_left_R_54, P_91_right_R_54⟩).2

end

section

/-- `PROP_000108` (F-injective) holds on the left for `RING_000054`: it is dual on both sides
(`T_229`). -/
@[dart_ring_property]
theorem P_108_left_R_54 : P_108.left R_54 :=
  T_229.fiInjective_of_dual P_91_left_R_54 P_91_right_R_54

/-- `PROP_000108` (F-injective) holds on the right for `RING_000054`. -/
@[dart_ring_property]
theorem P_108_right_R_54 : P_108.right R_54 :=
  RingProperty.right_of_isMulCommutative CommMagma.to_isCommutative P_108_left_R_54

end

section

/-- `PROP_000107` (simple-injective) holds on the left for `RING_000054`: it is left F-injective
(`T_159`). -/
@[dart_ring_property]
theorem P_107_left_R_54 : P_107.left R_54 := T_159 P_108_left_R_54

/-- `PROP_000107` (simple-injective) holds on the right for `RING_000054`. -/
@[dart_ring_property]
theorem P_107_right_R_54 : P_107.right R_54 :=
  RingProperty.right_of_isMulCommutative CommMagma.to_isCommutative P_107_left_R_54

end

section

/-- **`RING_000054` is universally Japanese** (`PROP_000139`): a finite-type `R_54`-domain kills
the nil ideal `0 ⋉ V`, so it is a finite-type `ℤ_(2)`-domain, and `ℤ_(2)` is excellent
(`P_136_R_69`), hence universally Japanese ("UJmin", `NilKernel.P_139_trivSqZeroExt`). -/
@[dart_ring_property]
theorem P_139_R_54 : P_139 R_54 :=
  NilKernel.P_139_trivSqZeroExt (D := R_69) (M := Zpinf)
    ((T_348 (R := R_69)).mp (T_358 (DartLean.P_136_imp_P_135 P_136_R_69))).2

end

end DartLean
