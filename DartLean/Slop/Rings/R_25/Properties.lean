module

public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingTheorems.T_87
public import DartLean.Slop.RingTheorems.T_270
public import DartLean.Slop.RingTheorems.T_201
public import DartLean.Slop.RingTheorems.T_159
public import DartLean.Slop.RingTheorems.T_91
public import DartLean.Slop.RingTheorems.T_138
public import DartLean.Slop.RingTheorems.T_157
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_25.Def
public import DartLean.Slop.RingTheorems.T_586
public import DartLean.Slop.QuasiFrobenius.FrobeniusLocal
public import DartLean.Slop.QuasiFrobenius.FrobeniusAlgebra
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_35.Def
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraReversible
public import DartLean.Slop.Rings.R_25.Duo
public import DartLean.RingProperties.P_36.Def
public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.RingTheorems.T_256
public import DartLean.Slop.RingTheorems.T_80
public import DartLean.Slop.RingTheorems.T_89
public import DartLean.Slop.RingTheorems.T_160

@[expose] public section

/-! # `R_25`: ring-property facts

Proofs of `P_m` facts about `R_25` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000019` (quasi-Frobenius) for `RING_000025`** — a group algebra of a finite group
over a field.  DART's own reason for `PROP_000018` (see `P_18_R_25`) applies here too:
*"Every group ring of a finite group over a field is a Frobenius algebra."* -/
@[dart_ring_property]
theorem P_19_R_25 : P_19 R_25 :=
  GroupAlgebraFrobenius.P_19_monoidAlgebra (ZMod 2) (QuaternionGroup 2)

end

section

/-! ### `RING_000025` (`𝔽₂[Q₈]`) is Frobenius, and has simple socle

Two DART rows at once, from one structural input each:

* `P_19_R_25` — **quasi-Frobenius**, by the general theorem that a group algebra of a finite
  group over a field is a Frobenius algebra (`GroupAlgebraFrobenius.P_19_monoidAlgebra`,
  `DartLean/Slop/QuasiFrobenius/FrobeniusAlgebra.lean`), which is DART's own reason for `PROP_000018` here:
  *"Every group ring of a finite group over a field is a Frobenius algebra."*
* `𝔽₂[Q₈]` is **local** (`R_25.Aux.instIsLocalRing`, already in `Def.lean`: `Q₈` is a `2`-group
  and `𝔽₂` has characteristic `2`, so the augmentation ideal is nil).

Over a local ring, quasi-Frobenius already forces a *simple* socle (`PROP_000098`) and, since a
local ring has exactly one simple left module, an isomorphism `soc(R) ≅ R ⧸ J(R)`
(`PROP_000018`).  See `DartLean/Slop/QuasiFrobenius/FrobeniusLocal.lean`.

DART's own reason for `PROP_000098` is *"local + left/right dual ⟹ simple socles"*; the route
here replaces "left/right dual" by the (equivalent, and already available) self-injectivity.
-/

instance : IsLocalRing R_25 := R_25.Aux.instIsLocalRing

/-- **`PROP_000018` (Frobenius) for `RING_000025`**, `𝔽₂[Q₈]`. -/
@[dart_ring_property]
theorem P_18_R_25 : P_18 R_25 :=
  P_18_of_isLocalRing_of_P_19 R_25 P_19_R_25

end

section

/- `F_2[Q_8]` is local because `Q_8` is a `2`-group and `F_2` has characteristic `2`: the
augmentation ideal (kernel of `F_2[Q_8] → F_2`) is the unique maximal ideal, and is nil. This is
proved in `DartLean/Slop/Rings/R_25/Def.lean` (`R_25.Aux.instIsLocalRing`), where the same underlying
fact is also used for the Jacobson radical/nilpotents/zero-divisors/idempotents. -/
@[dart_ring_property]
theorem P_23_R_25 : P_23 R_25 := by
  dsimp [P_23]
  exact R_25.Aux.instIsLocalRing

end

section

/-! ### `RING_000025 = 𝔽₂[Q₈]` is reversible (`PROP_000035`)

This is Marks's Example 7 (G. Marks, *Reversible and symmetric rings*, J. Pure Appl. Algebra
**174** (2002), no. 3, 311–318, pp. 316–317), the smallest known reversible non-symmetric ring.

Marks infers reversibility from his Proposition 6 (for `k` commutative and `G` finite, `kG` is
reversible iff it satisfies the insertion-of-factors condition `(SI)`) together with the duo
property of `𝔽₂Q₈`.  Here the same reduction is made directly: `DartLean.reversible_of_mul_single`
(`DartLean/Slop/MonoidAlgebra/GroupAlgebraReversible.lean`) shows that for *any* finite group algebra over a
commutative ring the duo condition `x · g ∈ kG · x` forces reversibility, because `kG` is a
symmetric algebra under the trace `tr x = x_1`.  The duo condition for `𝔽₂Q₈` is
`R_25.Aux.mul_single_mem_span`, certified in `Duo.lean`.

So no second finite case analysis is needed here: `PROP_000035` for `RING_000025` is a corollary
of `PROP_000084` for `RING_000025`. -/

/-- `RING_000025` (`𝔽₂[Q₈]`) is **reversible**: `ab = 0 → ba = 0`.  DART's `PROP_000035`,
`has_on_left = true`, citing Marks's Example 7. -/
@[dart_ring_property]
theorem P_35_R_25 : P_35 R_25 := by
  intro a b hab
  refine reversible_of_mul_single (fun x g => ?_) (a : R_25.Aux.A) b hab
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (R_25.Aux.mul_single_mem_span x g)
  exact ⟨c, by rw [← hc, smul_eq_mul]⟩

end

section

open MonoidAlgebra

namespace R_25.Core

/-! ### `RING_000025` (`𝔽₂[Q₈]`) is not a symmetric ring

Marks, *Reversible and symmetric rings*, J. Pure Appl. Algebra **174** (2002) 311–318, uses
`𝔽₂[Q₈]` as his example of a reversible ring that is not symmetric.  An explicit witness for the
failure of symmetry is

`a = u = 1 + i`,  `b = v = 1 + j`,  `c = v u`,

for which `a b c = u v v u = u (v²) u = u τ u = τ u² = τ² = 0` (with `τ = 1 + z = u² = v²`
central and square-zero — all of this is already in `Def.lean`), while

`a c b = u (v u) v = (u v)² = ∑_{g ∈ Q₈} g ≠ 0`,

the norm element, whose coefficient at `1` is `1`.  The second computation needs only the
coefficient-of-the-identity functional (`GroupAlgebraFrobenius.frobeniusForm`): of the sixteen
products `gh` with `g, h ∈ {1, i, j, ij}` exactly one — `1·1` — equals the identity. -/

/-- `𝔽₂[Q₈] = R_25` spelled out. -/
abbrev A : Type := MonoidAlgebra (ZMod 2) (QuaternionGroup 2)

/-- `u = 1 + i`. -/
noncomputable def uu : A := 1 + MonoidAlgebra.single (QuaternionGroup.a 1) 1
/-- `v = 1 + j`. -/
noncomputable def vv : A := 1 + MonoidAlgebra.single (QuaternionGroup.xa 0) 1

/-- `i ∈ Q₈`. -/
abbrev gi : QuaternionGroup 2 := QuaternionGroup.a 1
/-- `j ∈ Q₈`. -/
abbrev gj : QuaternionGroup 2 := QuaternionGroup.xa 0

theorem uu_sq : uu * uu = R_25.Aux.τ := by
  rw [R_25.Aux.τ, uu, mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, single_mul_single,
    mul_one, show gi * gi = R_25.Aux.z from by decide,
    show (1 : A) + single gi 1 + (single gi 1 + single R_25.Aux.z 1)
      = (single gi 1 + single gi 1) + (1 + single R_25.Aux.z 1) from by abel,
    R_25.Aux.add_self, zero_add]

theorem vv_sq : vv * vv = R_25.Aux.τ := by
  rw [R_25.Aux.τ, vv, mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, single_mul_single,
    mul_one, show gj * gj = R_25.Aux.z from by decide,
    show (1 : A) + single gj 1 + (single gj 1 + single R_25.Aux.z 1)
      = (single gj 1 + single gj 1) + (1 + single R_25.Aux.z 1) from by abel,
    R_25.Aux.add_self, zero_add]

/-- `u v v u = 0`. -/
theorem abc_eq_zero : uu * vv * (vv * uu) = 0 := by
  have h1 : uu * vv * (vv * uu) = uu * (vv * vv) * uu := by noncomm_ring
  rw [h1, vv_sq]
  have h2 : uu * R_25.Aux.τ * uu = R_25.Aux.τ * (uu * uu) := by
    rw [← (R_25.Aux.τ_commute uu).eq]; noncomm_ring
  rw [h2, uu_sq, R_25.Aux.τ_mul_τ]

theorem uv_expand :
    uu * vv = single (1 : QuaternionGroup 2) 1 + single gj 1 + single gi 1 + single (gi * gj) 1 := by
  rw [uu, vv, mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, single_mul_single, mul_one,
    MonoidAlgebra.one_def]
  abel

/-- The coefficient of the identity in `(u v)²` is `1`, so `(u v)² ≠ 0`. -/
theorem frob_uv_sq :
    GroupAlgebraFrobenius.frobeniusForm (ZMod 2) (QuaternionGroup 2) ((uu * vv) * (uu * vv))
      = 1 := by
  rw [uv_expand]
  simp only [add_mul, mul_add, single_mul_single, mul_one, map_add,
    GroupAlgebraFrobenius.frobeniusForm_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  decide

theorem acb_ne_zero : uu * (vv * uu) * vv ≠ 0 := by
  have heq : uu * (vv * uu) * vv = (uu * vv) * (uu * vv) := by noncomm_ring
  intro h
  rw [heq] at h
  have hf := frob_uv_sq
  rw [h, map_zero] at hf
  exact absurd hf (by decide)

end R_25.Core

/-- **`PROP_000036` ("symmetric") fails for `RING_000025`**, `𝔽₂[Q₈]` — Marks, *Reversible and
symmetric rings*, J. Pure Appl. Algebra **174** (2002) 311–318.  The witness is
`a = 1+i`, `b = 1+j`, `c = (1+j)(1+i)`: `abc = 0` because `(1+j)² = 1+z = (1+i)²` is central and
square-zero, while `acb = ((1+i)(1+j))²` is the norm element `∑_{g ∈ Q₈} g ≠ 0`. -/
@[dart_ring_property]
theorem not_P_36_R_25 : ¬ P_36 R_25 := by
  intro h
  exact R_25.Core.acb_ne_zero (h R_25.Core.uu R_25.Core.vv (R_25.Core.vv * R_25.Core.uu) R_25.Core.abc_eq_zero)

end

section

@[dart_ring_property]
theorem P_43_R_25 : P_43 R_25 := by
  dsimp [P_43]
  exact Finite.of_fintype R_25

end

section

/-- DART records `PROP_000063` (Artinian) as **true on the left** for `RING_000025`.  It is
immediate from `PROP_000043`: the ring is finite, and a finite ring is left Artinian. -/
@[dart_ring_property]
theorem P_63_left_R_25 : P_63.left R_25 := inferInstanceAs (IsArtinianRing R_25)

/-- The same **on the right** (`P_63.right R = IsArtinianRing Rᵐᵒᵖ`): `R_25ᵐᵒᵖ` is finite too. -/
@[dart_ring_property]
theorem P_63_right_R_25 : P_63.right R_25 := by
  have : Finite R_25ᵐᵒᵖ := Finite.of_equiv _ MulOpposite.opEquiv
  exact inferInstanceAs (IsArtinianRing R_25ᵐᵒᵖ)

end

section

/-! `PROP_000078` for `RING_000025`, both sides, from quasi-Frobenius (`T_81`). -/

@[dart_ring_property]
theorem P_78_left_R_25 : P_78.left R_25 := (T_81 P_19_R_25).1

@[dart_ring_property]
theorem P_78_right_R_25 : P_78.right R_25 := (T_81 P_19_R_25).2

end

section

/-! `PROP_000079` (left) for `RING_000025`, from quasi-Frobenius (`T_256`). -/

@[dart_ring_property]
theorem P_79_left_R_25 : P_79.left R_25 := (T_256.mp P_19_R_25).2

end

section

/-! `PROP_000080` (left self-injective) for `RING_000025`: part of quasi-Frobenius. -/

@[dart_ring_property]
theorem P_80_left_R_25 : P_80.left R_25 := P_19_R_25.2

end

section

/-! `PROP_000091` (dual) for `RING_000025`, both sides, from quasi-Frobenius (`T_80`). -/

@[dart_ring_property]
theorem P_91_left_R_25 : P_91.left R_25 := (T_80.mp P_19_R_25).2.1

@[dart_ring_property]
theorem P_91_right_R_25 : P_91.right R_25 := (T_80.mp P_19_R_25).2.2

end

section

/-! `PROP_000092` (left) for `RING_000025`, from left self-injectivity (`T_89`). -/

@[dart_ring_property]
theorem P_92_left_R_25 : P_92.left R_25 := T_89 P_80_left_R_25

end

section

/-! `PROP_000108` (left) for `RING_000025`, from left self-injectivity (`T_91`). -/

@[dart_ring_property]
theorem P_108_left_R_25 : P_108.left R_25 := T_91 P_80_left_R_25

end

section

/-! `PROP_000095` (left) for `RING_000025` (`T_160`). -/

@[dart_ring_property]
theorem P_95_left_R_25 : P_95.left R_25 := T_160 P_108_left_R_25

end

section

/-! ### `PROP_000098` (simple socle) for `RING_000025`, `𝔽₂[Q₈]`, on **both** sides

DART records `has_on_left = has_on_right = true`, reason *"local + left/right dual ⟹ simple
socles"*.

`𝔽₂[Q₈]` is local and quasi-Frobenius (`P_19_R_25`), and both properties pass to the opposite
ring — locality by `isLocalRing_op`, quasi-Frobenius by Nakayama's theorem `P_19.symmetric` — so
`P_98_of_isLocalRing_of_P_19` applies on each side. -/

/-- `PROP_000098` (simple socle) holds for `RING_000025` on the left. -/
@[dart_ring_property]
theorem P_98_left_R_25 : P_98.left R_25 := P_98_of_isLocalRing_of_P_19 R_25 P_19_R_25

/-- `PROP_000098` (simple socle) holds for `RING_000025` on the right. -/
@[dart_ring_property]
theorem P_98_right_R_25 : P_98.right R_25 := by
  have : IsLocalRing R_25ᵐᵒᵖ := isLocalRing_op R_25
  exact P_98_of_isLocalRing_of_P_19 R_25ᵐᵒᵖ (P_19.symmetric P_19_R_25)

end

section

/-! `PROP_000101` (left; essential socle) for `RING_000025`: it is Artinian. -/

@[dart_ring_property]
theorem P_101_left_R_25 : P_101.left R_25 :=
  haveI : IsArtinianRing R_25 := P_63_left_R_25
  isEssential_socle_of_isArtinianRing R_25

end

section

/-! `PROP_000102` (left) for `RING_000025` (`T_87`). -/

@[dart_ring_property]
theorem P_102_left_R_25 : P_102.{0}.left R_25 := (T_87.mp P_78_left_R_25).2

end

section

/-! `PROP_000105` (left; uniform) for `RING_000025`: essential simple socle (`T_270`). -/

@[dart_ring_property]
theorem P_105_left_R_25 : P_105.left R_25 := T_270 ⟨P_101_left_R_25, P_98_left_R_25⟩

end

section

/-! `PROP_000106` for `RING_000025`, both sides, from two-sided duality (`T_201`). -/

@[dart_ring_property]
theorem P_106_left_R_25 : P_106.left R_25 := (T_201 ⟨P_91_left_R_25, P_91_right_R_25⟩).1

@[dart_ring_property]
theorem P_106_right_R_25 : P_106.right R_25 :=
  (T_201 ⟨P_91_left_R_25, P_91_right_R_25⟩).2

end

section

/-! `PROP_000107` (left) for `RING_000025` (`T_159`). -/

@[dart_ring_property]
theorem P_107_left_R_25 : P_107.left R_25 := T_159 P_108_left_R_25

end

section

/-! `PROP_000109` (left) for `RING_000025` (`T_138`). -/

@[dart_ring_property]
theorem P_109_left_R_25 : P_109.left R_25 := T_138 P_92_left_R_25

end

section

/-! `PROP_000110` (left) for `RING_000025` (`T_157`). -/

@[dart_ring_property]
theorem P_110_left_R_25 : P_110.left R_25 := T_157 P_109_left_R_25

end

section

open QuaternionGroup

/-- `R_25 ≃+* R_25ᵐᵒᵖ`, built by transporting the group-inversion anti-automorphism
`g ↦ g⁻¹ : Q_8 ≃* Q_8ᵐᵒᵖ` (`MulEquiv.inv'`) across the monoid-algebra construction, then
identifying `MonoidAlgebra (ZMod 2)ᵐᵒᵖ Q_8ᵐᵒᵖ` with `(MonoidAlgebra (ZMod 2) Q_8)ᵐᵒᵖ`
(`MonoidAlgebra.opRingEquiv`) — the `ZMod 2` coefficients only need `RingEquiv.toOpposite` since
`ZMod 2` is commutative. -/
private noncomputable def invEquiv : R_25 ≃+* R_25ᵐᵒᵖ :=
  ((MonoidAlgebra.mapDomainRingEquiv (ZMod 2) (MulEquiv.inv' (QuaternionGroup 2))).trans
    (MonoidAlgebra.mapRingEquiv (QuaternionGroup 2)ᵐᵒᵖ (RingEquiv.toOpposite (ZMod 2)))).trans
    MonoidAlgebra.opRingEquiv.symm

private theorem invEquiv_single (g : QuaternionGroup 2) (c : ZMod 2) :
    invEquiv (MonoidAlgebra.single g c) =
      MulOpposite.op (MonoidAlgebra.single g⁻¹ c) := by
  change (MonoidAlgebra.opRingEquiv.symm)
      ((MonoidAlgebra.mapRingEquiv (QuaternionGroup 2)ᵐᵒᵖ (RingEquiv.toOpposite (ZMod 2)))
        ((MonoidAlgebra.mapDomainRingEquiv (ZMod 2) (MulEquiv.inv' (QuaternionGroup 2)))
          (MonoidAlgebra.single g c))) = _
  rw [MonoidAlgebra.mapDomainRingEquiv_single]
  rw [show (MulEquiv.inv' (QuaternionGroup 2)) g = MulOpposite.op g⁻¹ from
    congrFun (MulEquiv.inv'_apply (QuaternionGroup 2)) g]
  rw [MonoidAlgebra.mapRingEquiv_single, RingEquiv.toOpposite_apply,
    MonoidAlgebra.opRingEquiv_symm_single]
  simp

/-- `x ↦ unop (invEquiv (unop (invEquiv x)))` as an `AddMonoidHom`, so that `MonoidAlgebra`'s
"agree on `single`s" extensionality (`addHom_ext'`) applies without needing to separately handle
an `SMul` case. -/
private noncomputable def doubleInv : R_25 →+ R_25 where
  toFun x := MulOpposite.unop (invEquiv (MulOpposite.unop (invEquiv x)))
  map_zero' := by simp
  map_add' x y := by simp [map_add]

private theorem doubleInv_eq_id : doubleInv = AddMonoidHom.id R_25 := by
  apply MonoidAlgebra.addHom_ext'
  intro m
  ext c
  simp only [AddMonoidHom.comp_apply, MonoidAlgebra.singleAddHom_apply, doubleInv,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, invEquiv_single, MulOpposite.unop_op, inv_inv]
  rfl

private theorem invEquiv_invEquiv (x : R_25) :
    MulOpposite.unop (invEquiv (MulOpposite.unop (invEquiv x))) = x :=
  congrFun (congrArg (DFunLike.coe) doubleInv_eq_id) x

/-- The `star` operation on `R_25`: the linear extension of group inversion `g ↦ g⁻¹`. -/
private noncomputable instance starOp : Star R_25 := ⟨fun x => MulOpposite.unop (invEquiv x)⟩

private theorem star_def (x : R_25) : star x = MulOpposite.unop (invEquiv x) := rfl

private noncomputable instance : StarRing R_25 where
  star_involutive x := invEquiv_invEquiv x
  star_mul x y := by simp [star_def, map_mul, MulOpposite.unop_mul]
  star_add x y := by simp [star_def, map_add]

@[dart_ring_property]
theorem P_163_R_25 : P_163 R_25 := ⟨inferInstance⟩

end

section

/-! `PROP_000178` for `RING_000025`: local quasi-Frobenius (`T_586`). -/

@[dart_ring_property]
theorem P_178_R_25 : P_178 R_25 := T_586 ⟨P_23_R_25, P_19_R_25⟩

end

end DartLean
