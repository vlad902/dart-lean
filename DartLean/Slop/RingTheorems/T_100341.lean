module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.Dimension.GlazGlobalDimTwo
public import MathlibPRs.PR31999.RingTheory.GlobalDimension

@[expose] public section

universe u

namespace DartLean

/-! # `T_100341` — a commutative ring of global dimension `≤ 2` is reduced

**Citation** (`T_100341/CITE.yaml`): R. E. MacRae, *On cardinality, cohomology and a conjecture of
Rosenberg and Zelinsky*, Trans. Amer. Math. Soc. 118 (1965) 243–246, Lemma 2.1.

**Statement vs entry:** generalized.  The entry has global dimension `≤ 2` on *both* sides; only
the **left** global dimension is used (`T_100341_le`), so the row carries `DIM_000004` on side 2 with
`symmetric: false`.  No Noetherian hypothesis is needed.

**Proof.** For every maximal ideal `m`, `gl.dim R_m ≤ gl.dim R ≤ 2`
(`globalDimension_localization_le`); a commutative local ring of global dimension `≤ 2` is a
domain (`GlazDimTwo.isDomain_of_globalDimension_le_two`), hence reduced; reducedness is a local
property (`isReduced_ofLocalizationMaximal`). -/

variable {R : Type u} [Ring R]

/-- **T_100341** (generalized to the left global dimension): commutative ∧ left global dimension
`≤ 2` ⟹ reduced. -/
theorem T_100341_le (hcomm : P_1 R) (hgl : globalDimension.{u} R ≤ 2) : P_10 R := by
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  change IsReduced R
  refine isReduced_ofLocalizationMaximal R (fun m _ ↦ ?_)
  have hm : globalDimension.{u} (Localization.AtPrime m) ≤ 2 :=
    (globalDimension_localization_le m.primeCompl).trans hgl
  have := GlazDimTwo.isDomain_of_globalDimension_le_two hm
  infer_instance

/-- The mirror of `T_100341`: **right** global dimension `≤ 2`. -/
theorem T_100341_right (hcomm : P_1 R) (hgl : globalDimension.{u} Rᵐᵒᵖ ≤ 2) : P_10 R := by
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  refine T_100341_le hcomm ?_
  rwa [globalDimension_eq_of_ringEquiv (RingEquiv.toOpposite R)]

/-- **T_100341** as stated in the entry (global dimension `≤ 2` on both sides). -/
theorem T_100341_both (hcomm : P_1 R) (hgl : globalDimension.{u} R ≤ 2)
    (_ : globalDimension.{u} Rᵐᵒᵖ ≤ 2) : P_10 R :=
  T_100341_le hcomm hgl

/-- **T_100341** (`T_100341/LOG.yaml`), the row's exact value `2` of `T_100341_le`. -/
@[dart_ring_theorem]
theorem T_100341 : P_1 R ∧ globalDimension.{u} R = 2 → P_10 R := fun ⟨h, hgl⟩ =>
  T_100341_le h hgl.le

end DartLean
