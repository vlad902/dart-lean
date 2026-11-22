module

public import DartLean.Slop.Rings.R_76.Def
public import DartLean.Slop.Dimension.GlobalDimension
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.KrullDimension.PID

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_76_card_eq : Cardinal.mk R_76 = ℵ₀ := by
  dsimp [R_76]
  have e : GaussianInt ≃ ℤ × ℤ := ⟨fun x => (x.re, x.im), fun p => ⟨p.1, p.2⟩,
    fun _ => rfl, fun _ => rfl⟩
  rw [Cardinal.mk_congr e, Cardinal.mk_prod, Cardinal.mk_int]
  simp

@[dart_ring_fact]
theorem R_76_krullDim_eq : ringClassicalKrullDim R_76 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  dsimp [R_76]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one GaussianInt R_76_not_isField

/-! # `DIM_000005` (weak global dimension) for `RING_000076`

`R_76` is a principal ideal domain that is not a field, so every ideal is projective
(`projective_ideal_of_isPrincipalIdealRing`) and it is not semisimple; hence its weak global
dimension is `1`.
-/

@[dart_ring_fact]
theorem R_76_weakGlobalDim_eq : weakGlobalDim R_76 = 1 := by
  let : IsDomain R_76 := inferInstance
  let : IsPrincipalIdealRing R_76 := inferInstanceAs (IsPrincipalIdealRing GaussianInt)
  exact weakGlobalDim_eq_one_of_hereditary_of_not_isField R_76
    (fun I ↦ projective_ideal_of_isPrincipalIdealRing I)
    (not_isField_of_ringKrullDim_eq_one ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_76_krullDim_eq))

/-- DART's `DIM_000002` (composition length) for `RING_000076`: `∞`.  `R_76` is a
commutative ring of nonzero Krull dimension (`R_76_krullDim_eq`), hence not Artinian
(Hopkins–Levitzki). -/
@[dart_ring_fact]
theorem R_76_length_eq : Module.length R_76 R_76 = ⊤ := by
  have hnt : Nontrivial R_76 := by unfold R_76; infer_instance
  exact length_self_eq_top_of_ringKrullDim_ne_zero (by rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_76_krullDim_eq)]; norm_num)

/-- DART's `DIM_000002` (composition length) for `RING_000076`, **right** value: `∞`.
`R_76` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_76_length_op_eq : Module.length R_76ᵐᵒᵖ R_76ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_76]; exact R_76_length_eq

end DartLean
