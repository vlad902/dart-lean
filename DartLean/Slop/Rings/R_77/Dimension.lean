module

public import DartLean.Slop.Rings.R_77.Properties
public import DartLean.Slop.Rings.R_77.Def
public import DartLean.Slop.Dimension.GlobalDimension
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_77_card_eq : Cardinal.mk R_77 = ℵ₀ := by
  dsimp [R_77]
  have e : Zsqrtd (-5) ≃ ℤ × ℤ := ⟨fun x => (x.re, x.im), fun p => ⟨p.1, p.2⟩,
    fun _ => rfl, fun _ => rfl⟩
  rw [Cardinal.mk_congr e, Cardinal.mk_prod, Cardinal.mk_int]
  simp

/-- `ℤ√(-5)` is the ring of integers of `ℚ(√-5)`, so it is `1`-dimensional. Concretely: `≤ 1` is
`R_77_dimensionLEOne` (going up from `ℤ`) via `Ring.krullDimLE_iff`, and `≥ 1` because a domain of
dimension `≤ 0` is a field (`Ring.KrullDimLE.isField_of_isDomain`) while `ℤ√(-5)` is not
(`R_77_not_isField`). This mirrors `IsPrincipalIdealRing.ringKrullDim_eq_one`, which does not apply
directly since `ℤ√(-5)` is not a PID. -/
@[dart_ring_fact]
theorem R_77_krullDim_eq : ringClassicalKrullDim R_77 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  dsimp [R_77]
  refine eq_of_le_of_not_lt ?_ fun h' ↦ R_77_not_isField ?_
  · rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
    infer_instance
  · have h'' : ringKrullDim (Zsqrtd (-5)) ≤ 0 := Order.le_of_lt_succ h'
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h''
    exact Ring.KrullDimLE.isField_of_isDomain

/-! # `DIM_000005` (weak global dimension) for `RING_000077`, `ℤ[√-5]`

`R_77` is a Dedekind domain that is not a field, so it is hereditary (`P_70_left_R_77`) and not
semisimple; hence its weak global dimension is `1`. -/

@[dart_ring_fact]
theorem R_77_weakGlobalDim_eq : weakGlobalDim R_77 = 1 := by
  let : IsDomain R_77 := inferInstanceAs (IsDomain (Zsqrtd (-5)))
  exact weakGlobalDim_eq_one_of_hereditary_of_not_isField R_77 P_70_left_R_77 R_77_not_isField

/-- DART's `DIM_000002` (composition length) for `RING_000077`: `∞`.  `R_77` is a
commutative ring of nonzero Krull dimension (`R_77_krullDim_eq`), hence not Artinian
(Hopkins–Levitzki). -/
@[dart_ring_fact]
theorem R_77_length_eq : Module.length R_77 R_77 = ⊤ := by
  have hnt : Nontrivial R_77 := by unfold R_77; infer_instance
  exact length_self_eq_top_of_ringKrullDim_ne_zero (by rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_77_krullDim_eq)]; norm_num)

/-- DART's `DIM_000002` (composition length) for `RING_000077`, **right** value: `∞`.
`R_77` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_77_length_op_eq : Module.length R_77ᵐᵒᵖ R_77ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_77]; exact R_77_length_eq

end DartLean
