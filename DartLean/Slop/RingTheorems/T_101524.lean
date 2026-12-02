module

public import DartLean.Slop.CommutativeAlgebra.GoldmanMoriDimension
public import DartLean.RingProperties.P_54.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.KrullDimZero
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

universe u

namespace DartLean

/-! # `T_101524` — a Goldman Mori domain that is not a field has Krull dimension `1`

**Citation.**  No published source is known (compare Barucci, *Mori domains*, 2000; Barucci–Houston
1996).

**Proof.**  `GoldmanMori.ringKrullDim_le_one` gives `dim ≤ 1`.  A domain of dimension `≤ 0` is a
field (`Ring.KrullDimLE.isField_of_isDomain`), so a non-field has `dim ≥ 1`.

For a Goldman Mori domain the field case is exactly `dim = 0`, so
`¬ P_54` cannot be dropped (and conversely `dim = 1` forces non-field). -/

variable {R : Type u} [Ring R]

/-- **T_101524**: a Goldman domain that is a Mori domain and not a field has classical Krull
dimension `1`. -/
@[dart_ring_theorem]
theorem T_101524 : P_145 R ∧ P_122 R ∧ ¬ P_54 R → ringClassicalKrullDim R = 1 := by
  rintro ⟨h145, ⟨hc, hd, hwf⟩, hnf⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsDomain R := hd
  obtain ⟨u, hu, hdvd⟩ := exists_forall_dvd_pow_of_P_145 h145
  have hle := GoldmanMori.ringKrullDim_le_one hu
    (fun P hP hP0 => mem_of_isPrime_of_ne_bot_of_forall_dvd_pow hdvd hP hP0) hwf
  have hnle : ¬ Ring.KrullDimLE 0 R := fun h => hnf Ring.KrullDimLE.isField_of_isDomain
  rw [Ring.krullDimLE_iff] at hnle
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  rw [not_le] at hnle
  refine le_antisymm (by exact_mod_cast hle) ?_
  revert hnle hle
  generalize ringKrullDim R = d
  induction d using WithBot.recBotCoe with
  | bot => simp
  | coe n =>
    induction n using ENat.recTopCoe with
    | top => intros; exact le_top
    | coe m =>
      intro _ hm
      have : 0 < m := by exact_mod_cast hm
      exact_mod_cast this

end DartLean
