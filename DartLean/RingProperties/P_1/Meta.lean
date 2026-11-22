module


public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_1.Def

@[expose] public section

namespace DartLean

-- TODO PR? (analog for groups is Mathlib/Algebra/Group/Subgroup/Map.lean:371)
--instance (R : Type*) [Ring R] [IsMulCommutative R] (S : Subring R) : IsMulCommutative S :=
--  IsMulCommutative.of_setLike_mul_comm fun a _ b _ ↦ mul_comm' a b

@[dart_metaproperty]
theorem MP_3_P_1 : MP_3 P_1 := by
  dsimp [MP_3, P_1]
  intro R _ S h
  let _ : CommRing R := IsMulCommutative.instCommRing
  infer_instance

@[dart_metaproperty]
theorem MP_4_P_1 : MP_4 P_1 := by
  dsimp [MP_4, P_1]
  intro R _ I hI h
  let _ : CommRing R := IsMulCommutative.instCommRing
  infer_instance

@[dart_metaproperty]
theorem MP_5_P_1 : MP_5 P_1 := by
  dsimp [MP_5, P_1]
  intro ι _ _ R _ hi
  let _ : ∀ i, CommRing (R i) := fun i ↦ have := hi i; IsMulCommutative.instCommRing
  infer_instance

@[dart_metaproperty]
theorem MP_6_P_1 : MP_6 P_1 := by
  dsimp [MP_6, P_1]
  intro ι _ R _ hi
  let _ : ∀ i, CommRing (R i) := fun i ↦ have := hi i; IsMulCommutative.instCommRing
  infer_instance

@[dart_metaproperty]
theorem MP_7_P_1 : MP_7 P_1 := by
  dsimp [MP_7, P_1]
  intro R _ e idem h
  let _ : CommRing R := IsMulCommutative.instCommRing
  infer_instance

@[dart_metaproperty]
theorem MP_8_P_1 : MP_8 P_1 := by
  dsimp [MP_8, P_1]
  intro R _ e idem hfull h
  let _ : CommRing R := IsMulCommutative.instCommRing
  infer_instance

@[dart_metaproperty]
theorem MP_9_P_1 : MP_9 P_1 := by
  dsimp [MP_9, P_1]
  intro R _ S _ h
  infer_instance

@[dart_metaproperty]
theorem MP_10_P_1 : MP_10 P_1 := by
  dsimp [MP_10, P_1]
  intro R _ S
  infer_instance

@[dart_metaproperty]
theorem MP_12_P_1 : MP_12 P_1 := by
  dsimp [MP_12, P_1]
  intro R _ S
  let _ : CommRing R := IsMulCommutative.instCommRing
  infer_instance

end DartLean
