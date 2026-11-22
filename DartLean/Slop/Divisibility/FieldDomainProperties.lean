module

public import DartLean.RingProperties.P_113.Def
public import DartLean.RingProperties.P_114.Def
public import DartLean.Slop.RingTheorems.T_284
public import DartLean.Slop.RingTheorems.T_286
public import DartLean.Slop.RingTheorems.T_298
public import DartLean.Slop.RingTheorems.T_321
public import DartLean.Slop.RingTheorems.T_341
public import DartLean.Slop.RingTheorems.T_371

@[expose] public section

/-! # Fields have every domain-type property of the `P_113`–`P_145` cluster

Field instances of Euclidean (`P_113`), Dedekind (`P_111`), UFD (`P_114`), GCD (`P_123`), atomic
(`P_124`), Schreier (`P_126`), normal domain (`P_127`), Krull (`P_130`), Mori (`P_122`) and
Goldman (`P_145`) domains, mostly by the rule chains already formalized.  Used as the
"every stalk" input of the Boolean-witness `MP_11` refutations
(`not_MP_11_of_forces_isDomain`). -/

namespace DartLean

universe u

variable (K : Type u) [Field K]

theorem P_113_of_field : P_113.left K := P_113.of_field K

theorem P_111_of_field : P_111.left K := by
  dsimp [P_111, RingProperty.left]
  exact ⟨⟨⟨mul_comm⟩⟩, inferInstance⟩

theorem P_114_of_field : P_114.left K := by
  dsimp [P_114, RingProperty.left]
  exact ⟨⟨⟨mul_comm⟩⟩, inferInstance, inferInstance⟩

theorem P_1_of_field : P_1 K := ⟨⟨mul_comm⟩⟩

theorem P_123_of_field : P_123.left K := (T_321.mp ⟨P_1_of_field K, P_114_of_field K⟩).2.1

theorem P_124_of_field : P_124.left K := (T_341.mp ⟨P_1_of_field K, P_114_of_field K⟩).2.1

theorem P_126_of_field : P_126.left K := (T_341.mp ⟨P_1_of_field K, P_114_of_field K⟩).1

theorem P_130_of_field : P_130.left K := T_284 (P_111_of_field K)

theorem P_122_of_field : P_122.left K := T_286 (P_130_of_field K)

theorem P_127_of_field : P_127.left K := T_298 (P_111_of_field K)

theorem P_145_of_field : P_145.left K := T_371 (Field.toIsField K)

end DartLean
