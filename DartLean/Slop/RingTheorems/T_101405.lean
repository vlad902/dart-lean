module

public import DartLean.Slop.Distributive.DistributiveGoldieOre
public import DartLean.RingProperties.P_32.Def

@[expose] public section

namespace DartLean

/-! # Distributive semicommutative rings of finite uniform dimension are Ore

On the left, take finitely many two-sided uniform closures meeting every nonzero
left ideal. Each closure detects zero divisors of both orientations by completely
prime ideals. Finite prime avoidance applied to the Stephenson split then gives
a regular Ore multiplier. The rule combines these arguments; no published source
is known. -/

namespace T101405

open DistributiveUniformDim

variable {R : Type*} [Ring R]

private def Q (hd : P_104.left R) (U : Ideal R) : Set R :=
  {y | ∃ v ∈ hat hd U, v ≠ 0 ∧ y * v = 0}

private theorem isCP_Q (hd : P_104.left R) (hsc : P_32 R) {U : Ideal R}
    (hU : IsUniformSubmodule U) : IsCP (Q hd U) := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU.1
  refine ⟨⟨v, le_hat U hv, hv0, zero_mul _⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro y z ⟨a, ha, ha0, hya⟩ ⟨b, hb, hb0, hzb⟩
    obtain ⟨c, d, he, he0⟩ := exists_common_of_mem_hat hU ha ha0 hb hb0
    refine ⟨c * a, (hat hd U).mul_mem_left c ha, he0, ?_⟩
    rw [add_mul, ← mul_assoc, hsc y a hya c, he, ← mul_assoc, hsc z b hzb d, add_zero]
  · rintro r y ⟨v, hv, hv0, hy⟩
    exact ⟨v, hv, hv0, by rw [mul_assoc, hy, mul_zero]⟩
  · rintro y r ⟨v, hv, hv0, hy⟩
    exact ⟨v, hv, hv0, hsc y v hy r⟩
  · rintro ⟨v, -, hv0, hv⟩
    exact hv0 (by simpa using hv)
  · rintro y z ⟨v, hv, hv0, hyz⟩
    by_cases hz : z * v = 0
    · exact Or.inr ⟨v, hv, hv0, hz⟩
    · exact Or.inl ⟨z * v, (hat hd U).mul_mem_left z hv, hz, by rwa [← mul_assoc]⟩

theorem left (hd : P_104.left R) (hsc : P_32 R) (h85 : P_85.left R) : P_94.left R := by
  classical
  obtain ⟨s, hs, hmeet⟩ := exists_uniform_finset hd h85
  refine P_94_left_of_cover hd (s.image (T hd) ∪ s.image (Q hd)) ?_ ?_ ?_
  · intro P hP
    rcases Finset.mem_union.mp hP with h | h
    · obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp h
      exact isCP_T (hs U hU)
    · obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp h
      exact isCP_Q hd hsc (hs U hU)
  · intro P hP t ht
    rcases Finset.mem_union.mp hP with h | h
    · obtain ⟨U, -, rfl⟩ := Finset.mem_image.mp h
      exact not_mem_T_of_mem_nonZeroDivisors U ht
    · obtain ⟨U, -, rfl⟩ := Finset.mem_image.mp h
      rintro ⟨v, -, hv0, hv⟩
      exact hv0 ((mem_nonZeroDivisors_iff.mp ht).1 v hv)
  · intro y hy
    rw [mem_nonZeroDivisors_iff]
    constructor
    · intro x hx
      by_contra hx0
      let K : Ideal R :=
        { carrier := {v | y * v = 0}
          zero_mem' := mul_zero _
          add_mem' := fun ha hb => by
            change y * _ = 0
            rw [mul_add, ha, hb, add_zero]
          smul_mem' := fun r v hv => by
            change y * (r * v) = 0
            rw [← mul_assoc]
            exact hsc y v hv r }
      have hxK : x ∈ K := hx
      obtain ⟨U, hU, hKU⟩ := hmeet K (fun h => hx0 (by
        rw [h, Submodule.mem_bot] at hxK
        exact hxK))
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKU
      exact hy _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hU)) ⟨v, hv.2, hv0, hv.1⟩
    · intro x hx
      by_contra hx0
      have hxK : x ∈ leftAnnihilator {y} := mem_leftAnnihilator_singleton.mpr hx
      obtain ⟨U, hU, hKU⟩ := hmeet (leftAnnihilator {y}) (fun h => hx0 (by
        rw [h, Submodule.mem_bot] at hxK
        exact hxK))
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKU
      exact hy _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hU))
        ⟨v, hv.2, hv0, mem_leftAnnihilator_singleton.mp hv.1⟩

end T101405

@[dart_ring_theorem]
theorem T_101405 {R : Type*} [Ring R] :
    P_104.right R ∧ P_32 R ∧ P_85.right R → P_94.right R :=
  fun ⟨hd, hsc, h85⟩ => T101405.left hd (P_32.symmetric hsc) h85

end DartLean
