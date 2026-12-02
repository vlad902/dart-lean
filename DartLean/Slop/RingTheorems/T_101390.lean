module

public import DartLean.Slop.RingTheorems.T_101390.Regularity
public import DartLean.Slop.RingTheorems.T_101390.Quotient
public import DartLean.Slop.RingTheorems.T_100738
public import DartLean.Slop.RingTheorems.T_116

@[expose] public section

/-! # Right FPF and right Goldie with finite left uniform dimension

The right singular ideal is nilpotent. On its right annihilator, finite left uniform dimension
makes the kernels of right multiplication by powers of a fixed element eventually essential
in their successors. The semisimple representation on the injective hull puts a right-regular
element in each corresponding colon ideal, forcing stabilization. Induction over the
singular-ideal filtration extends stabilization to the ring. The left Ore equation for powers
of a right-regular element then makes that element regular.

The resulting classical left quotient ring is right self-injective. ACC on right annihilators
passes to the quotient, where Rutter's theorem gives left Artinianity. ACC on left annihilators
descends to the source, giving left Goldie and, by T_100738, both Ore conditions.

The proof uses Faticoni, *Localization in finite dimensional FPF rings* (1988), Cor. 3.3
and Thm. 4.3. Faticoni's Cor. 4.7 uses ACC on left annihilators where this proof uses finite
left uniform dimension. The proof here only needs finite left uniform dimension of the right
annihilator of the right singular ideal to obtain left ACC on annihilators and both Ore conditions.
The full left dimension hypothesis then supplies the remaining conjunct of left Goldie.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- The left-handed form of the FPF Goldie symmetry criterion. -/
theorem T_101390_mirror : P_79.{u}.left R ∧ P_86.left R ∧ P_85.right R →
    P_86.right R ∧ P_94.left R ∧ P_94.right R := by
  rintro ⟨h79, h86, h85⟩
  have h89 := FPFRegularity.P_89_right_of_regular h79 h86.1 (T_116_mirror.mp h86).1
    (fun _ => FPFRegularity.mem_nonZeroDivisors h79 h86 h85)
  exact ⟨T_116.mpr ⟨h89, h85⟩, T_100738_mirror ⟨h79, h86.1, h89⟩⟩

/-- Right FPF, right Goldie rings of finite left uniform dimension are left Goldie
and satisfy both Ore conditions. -/
@[dart_ring_theorem]
theorem T_101390 : P_79.{u}.right R ∧ P_86.right R ∧ P_85.left R →
    P_86.left R ∧ P_94.left R ∧ P_94.right R := by
  rintro ⟨h79, h86, h85⟩
  obtain ⟨h86', h94, h94'⟩ := T_101390_mirror (R := Rᵐᵒᵖ)
    ⟨h79, h86, (RingProperty.left_iff_right_op R).mp h85⟩
  exact ⟨(RingProperty.left_iff_right_op R).mpr h86', (RingProperty.left_iff_right_op R).mpr h94',
    h94⟩

end DartLean
