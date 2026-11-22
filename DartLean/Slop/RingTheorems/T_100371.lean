module

public import DartLean.Slop.Localization.OreOfRegularUnits
public import DartLean.Slop.RingProperties.P_92.Def

@[expose] public section

namespace DartLean

/-! # `T_100371` — a left continuous ring is left and right Ore

**Proof.** Only the C2 half of continuity is used (`isUnit_of_mem_nonZeroDivisors_of_C2`): for
regular `s`, `R s ≅ R` (zero left annihilator), so C2 makes `R s` a direct summand,
`R = R s ⊕ I'`. Write `1 = a + b` with `a ∈ R s`, `b ∈ I'`. Then `s b = s - s a ∈ R s ∩ I' = 0`,
so `b = 0` and `1 ∈ R s`; a regular element with a one-sided inverse is a unit. Then
`P_94_left_right_of_forall_isUnit` applies.

The statement is exactly the entry; the helper lemma is the generalization noted in the entry
(any ring satisfying left C2 is left and right Ore), which DaRT cannot state for lack of a C2
property. -/

variable {R : Type*} [Ring R]

/-- In a ring satisfying the left C2 condition every regular element is a unit. -/
theorem isUnit_of_mem_nonZeroDivisors_of_C2
    (hC2 : ∀ I D : Submodule R R, (∃ D' : Submodule R R, IsCompl D D') →
      Nonempty (I ≃ₗ[R] D) → ∃ I' : Submodule R R, IsCompl I I')
    {s : R} (hs : s ∈ nonZeroDivisors R) : IsUnit s := by
  have hiso : Nonempty (Ideal.span ({s} : Set R) ≃ₗ[R] (⊤ : Submodule R R)) :=
    ⟨(linearEquivSpanSingleton (mem_nonZeroDivisors_iff.mp hs).2).symm.trans
      (LinearEquiv.ofTop ⊤ rfl).symm⟩
  obtain ⟨I', hI'⟩ := hC2 _ ⊤ ⟨⊥, isCompl_top_bot⟩ hiso
  have h1 : (1 : R) ∈ Ideal.span ({s} : Set R) ⊔ I' := hI'.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  have hsb1 : s * b ∈ I' := I'.smul_mem s hb
  have hsb2 : s * b ∈ Ideal.span ({s} : Set R) := by
    have : s * b = (1 - s * r) * s := by
      have hb' : b = 1 - r * s := by rw [← hab]; abel
      rw [hb', mul_sub, mul_one, sub_mul, one_mul, mul_assoc]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hsb : s * b = 0 := Submodule.disjoint_def.mp hI'.disjoint _ hsb2 hsb1
  have hb0 : b = 0 := (mem_nonZeroDivisors_iff.mp hs).1 _ hsb
  rw [hb0, add_zero] at hab
  exact isUnit_of_mul_eq_one_of_mem_nonZeroDivisors hs hab

@[dart_ring_theorem]
theorem T_100371 : P_92.left R → P_94.left R ∧ P_94.right R := fun h =>
  P_94_left_right_of_forall_isUnit fun _ hs => isUnit_of_mem_nonZeroDivisors_of_C2 h.2 hs

end DartLean
