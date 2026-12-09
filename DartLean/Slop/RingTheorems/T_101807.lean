module

public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.RingTheorems.T_101806
public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.Distributive.DistributiveUniformDimHelpers
public import DartLean.Slop.ChainConditions.PFSymmetry
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_89.Def

@[expose] public section

universe u

namespace DartLean

open DistributiveUniformDim

variable {R : Type u} [Ring R]

/-! # Two-sided ACC on annihilators and semicommutative right co-Hopfian rings are left Kasch

For each maximal annihilator of a nonzero element, choose an element outside it whose right
annihilator is maximal among right annihilators outside that prime. Semicommutativity makes this
one choice separate that maximal annihilator from every other one. An infinite family would then
give a strictly increasing chain of left annihilators, contradicting left ACC. Prime avoidance
and right co-Hopfianity show every maximal left ideal is a maximal annihilator. The final Kasch
criterion is Nicholson–Yousif, *Quasi-Frobenius Rings*, Proposition 1.44(3) ⇒ (1); the preceding
implication is proved here, and no published source for it was found.
-/

/-- In a semicommutative ring, for each maximal left annihilator `P` there is an element outside
`P` whose right annihilator contains the right annihilator of every element outside `P`. -/
private theorem exists_separator (haccR : P_89.right R) (hsc : P_32 R)
    {P : Ideal R} (hP : MaxAnn P) :
    ∃ c : R, c ∉ P ∧ ∀ a : R, a ∉ P →
      leftAnnihilator ({MulOpposite.op a} : Set Rᵐᵒᵖ) ≤
        leftAnnihilator ({MulOpposite.op c} : Set Rᵐᵒᵖ) := by
  classical
  let Poset := {I : Ideal Rᵐᵒᵖ // ∃ X : Set Rᵐᵒᵖ, I = leftAnnihilator X}
  have hacc : P_89.left Rᵐᵒᵖ :=
    (RingProperty.right_iff_left_op R).mp haccR
  have hwf : WellFoundedGT Poset :=
    wellFoundedGT_leftAnnihilatorPoset (R := Rᵐᵒᵖ) hacc
  let ann (a : R) : Poset :=
    ⟨leftAnnihilator ({MulOpposite.op a} : Set Rᵐᵒᵖ), {MulOpposite.op a}, rfl⟩
  let A : Set Poset := {I | ∃ a : R, a ∉ P ∧ I = ann a}
  have hA : A.Nonempty := by
    refine ⟨ann 1, 1, ?_, rfl⟩
    intro h
    obtain ⟨x, hx, rfl, _⟩ := hP
    exact hx (by simpa using mem_leftAnnihilator_singleton.mp h)
  obtain ⟨I, ⟨c, hc, rfl⟩, hmax⟩ := hwf.has_min A hA
  refine ⟨c, hc, fun a ha => ?_⟩
  have hca : c * a ∉ P := by
    intro h
    rcases (maxAnn_isCP hsc hP).mem_or_mem h with hcP | haP
    · exact hc hcP
    · exact ha haP
  have hle₁ : ann c ≤ ann (c * a) := by
    intro z hz
    apply mem_leftAnnihilator_singleton.mpr
    have hz' : c * z.unop = 0 := by
      have := congrArg MulOpposite.unop (mem_leftAnnihilator_singleton.mp hz)
      simpa using this
    have hresult : (c * a) * z.unop = 0 := by
      have := hsc c z.unop hz' a
      simpa [mul_assoc] using this
    apply MulOpposite.unop_injective
    simpa using hresult
  have hle₂ : ann a ≤ ann (c * a) := by
    intro z hz
    apply mem_leftAnnihilator_singleton.mpr
    have hz' : a * z.unop = 0 := by
      have := congrArg MulOpposite.unop (mem_leftAnnihilator_singleton.mp hz)
      simpa using this
    have hresult : (c * a) * z.unop = 0 := by rw [mul_assoc, hz', mul_zero]
    apply MulOpposite.unop_injective
    simpa using hresult
  have hmem : ann (c * a) ∈ A := ⟨c * a, hca, rfl⟩
  have hmax' : ann (c * a) ≤ ann c := by
    by_contra hnot
    exact hmax _ hmem (lt_of_le_not_ge hle₁ hnot)
  exact hle₂.trans hmax'

private theorem finite_maxAnn (haccL : P_89.left R) (haccR : P_89.right R)
    (hsc : P_32 R) :
    Set.Finite {P : Ideal R | MaxAnn P} := by
  classical
  by_contra hn
  let e := Set.Infinite.natEmbedding _ hn
  let P (n : ℕ) : Ideal R := (e n).val
  have hP (n : ℕ) : MaxAnn (P n) := (e n).property
  have hpinj : Function.Injective P := fun i j h => e.injective (Subtype.ext h)
  have hP' := hP
  choose x hx hxP _ using hP'
  choose c hc hsep using fun n => exists_separator haccR hsc (hP n)
  let X (n : ℕ) : Set R := {y | ∃ j, n ≤ j ∧ y = x j}
  let f (n : ℕ) : Set R := {a | ∀ y ∈ X n, a * y = 0}
  obtain ⟨n, hn⟩ := haccL f (fun n => ⟨X n, rfl⟩) (fun n a ha => by
    intro y hy
    apply ha y
    obtain ⟨j, hj, rfl⟩ := hy
    exact ⟨j, le_trans (Nat.le_succ n) hj, rfl⟩)
  have hcn : c n ∈ f (n + 1) := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := hy
    by_cases hji : j = n
    · omega
    · have hpneq : P j ≠ P n := fun heq => by
        apply hji
        exact hpinj heq
      have hnotle : ¬ P j ≤ P n := by
        intro hle
        exact hpneq (maxAnn_antichain (hP j) (hP n) hle)
      obtain ⟨a, ha⟩ := Set.not_subset.mp hnotle
      have haPj : a ∈ P j := ha.1
      have haPn : a ∉ P n := ha.2
      have hRight := hsep n a haPn
      have hxj : MulOpposite.op (x j) ∈
          leftAnnihilator ({MulOpposite.op a} : Set Rᵐᵒᵖ) := by
        apply mem_leftAnnihilator_singleton.mpr
        have hax : a * x j = 0 := mem_leftAnnihilator_singleton.mp (hxP j ▸ haPj)
        have hopen : MulOpposite.op (a * x j) = 0 := congrArg MulOpposite.op hax
        simpa [MulOpposite.op_mul] using hopen
      have := hRight hxj
      have hcj : c n * x j = 0 := by
        have := mem_leftAnnihilator_singleton.mp this
        have := congrArg MulOpposite.unop this
        simpa using this
      exact hcj
  have hnotcn : c n ∉ f n := by
    intro h
    have : c n * x n = 0 := h (x n) ⟨n, le_rfl, rfl⟩
    exact hc n (hxP n ▸ mem_leftAnnihilator_singleton.mpr this)
  exact hnotcn (hn hcn)

@[dart_ring_theorem]
theorem T_101807 : P_89.left R ∧ P_89.right R ∧ P_32 R ∧ P_83.right R → P_81.left R := by
  rintro ⟨h89L, h89R, hsc, hco⟩
  exact p81_left_of_finite_maxAnn (finite_maxAnn h89L h89R hsc) hsc
    (wellFoundedGT_leftAnnihilatorPoset h89L) hco

/-- The opposite-ring form of `T_101807`. -/
theorem T_101807_right :
    P_89.right R ∧ P_89.left R ∧ P_32 R ∧ P_83.left R → P_81.right R :=
  fun ⟨h89R, h89L, hsc, hco⟩ => T_101807 (R := Rᵐᵒᵖ)
    ⟨(RingProperty.right_iff_left_op R).mp h89R,
      (RingProperty.left_iff_right_op R).mp h89L,
      P_32.symmetric hsc, (RingProperty.left_iff_right_op R).mp hco⟩

end DartLean
