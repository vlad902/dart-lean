module

public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.RingTheorems.T_101806
public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.ChainConditions.PFSymmetry
public import DartLean.Slop.Distributive.DistributiveUniformDimHelpers
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_89.Def

@[expose] public section

universe u

namespace DartLean

open DistributiveUniformDim

variable {R : Type u} [Ring R]

/-! # Right finite uniform dimension and left ACC on annihilators imply left Kasch

For each nonzero element choose a maximal left annihilator containing its annihilator. Such
maximal annihilators are completely prime by semicommutativity. For a finite set of distinct
maximal annihilators, products of elements lying in all but one provide separators. These show
that the corresponding right ideals are independent; right finite uniform dimension therefore
makes the family finite. Prime avoidance and right co-Hopfianity then put every maximal left ideal
inside one of these annihilators. The final Kasch criterion is Nicholson–Yousif, *Quasi-Frobenius
Rings*, Proposition 1.44(3) ⇒ (1); the preceding implication is proved here, and no published
source for it was found.
-/

private theorem finite_maxAnn (h85 : P_85.right R) (hsc : P_32 R) :
    Set.Finite {P : Ideal R | MaxAnn P} := by
  classical
  by_contra hn
  let e := Set.Infinite.natEmbedding _ hn
  let P (n : ℕ) : Ideal R := (e n).val
  have hP (n : ℕ) : MaxAnn (P n) := (e n).property
  have hpinj : Function.Injective P := fun i j h => e.injective (Subtype.ext h)
  have h85op : P_85.left Rᵐᵒᵖ := (RingProperty.right_iff_left_op R).mp h85
  have hP' := hP
  choose x hx hxP hmax using hP'
  let I (n : ℕ) : Submodule Rᵐᵒᵖ Rᵐᵒᵖ :=
    Submodule.span Rᵐᵒᵖ {MulOpposite.op (x n)}
  have hIne (n : ℕ) : I n ≠ ⊥ := by
    intro heq
    have hm : MulOpposite.op (x n) ∈ I n := Submodule.subset_span rfl
    rw [heq] at hm
    rw [Submodule.mem_bot] at hm
    exact hx n (MulOpposite.op_injective hm)
  have hind : iSupIndep I := by
    rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    intro z hzI hzsum
    have hsumLE :
        (⨆ j : {j // j ≠ i}, I j.val) ≤
          Submodule.span Rᵐᵒᵖ {y | ∃ j, j ≠ i ∧ y = MulOpposite.op (x j)} := by
      refine iSup_le fun j => Submodule.span_mono ?_
      rintro _ rfl
      exact ⟨j.val, j.property, rfl⟩
    have hzsum' : z ∈ ⨆ j : {j // j ≠ i}, I j.val := by
      rw [iSup_subtype]
      exact hzsum
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hzI
    obtain ⟨m, coeff, g, hsum⟩ :=
      Submodule.mem_span_set'.mp (hsumLE hzsum')
    choose k hk hkg using fun l : Fin m => (g l).property
    have hnotle (l : Fin m) : ¬ P (k l) ≤ P i := by
      intro hle
      have hneq : P (k l) ≠ P i := fun heq => hk l (hpinj heq)
      exact hneq (maxAnn_antichain (hP (k l)) (hP i) hle)
    choose c hc hci using fun l : Fin m => Set.not_subset.mp (hnotle l)
    let cs := (Finset.univ : Finset (Fin m)).toList.map c
    let d := cs.prod
    have hdi : d ∉ P i := (maxAnn_isCP hsc (hP i)).prod_not_mem cs fun _ h => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
      exact hci l
    have hdj (l : Fin m) : d ∈ P (k l) :=
      (maxAnn_isCP hsc (hP (k l))).prod_mem cs
        ⟨c l, List.mem_map.mpr ⟨l, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩,
          hc l⟩
    have key :
        x i * MulOpposite.unop a =
          ∑ l, x (k l) * MulOpposite.unop (coeff l) := by
      have h := congrArg MulOpposite.unop hsum
      simp only [smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op,
        Finset.unop_sum] at h
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hkg l, MulOpposite.unop_op]
    have hdy : d * (x i * MulOpposite.unop a) = 0 := by
      rw [key, Finset.mul_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← mul_assoc]
      have hdx : d * x (k l) = 0 :=
        mem_leftAnnihilator_singleton.mp (hxP (k l) ▸ hdj l)
      rw [hdx, zero_mul]
    by_cases hy0 : x i * MulOpposite.unop a = 0
    · apply MulOpposite.unop_injective
      simpa [smul_eq_mul] using hy0
    · have hle : P i ≤ leftAnnihilator {x i * MulOpposite.unop a} := by
        intro b hb
        apply mem_leftAnnihilator_singleton.mpr
        rw [← mul_assoc]
        have hbxi : b * x i = 0 :=
          mem_leftAnnihilator_singleton.mp (hxP i ▸ hb)
        rw [hbxi, zero_mul]
      have hmax' := hmax i _ hy0 hle
      have hdnot : d ∉ leftAnnihilator {x i * MulOpposite.unop a} := by
        intro hmem
        have hdPi : d ∈ P i := hmax' hmem
        exact hdi hdPi
      exact (hdnot (mem_leftAnnihilator_singleton.mpr hdy)).elim
  exact h85op ⟨I, hIne, hind⟩

@[dart_ring_theorem]
theorem T_101808 : P_89.left R ∧ P_85.right R ∧ P_32 R ∧ P_83.right R → P_81.left R := by
  rintro ⟨h89L, h85, hsc, hco⟩
  exact p81_left_of_finite_maxAnn (finite_maxAnn h85 hsc) hsc
    (wellFoundedGT_leftAnnihilatorPoset h89L) hco

/-- The opposite-ring form of `T_101808`. -/
  theorem T_101808_right :
    P_89.right R ∧ P_85.left R ∧ P_32 R ∧ P_83.left R → P_81.right R :=
  fun ⟨h89R, h85, hsc, hco⟩ => T_101808 (R := Rᵐᵒᵖ)
    ⟨(RingProperty.right_iff_left_op R).mp h89R,
      (RingProperty.left_iff_right_op R).mp h85,
      P_32.symmetric hsc, (RingProperty.left_iff_right_op R).mp hco⟩

end DartLean
