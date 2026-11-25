module

public import DartLean.Slop.CSContinuous.Continuous
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.RingProperties.P_32.Def

@[expose] public section

/-! # Right-annihilator sums in left FPF rings -/

namespace DartLean.FPFQuasiContinuous

open MulOpposite

universe u

variable {R : Type u} [Ring R]

/-- The right annihilators of disjoint left ideals generate the unit two-sided ideal
in a left FPF ring. If a maximal right ideal contains all left multiples of every
right annihilator it contains, the annihilators of a disjoint pair sum to the whole ring. -/
private theorem annSplit_of_stable_annihilators (hFPF : P_79.{u}.left R)
    (hstable : ∀ (P : Ideal R) (M : Ideal Rᵐᵒᵖ), M.IsMaximal →
      leftAnnihilator (op '' (P : Set R)) ≤ M →
        ∀ x ∈ leftAnnihilator (op '' (P : Set R)), ∀ r : Rᵐᵒᵖ, x * r ∈ M) :
    IsAnnSplitRing R := by
  intro P Q hPQ
  let AP : Ideal Rᵐᵒᵖ := leftAnnihilator (op '' (P : Set R))
  let AQ : Ideal Rᵐᵒᵖ := leftAnnihilator (op '' (Q : Set R))
  have htop : AP ⊔ AQ = ⊤ := by
    by_contra hproper
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hproper
    have hfaith (r : R) (hP : ∀ s, r * s ∈ P) (hQ : ∀ s, r * s ∈ Q) : r = 0 :=
      (Submodule.disjoint_def.mp hPQ) r (by simpa using hP 1) (by simpa using hQ 1)
    obtain ⟨n, a, b, c, d, hb, hd, hsum⟩ :=
      FPFRegular.exists_sum_eq_one_of_faithful hFPF P Q hfaith
    have hb' (i : Fin n) : op (b i) ∈ AP :=
      op_mem_leftAnnihilator_op_image.mpr (hb i)
    have hd' (i : Fin n) : op (d i) ∈ AQ :=
      op_mem_leftAnnihilator_op_image.mpr (hd i)
    have hterm (i : Fin n) : op (a i * b i + c i * d i) ∈ M := by
      rw [op_add, op_mul, op_mul]
      exact M.add_mem (hstable P M hM (le_sup_left.trans hle) (op (b i)) (hb' i) (op (a i)))
        (hstable Q M hM (le_sup_right.trans hle) (op (d i)) (hd' i) (op (c i)))
    have hunit : (1 : Rᵐᵒᵖ) ∈ M := by
      rw [← op_one, ← hsum]
      change opAddEquiv (∑ i, (a i * b i + c i * d i)) ∈ M
      rw [map_sum]
      exact M.sum_mem fun i _ => hterm i
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr hunit)
  have hmem : (1 : Rᵐᵒᵖ) ∈ AP ⊔ AQ := htop ▸ Submodule.mem_top
  obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp hmem
  exact ⟨b.unop, c.unop, op_mem_leftAnnihilator_op_image.mp hb,
    op_mem_leftAnnihilator_op_image.mp hc, (congrArg unop hbc).symm⟩

/-- In a left FPF, right quasi-duo ring, the right annihilators of disjoint left ideals
sum to the whole ring. The quasi-duo hypothesis makes each maximal right ideal two-sided. -/
theorem annSplit_of_right_quasiDuo (hFPF : P_79.{u}.left R) (hQD : P_96.right R) :
    IsAnnSplitRing R :=
  annSplit_of_stable_annihilators hFPF fun _ M hM hle x hx r => hQD M hM x (hle hx) r

/-- In a semicommutative left FPF ring, the right annihilators of disjoint left ideals
sum to the whole ring. Semicommutativity makes the right annihilators two-sided. -/
theorem annSplit_of_semicommutative (hFPF : P_79.{u}.left R) (hSC : P_32 R) :
    IsAnnSplitRing R := by
  apply annSplit_of_stable_annihilators hFPF
  intro P M _ hle x hx r
  apply hle
  apply op_mem_leftAnnihilator_op_image.mpr
  intro a ha
  rw [← mul_assoc]
  exact hSC a x.unop (op_mem_leftAnnihilator_op_image.mp hx a ha) r.unop

end DartLean.FPFQuasiContinuous
