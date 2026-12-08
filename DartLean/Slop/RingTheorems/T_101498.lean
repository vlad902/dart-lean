module

public import DartLean.Slop.RingTheorems.T_101497.PureEntries
public import DartLean.Slop.RingTheorems.T_120
public import DartLean.Slop.Distributive.OreDomainDistributive

@[expose] public section

/-! # A chain condition gives right seriality in left serial right IN rings

The descending chain condition on left annihilators guarantees a least annihilator
among the pure entries of the intersection. By annihilator duality this condition is
equivalent to ACC on right annihilators. No published source is known. -/

namespace DartLean

open MulOpposite NoethSerial SerialIN

universe u

variable {R : Type u} [Ring R]

namespace SerialIN

/-- DCC on left annihilators gives attainment on one pure entry. -/
theorem attain_of_dcc {ι : Type*} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) {i : ι} (hcu : CU (e i))
    {a b : R} (ha : e i * a = a) (hd : P_90.left R) :
    ∃ p, Pure e p ∧ op p ∈ overlap a b ∧ ann p = overlapAnn a b := by
  classical
  let S : Set R := {p | Pure e p ∧ op p ∈ overlap a b}
  have hS : S.Nonempty := ⟨0, ⟨i, zero_mul _⟩, by simp⟩
  have hwf : WellFounded (fun p q : R => p ∈ S ∧ q ∈ S ∧ ann p < ann q) := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun ⟨f, hf⟩ => ?_⟩
    obtain ⟨n, hn⟩ := (T_120.dccLann_iff.mp hd) (fun n => ann (f n))
      (fun n => ⟨{f n}, rfl⟩) (fun n => (hf n).2.2.le)
    exact (hf n).2.2.not_ge hn
  obtain ⟨p, hp, hmin⟩ := hwf.has_min S hS
  have hle (q : R) (hq : q ∈ S) : ann p ≤ ann q :=
    (ann_cmp (he.idem i) hcu (row_of_mem_rightSpan ha hp.2.1)
      (row_of_mem_rightSpan ha hq.2.1)).elim id fun h =>
        (not_lt_iff_le_imp_ge.mp (fun hlt => hmin q hq ⟨hq, hp, hlt⟩)) h
  refine ⟨p, hp.1, hp.2, le_antisymm ?_ (overlapAnn_le hp.2)⟩
  rintro r hr _ ⟨x, hx, rfl⟩
  apply annihilates_of_components he.complete
  intro j
  apply mem_leftAnnihilator_singleton.mp (hle _ ?_ hr)
  exact ⟨⟨j, by rw [mul_assoc, (he.idem j).eq]⟩, mul_column_mem (by simpa using hx) _⟩

end SerialIN

/-- A left serial right IN ring with ACC on right annihilators is right serial. -/
@[dart_ring_theorem]
theorem T_101498 :
    P_106.right R ∧ P_77.left R ∧ P_89.right R → P_77.right R := by
  rintro ⟨hIN, hserial, hacc⟩
  apply serial_right_of_attainment hserial hIN
  intro ι _ e he hcu i a b ha _ _ _ _ _
  exact attain_of_dcc he (hcu i) ha (T_120.mp hacc)

/-- The opposite-ring form of T_101498. -/
theorem T_101498_right :
    P_106.left R ∧ P_77.right R ∧ P_89.left R → P_77.left R := by
  rintro ⟨hIN, hserial, hacc⟩
  exact (RingProperty.left_iff_right_op R).mpr
    (T_101498 (R := Rᵐᵒᵖ)
      ⟨(RingProperty.left_iff_right_op R).mp hIN, hserial,
        (RingProperty.left_iff_right_op R).mp hacc⟩)

end DartLean
