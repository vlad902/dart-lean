module

public import DartLean.Slop.RingTheorems.T_101497.PureEntries
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.Distributive.OreDomainDistributive

@[expose] public section

/-! # Essential left socle gives right seriality in left serial right IN rings

The larger of the two left annihilators is the annihilator of the intersection.
The associated principal left ideal is uniserial and has nonzero socle, so an
element mapping nontrivially into that socle detects when a pure entry attains
the intersection annihilator. No published source is known. -/

namespace DartLean

open MulOpposite NoethSerial SerialIN

universe u

variable {R : Type u} [Ring R]

namespace SerialIN

private theorem attain_of_socle_ordered {ι : Type*} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (hcu : ∀ j, CU (e j))
    {a b : R} (hb : Pure e b) (hb0 : b ≠ 0)
    (hann : overlapAnn a b = ann b) (hS : P_101.left R) :
    ∃ p, Pure e p ∧ op p ∈ overlap a b ∧ ann p = overlapAnn a b := by
  obtain ⟨j, hb⟩ := hb
  let B : Ideal R := Ideal.span {b}
  have hB0 : B ≠ ⊥ := fun h => hb0 ((Submodule.mem_bot _).mp (h ▸ (show b ∈ B from Ideal.mem_span_singleton_self b)))
  obtain ⟨A, hA, hAB⟩ :=
    SocleAtom.exists_isAtom_le_of_le_socle (K := Ring.socle R ⊓ B) inf_le_left (hS B hB0)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff A).mp hA.1
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hAB hx).2
  have hr0 : r * b ≠ 0 := hr ▸ hx0
  have hn : r ∉ overlapAnn a b := fun h => hr0 (mem_leftAnnihilator_singleton.mp (show r ∈ ann b by rwa [← hann]))
  obtain ⟨p, hp, hrp⟩ : ∃ p : R, op p ∈ overlap a b ∧ r * p ≠ 0 := by
    by_contra! h
    exact hn (by
      rintro _ ⟨q, hq, rfl⟩
      exact h q.unop (by simpa using hq))
  obtain ⟨k, hk⟩ : ∃ k, r * (p * e k) ≠ 0 := by
    by_contra! h
    exact hrp (annihilates_of_components he.complete h)
  let q := p * e k
  have hq : op q ∈ overlap a b := mul_column_mem hp _
  have hq_pure : Pure e q := ⟨k, by change (p * e k) * e k = _; rw [mul_assoc, (he.idem k).eq]⟩
  refine ⟨q, hq_pure, hq, le_antisymm ?_ (overlapAnn_le hq)⟩
  rw [hann]
  intro t ht
  apply mem_leftAnnihilator_singleton.mpr
  by_contra ht0
  let C : Ideal R := Ideal.span {t * b}
  have hCB : C ≤ B :=
    (Ideal.span_singleton_le_iff_mem B).mpr
      (B.mul_mem_left t (Ideal.mem_span_singleton_self b))
  have hBcol : B ≤ Ideal.span {e j} := (Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.mem_span_singleton'.mpr ⟨b, hb⟩)
  have hAC : A ≤ C := by
    rcases SerialHelpers.chain_of_cu (he.idem j) (hcu j) A C
      ((hAB.trans inf_le_right).trans hBcol) (hCB.trans hBcol) with h | h
    · exact h
    · have hC0 : C ≠ ⊥ :=
        fun heq => ht0 ((Submodule.mem_bot _).mp (heq ▸ (show t * b ∈ C from Ideal.mem_span_singleton_self (t * b))))
      exact (eq_of_le_of_not_lt h (fun hlt => hC0 (hA.2 C hlt))).ge
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (hAC hx)
  have hh : (r - z * t) ∈ ann b := mem_leftAnnihilator_singleton.mpr (by
    rw [sub_mul, hr, mul_assoc, hz, sub_self])
  have hhq := mem_leftAnnihilator_singleton.mp (ann_le_of_mem_rightSpan hq.2 hh)
  rw [sub_mul, mul_assoc, mem_leftAnnihilator_singleton.mp ht, mul_zero, sub_zero] at hhq
  exact hk hhq

end SerialIN

/-- A left serial right IN ring with essential left socle is right serial. -/
@[dart_ring_theorem]
theorem T_101499 :
    P_106.right R ∧ P_77.left R ∧ P_101.left R → P_77.right R := by
  rintro ⟨hIN, hserial, hS⟩
  apply serial_right_of_attainment hserial hIN
  intro ι _ e he hcu i a b ha hb hap hbp ha0 hb0
  rcases ann_cmp (he.idem i) (hcu i) ha hb with h | h
  · exact attain_of_socle_ordered he hcu hbp hb0 (overlapAnn_eq hIN h) hS
  · obtain ⟨p, hp, hmem, hann⟩ :=
      attain_of_socle_ordered he hcu hap ha0 (overlapAnn_eq hIN h) hS
    exact ⟨p, hp, ⟨hmem.2, hmem.1⟩, hann.trans (overlapAnn_comm b a)⟩

/-- The opposite-ring form of T_101499. -/
theorem T_101499_right :
    P_106.left R ∧ P_77.right R ∧ P_101.right R → P_77.left R := by
  rintro ⟨hIN, hserial, hS⟩
  exact (RingProperty.left_iff_right_op R).mpr
    (T_101499 (R := Rᵐᵒᵖ) ⟨(RingProperty.left_iff_right_op R).mp hIN, hserial, hS⟩)

end DartLean
