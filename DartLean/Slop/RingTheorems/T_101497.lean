module

public import DartLean.Slop.RingTheorems.T_101497.PureEntries
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Divisibility.LeftOrePrincipalRight

@[expose] public section

/-! # Right coherence gives right seriality in left serial right IN rings

Coherence makes the intersection of two principal right ideals finitely generated.
A pure component of a generator with minimal left annihilator detects the entire
intersection. The shared pure-entry comparison then gives right seriality.
No published source is known. -/

namespace DartLean

open MulOpposite NoethSerial SerialIN

universe u

variable {R : Type u} [Ring R]

namespace SerialIN

/-- A finitely generated right overlap attains its left annihilator on one pure entry. -/
theorem attain_of_fg {ι : Type*} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) {i : ι} (hcu : CU (e i))
    {a b : R} (ha : e i * a = a) (hfg : (overlap a b).FG) :
    ∃ p, Pure e p ∧ op p ∈ overlap a b ∧ ann p = overlapAnn a b := by
  classical
  obtain ⟨s, hs⟩ := hfg
  let entry (k : Option (s × ι)) : R :=
    match k with
    | none => 0
    | some (x, j) => x.val.unop * e j
  have hpure (k) : Pure e (entry k) := by
    rcases k with _ | ⟨x, j⟩
    · exact ⟨i, zero_mul _⟩
    · exact ⟨j, by change (x.val.unop * e j) * e j = _; rw [mul_assoc, (he.idem j).eq]⟩
  have hmem (k) : op (entry k) ∈ overlap a b := by
    rcases k with _ | ⟨x, j⟩
    · simp [entry]
    · have hx : x.val ∈ overlap a b := hs ▸ Submodule.subset_span x.property
      exact mul_column_mem (show op x.val.unop ∈ overlap a b from by simpa using hx) _
  obtain ⟨k, _, hmin⟩ :=
    (Finset.univ : Finset (Option (s × ι))).exists_minimalFor (fun k => ann (entry k))
      ⟨none, Finset.mem_univ _⟩
  have hle (l) : ann (entry k) ≤ ann (entry l) :=
    (ann_cmp (he.idem i) hcu (row_of_mem_rightSpan ha (hmem k).1)
      (row_of_mem_rightSpan ha (hmem l).1)).elim id (hmin (Finset.mem_univ l))
  refine ⟨entry k, hpure k, hmem k, le_antisymm ?_ (overlapAnn_le (hmem k))⟩
  rintro r hr _ ⟨x, hx, rfl⟩
  have hgen (y : Rᵐᵒᵖ) (hy : y ∈ s) : r * y.unop = 0 :=
    annihilates_of_components he.complete fun j =>
      mem_leftAnnihilator_singleton.mp (hle (some (⟨y, hy⟩, j)) hr)
  have hker : overlap a b ≤ leftAnnihilator {op r} := by
    rw [← hs]
    apply Submodule.span_le.mpr
    intro y hy
    exact mem_leftAnnihilator_singleton.mpr (unop_injective (hgen y hy))
  exact congrArg unop (mem_leftAnnihilator_singleton.mp (hker hx))

end SerialIN

/-- A right coherent left serial right Ikeda–Nakayama ring is right serial. -/
@[dart_ring_theorem]
theorem T_101497 :
    P_106.right R ∧ P_77.left R ∧ P_87.right R → P_77.right R := by
  rintro ⟨hIN, hserial, hcoh⟩
  let : TauCeti.IsCoherentRing Rᵐᵒᵖ := (P_87_iff _).mpr hcoh
  apply serial_right_of_attainment hserial hIN
  intro ι _ e he hcu i a b ha _ _ _ _ _
  apply attain_of_fg he (hcu i) ha
  let : Module.IsCoherent Rᵐᵒᵖ (DartLean.LeftOrePRI.rs a) :=
    Module.IsCoherent.of_fg_submodule (Submodule.fg_span_singleton _)
  let : Module.IsCoherent Rᵐᵒᵖ (DartLean.LeftOrePRI.rs b) :=
    Module.IsCoherent.of_fg_submodule (Submodule.fg_span_singleton _)
  exact (Submodule.isCoherent_iff_fg).mp inferInstance

/-- The opposite-ring form of T_101497. -/
theorem T_101497_right :
    P_106.left R ∧ P_77.right R ∧ P_87.left R → P_77.left R := by
  rintro ⟨hIN, hserial, hcoh⟩
  exact (RingProperty.left_iff_right_op R).mpr
    (T_101497 (R := Rᵐᵒᵖ)
      ⟨(RingProperty.left_iff_right_op R).mp hIN, hserial,
        (RingProperty.left_iff_right_op R).mp hcoh⟩)

end DartLean
