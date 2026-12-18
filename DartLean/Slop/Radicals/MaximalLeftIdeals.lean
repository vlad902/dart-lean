module

public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.RingTheory.Ideal.Span

/-! # Finite covers of maximal left ideals

The basic opens given by noncontainment of an element cover the maximal left ideals over a
left ideal precisely when adjoining those elements generates the unit ideal. Compactness of the
unit ideal then gives a finite subcover (`exists_finset_cover_maximal`).
-/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- A cover of the maximal left ideals above `C` by noncontainment of elements has a
finite subcover. An extra index accounts for the ideal `C` in the compactness argument. -/
theorem exists_finset_cover_maximal {ι : Type*} (C : Ideal R) (u : ι → R)
    (h : ∀ N : {M : Ideal R // M.IsMaximal}, C ≤ N.val → ∃ i, u i ∉ N.val) :
    ∃ F : Finset ι, ∀ N : {M : Ideal R // M.IsMaximal}, C ≤ N.val → ∃ i ∈ F, u i ∉ N.val := by
  classical
  let I : Option ι → Ideal R
    | none => C
    | some i => Ideal.span {u i}
  have htop : (⨆ i, I i) = ⊤ := by
    by_contra hproper
    obtain ⟨N, hN, hle⟩ := Ideal.exists_le_maximal _ hproper
    obtain ⟨i, hi⟩ := h ⟨N, hN⟩ ((le_iSup I none).trans hle)
    exact hi (hle (le_iSup I (some i) (Ideal.subset_span (Set.mem_singleton _))))
  obtain ⟨G, hG⟩ := Ideal.isCompactElement_top.exists_finset_of_le_iSup I htop.ge
  have hinj (a a' : Option ι) (b : ι) (hb : b ∈ id a) (hb' : b ∈ id a') : a = a' :=
    hb.trans hb'.symm
  refine ⟨G.filterMap id hinj, fun N hCN => ?_⟩
  by_contra! hnone
  apply N.property.ne_top
  apply top_le_iff.mp
  apply hG.trans
  refine iSup_le fun i => iSup_le fun hi => ?_
  cases i with
  | none => exact hCN
  | some i =>
    apply Ideal.span_le.mpr
    rw [Set.singleton_subset_iff]
    exact hnone i ((Finset.mem_filterMap id).mpr ⟨some i, hi, rfl⟩)

end DartLean
