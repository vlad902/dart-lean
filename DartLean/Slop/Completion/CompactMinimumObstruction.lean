module

public import DartLean.Slop.Completion.LinearCompact
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

/-! # Least ideals meeting a coset in a linearly compact module

For a chain of two-sided ideals, the nonempty intersections with a fixed coset
form a directed family of cosets. Linear compactness makes the intersection of
the whole family meet the original coset.
-/

namespace DartLean.CompactChainOre

open MulOpposite

theorem exists_least_obstruction {Q : Type*} [Ring Q] (V : Ideal Qᵐᵒᵖ)
    (hV : IsLinearlyCompact Qᵐᵒᵖ V) (J : TwoSidedIdeal Q)
    (hJ : ∀ x : V, x.val.unop ∈ J)
    (hchain : ∀ A B : TwoSidedIdeal Q, A ≤ B ∨ B ≤ A)
    (f : V →ₗ[Qᵐᵒᵖ] V) (z : V) :
    ∃ A : TwoSidedIdeal Q, A ≤ J ∧ (∃ p : V, (z - f p : V).val.unop ∈ A) ∧
      ∀ B : TwoSidedIdeal Q, B ≤ J → (∃ p : V, (z - f p : V).val.unop ∈ B) → A ≤ B := by
  classical
  let S := {B : TwoSidedIdeal Q // B ≤ J ∧ ∃ p : V, (z - f p : V).val.unop ∈ B}
  let j : S := ⟨J, le_rfl, 0, hJ _⟩
  choose p hp using fun b : S => b.property.2
  let c (b : S) : V := z - f (p b)
  let D (b : S) : Submodule Qᵐᵒᵖ V :=
    Submodule.comap (Submodule.subtype (V : Submodule Qᵐᵒᵖ Qᵐᵒᵖ)) b.val.op.asIdeal
  let N (b : S) : Submodule Qᵐᵒᵖ V := LinearMap.range f ⊓ D b
  have memD (b : S) (x : V) : x ∈ D b ↔ x.val.unop ∈ b.val := by
    change (x : Qᵐᵒᵖ) ∈ b.val.op ↔ _
    exact TwoSidedIdeal.mem_op_iff
  have hD (b : S) : c b ∈ D b := (memD b _).mpr (hp b)
  have hsub {a b : S} (hab : a.val ≤ b.val) : c a - c b ∈ N b ∧ N a ≤ N b := by
    have hmono : D a ≤ D b := fun x hx => (memD b x).mpr (hab ((memD a x).mp hx))
    refine ⟨⟨?_, (D b).sub_mem (hmono (hD a)) (hD b)⟩, inf_le_inf_left _ hmono⟩
    refine ⟨p b - p a, ?_⟩
    simp only [c, map_sub]
    abel
  obtain ⟨x, hx⟩ := hV.of_directed N c fun a b => by
    rcases hchain a.val b.val with hab | hba
    · exact ⟨a, hsub le_rfl, hsub hab⟩
    · exact ⟨b, hsub hba, hsub le_rfl⟩
  let A : TwoSidedIdeal Q := ⨅ b : S, b.val
  refine ⟨A, iInf_le _ j, ?_, fun B hB h => iInf_le _ (⟨B, hB, h⟩ : S)⟩
  obtain ⟨y, hy⟩ := (hx j).1
  refine ⟨p j - y, ?_⟩
  have he : z - f (p j - y) = x := by
    rw [map_sub, hy]
    dsimp [c]
    abel
  change (z - f (p j - y) : V).val.unop ∈ ⨅ b : S, b.val
  rw [he, TwoSidedIdeal.mem_iInf]
  intro b
  apply (memD b x).mp
  convert (D b).add_mem (hx b).2 (hD b) using 1
  abel

/-- The supremum of the two-sided ideals properly contained in `A`. -/
def lowerIdeal {Q : Type*} [Ring Q] (A : TwoSidedIdeal Q) : TwoSidedIdeal Q :=
  sSup {B | B < A}

theorem lowerIdeal_le {Q : Type*} [Ring Q] (A : TwoSidedIdeal Q) : lowerIdeal A ≤ A :=
  sSup_le fun _ h => le_of_lt h

theorem mem_lowerIdeal_iff {Q : Type*} [Ring Q]
    (hchain : ∀ A B : TwoSidedIdeal Q, A ≤ B ∨ B ≤ A) {A : TwoSidedIdeal Q}
    (hA : A ≠ ⊥) {x : Q} : x ∈ lowerIdeal A ↔ ∃ B : TwoSidedIdeal Q, B < A ∧ x ∈ B := by
  have hbot : (⊥ : TwoSidedIdeal Q) < A := bot_lt_iff_ne_bot.mpr hA
  let U := TwoSidedIdeal.mk' {y : Q | ∃ B : TwoSidedIdeal Q, B < A ∧ y ∈ B}
    ⟨⊥, hbot, TwoSidedIdeal.zero_mem _⟩
    (by
      rintro y z ⟨B, hB, hy⟩ ⟨C, hC, hz⟩
      rcases hchain B C with h | h
      · exact ⟨C, hC, C.add_mem (h hy) hz⟩
      · exact ⟨B, hB, B.add_mem hy (h hz)⟩)
    (by
      rintro y ⟨B, hB, hy⟩
      exact ⟨B, hB, B.neg_mem hy⟩)
    (by
      rintro r y ⟨B, hB, hy⟩
      exact ⟨B, hB, B.mul_mem_left _ _ hy⟩)
    (by
      rintro r y ⟨B, hB, hy⟩
      exact ⟨B, hB, B.mul_mem_right _ _ hy⟩)
  have memU (y : Q) : y ∈ U ↔ ∃ B : TwoSidedIdeal Q, B < A ∧ y ∈ B :=
    TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  have hU : lowerIdeal A ≤ U :=
    sSup_le fun B hB y hy => (memU y).mpr ⟨B, hB, hy⟩
  refine ⟨fun hx => (memU x).mp (hU hx), ?_⟩
  rintro ⟨B, hB, hx⟩
  exact (le_sSup (s := {C | C < A}) hB) hx

end DartLean.CompactChainOre
