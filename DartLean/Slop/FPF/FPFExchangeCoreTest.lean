module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

/-! # Finite tests for the two-sided core of a left ideal -/

namespace DartLean.FPFExchangeOre

universe u

/-- The Artinian condition on a quotient under a left ideal makes membership in its
two-sided core detectable by finitely many right translates. -/
theorem exists_core_test_of_artinian {A : Type u} [Ring A] (H K : Ideal A) [K.IsTwoSided]
    [IsArtinianRing (A ⧸ K)] (hKH : K ≤ H) :
    ∃ (n : ℕ) (r : Fin n → A), ∀ t : A, (∀ i, t * r i ∈ H) → ∀ a : A, t * a ∈ H := by
  classical
  let π := Ideal.Quotient.mk K
  let J := H.map π
  have hJ : J.comap π = H := by
    rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_of_le_left hKH]
  have hmem {x : A} : π x ∈ J ↔ x ∈ H := by change x ∈ J.comap π ↔ _; rw [hJ]
  let L (a : A) : Ideal (A ⧸ K) := Submodule.comap
    (LinearMap.mulRight (A ⧸ K) (π a)) J
  let I (F : Finset A) : Ideal (A ⧸ K) := ⨅ a : F, L a.val
  have hI {F : Finset A} {x : A ⧸ K} : x ∈ I F ↔ ∀ a ∈ F, x * π a ∈ J := by
    simp [I, L, Submodule.mem_iInf, Subtype.forall]
  obtain ⟨_, ⟨F, rfl⟩, hmin⟩ := (wellFounded_lt (α := Ideal (A ⧸ K))).has_min
    (Set.range I) ⟨I ∅, ∅, rfl⟩
  let e := F.equivFin
  refine ⟨F.card, fun i => (e.symm i).val, fun t ht a => hmem.mp ?_⟩
  rw [map_mul]
  have htF : π t ∈ I F := hI.mpr fun b hb => by
    rw [← map_mul]
    exact hmem.mpr (by simpa using ht (e ⟨b, hb⟩))
  have hle : I (insert a F) ≤ I F := fun _ hx =>
    hI.mpr fun b hb => hI.mp hx b (Finset.mem_insert_of_mem hb)
  have heq : I (insert a F) = I F := by
    by_contra hn
    exact hmin _ ⟨insert a F, rfl⟩ (lt_of_le_of_ne hle hn)
  exact hI.mp (heq.symm ▸ htF : π t ∈ I (insert a F)) a (Finset.mem_insert_self _ _)

end DartLean.FPFExchangeOre
