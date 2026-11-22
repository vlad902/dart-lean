module

public import Mathlib.LinearAlgebra.Basis.Basic

@[expose] public section

/-! # Unitriangular families are bases

Let `b : Basis W R M` and let `r` be a strict order on `W`. A family `p : ι → M` is
**unitriangular** with respect to a map `lw : ι → W` ("leading word") if the `lw i`-coordinate of
`p i` is `1` and every other coordinate `w` of `p i` that is nonzero satisfies `r w (lw i)`.

* `linearIndependent_of_unitriangular`: if `lw` is injective, `p` is linearly independent
  (look at an `r`-maximal leading word in the support of a relation).
* `span_eq_top_of_unitriangular`: if `lw` is surjective and `r` well-founded, `p` spans
  (well-founded induction).
* `basisOfUnitriangular`: the resulting basis, with `basisOfUnitriangular_apply`.
-/

namespace DartLean

open Function

variable {R M W ι : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- A finite nonempty set has an `R`-maximal element for a strict order `R`. -/
theorem Finset.exists_rel_maximal {α : Type*} (rel : α → α → Prop)
    (htrans : ∀ a b c, rel a b → rel b c → rel a c) (hirr : ∀ a, ¬ rel a a) (s : Finset α)
    (hs : s.Nonempty) : ∃ m ∈ s, ∀ j ∈ s, ¬ rel m j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs (by simp)
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, by simp, fun j hj => by
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hj
        subst hj; exact hirr _⟩
    · obtain ⟨m, hm, hmax⟩ := ih hne
      by_cases hma : rel m a
      · refine ⟨a, by simp, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hirr _
        · exact fun haj => hmax j hj (htrans _ _ _ hma haj)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hma
        · exact hmax j hj

variable (b : Module.Basis W R M) (r : W → W → Prop) (p : ι → M) (lw : ι → W)

theorem linearIndependent_of_unitriangular (htrans : ∀ a b c, r a b → r b c → r a c)
    (hirr : ∀ a, ¬ r a a) (hinj : Injective lw) (h1 : ∀ i, b.repr (p i) (lw i) = 1)
    (h2 : ∀ i w, b.repr (p i) w ≠ 0 → w ≠ lw i → r w (lw i)) : LinearIndependent R p := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  by_contra hne
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_rel_maximal (fun i j => r (lw i) (lw j))
    (fun _ _ _ h h' => htrans _ _ _ h h') (fun _ => hirr _) l.support hs
  have := congrArg (fun x => b.repr x (lw i₀)) hl
  simp only [Finsupp.linearCombination_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  rw [map_finsuppSum, Finsupp.sum_apply] at this
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at this
  rw [Finsupp.sum, Finset.sum_eq_single i₀] at this
  · rw [h1, mul_one] at this
    exact (Finsupp.mem_support_iff.1 hi₀) this
  · intro j hj hji
    by_contra hne'
    have hc : b.repr (p j) (lw i₀) ≠ 0 := right_ne_zero_of_mul hne'
    exact hmax j hj (h2 j (lw i₀) hc fun h => hji (hinj h).symm)
  · intro h; exact absurd hi₀ h

theorem span_eq_top_of_unitriangular (hwf : WellFounded r) (hsurj : Surjective lw)
    (h1 : ∀ i, b.repr (p i) (lw i) = 1)
    (h2 : ∀ i w, b.repr (p i) w ≠ 0 → w ≠ lw i → r w (lw i)) :
    ⊤ ≤ Submodule.span R (Set.range p) := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton M := Module.subsingleton R M
    intro x _
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _
  suffices H : ∀ w, b w ∈ Submodule.span R (Set.range p) by
    rw [← b.span_eq]
    exact Submodule.span_le.2 (by rintro _ ⟨w, rfl⟩; exact H w)
  intro w
  induction w using hwf.induction with
  | _ w ih =>
    obtain ⟨i, rfl⟩ := hsurj w
    have hsum := b.linearCombination_repr (p i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
    have hmem : lw i ∈ (b.repr (p i)).support := by
      rw [Finsupp.mem_support_iff, h1]; exact one_ne_zero
    rw [← Finset.add_sum_erase _ _ hmem, h1, one_smul] at hsum
    have : b (lw i) = p i - ∑ x ∈ (b.repr (p i)).support.erase (lw i), b.repr (p i) x • b x := by
      exact eq_sub_of_add_eq hsum
    rw [this]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨i, rfl⟩) (Submodule.sum_mem _ fun x hx => ?_)
    obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
    exact Submodule.smul_mem _ _ (ih x (h2 i x (Finsupp.mem_support_iff.1 hx2) hx1))

/-- The basis given by a unitriangular family whose leading-word map is a bijection. -/
noncomputable def basisOfUnitriangular (htrans : ∀ a b c, r a b → r b c → r a c)
    (hwf : WellFounded r) (hbij : Bijective lw) (h1 : ∀ i, b.repr (p i) (lw i) = 1)
    (h2 : ∀ i w, b.repr (p i) w ≠ 0 → w ≠ lw i → r w (lw i)) : Module.Basis ι R M :=
  Module.Basis.mk
    (linearIndependent_of_unitriangular b r p lw htrans (fun a => hwf.irrefl.irrefl a) hbij.1 h1 h2)
    (span_eq_top_of_unitriangular b r p lw hwf hbij.2 h1 h2)

@[simp] theorem basisOfUnitriangular_apply (htrans : ∀ a b c, r a b → r b c → r a c)
    (hwf : WellFounded r) (hbij : Bijective lw) (h1 : ∀ i, b.repr (p i) (lw i) = 1)
    (h2 : ∀ i w, b.repr (p i) w ≠ 0 → w ≠ lw i → r w (lw i)) (i : ι) :
    basisOfUnitriangular b r p lw htrans hwf hbij h1 h2 i = p i :=
  Module.Basis.mk_apply _ _ _

end DartLean
