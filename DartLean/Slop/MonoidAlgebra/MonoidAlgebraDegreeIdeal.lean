module

public import DartLean.Slop.RingProperties.P_178.MetaRefutations

@[expose] public section

namespace DartLean

/-! # Degree ideals of a graded monoid algebra

Let `deg : G → ℕ` be additive on a monoid `G` (`deg (a * b) = deg a + deg b`).  The elements of
`k[G]` supported on `{g | n ≤ deg g}` form a two-sided ideal `degIdeal deg hdeg n`.  If `deg` is
unbounded these ideals are all nonzero and meet in `0`, so `k[G]` is not subdirectly irreducible
(`not_P_178_of_degree`). -/

namespace MonoidAlgebraDegreeIdeal

open MonoidAlgebra

variable {k G : Type*} [Ring k] [Monoid G]

/-- The two-sided ideal of elements supported in degree `≥ n`. -/
noncomputable def degIdeal (deg : G → ℕ) (hdeg : ∀ a b, deg (a * b) = deg a + deg b) (n : ℕ) :
    TwoSidedIdeal (MonoidAlgebra k G) := by
  classical
  exact TwoSidedIdeal.mk' {f | ∀ g ∈ f.coeff.support, n ≤ deg g}
    (by simp)
    (fun {x y} hx hy g hg => by
      rw [coeff_add] at hg
      rcases Finset.mem_union.mp (Finsupp.support_add hg) with h | h
      exacts [hx g h, hy g h])
    (fun {x} hx g hg => by
      rw [coeff_neg, Finsupp.support_neg] at hg
      exact hx g hg)
    (fun {x y} hy g hg => by
      obtain ⟨u, -, v, hv, rfl⟩ := Finset.mem_mul.mp (support_coeff_mul_subset _ _ hg)
      rw [hdeg]; have := hy v hv; omega)
    (fun {x y} hx g hg => by
      obtain ⟨u, hu, v, -, rfl⟩ := Finset.mem_mul.mp (support_coeff_mul_subset _ _ hg)
      rw [hdeg]; have := hx u hu; omega)

theorem mem_degIdeal {deg : G → ℕ} {hdeg : ∀ a b, deg (a * b) = deg a + deg b} {n : ℕ}
    {f : MonoidAlgebra k G} : f ∈ degIdeal deg hdeg n ↔ ∀ g ∈ f.coeff.support, n ≤ deg g := by
  classical
  simp [degIdeal, TwoSidedIdeal.mem_mk']

theorem single_mem_degIdeal {deg : G → ℕ} {hdeg : ∀ a b, deg (a * b) = deg a + deg b} {n : ℕ}
    {g : G} (hg : n ≤ deg g) (c : k) : single g c ∈ degIdeal deg hdeg n := by
  classical
  rw [mem_degIdeal]
  intro h hh
  rw [coeff_single] at hh
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hh)]
  exact hg

/-- **A monoid algebra with an unbounded additive degree is not subdirectly irreducible.** -/
theorem not_P_178_of_degree [Nontrivial k] (deg : G → ℕ)
    (hdeg : ∀ a b, deg (a * b) = deg a + deg b) (hunb : ∀ n, ∃ g, n ≤ deg g) :
    ¬ P_178 (MonoidAlgebra k G) := by
  classical
  refine SubdirectlyIrreducibleChain.not_P_178 (degIdeal deg hdeg) (fun n h => ?_)
    (fun f hf => ?_)
  · obtain ⟨g, hg⟩ := hunb n
    have hmem := single_mem_degIdeal (hdeg := hdeg) hg (1 : k)
    rw [h, TwoSidedIdeal.mem_bot] at hmem
    exact (single_ne_zero.mpr one_ne_zero) hmem
  · have hs : f.coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h0
      exact hf (coeff_inj.mp (by simpa using h0))
    obtain ⟨g, hg⟩ := hs
    refine ⟨deg g + 1, fun h => ?_⟩
    have := (mem_degIdeal.mp h) g hg
    omega

end MonoidAlgebraDegreeIdeal

end DartLean
