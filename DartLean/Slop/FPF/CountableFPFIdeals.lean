module

public import DartLean.Slop.FPF.FPFSocleFinite

@[expose] public section

/-! # Independent two-sided ideals in countable FPF rings -/

namespace DartLean.FPFSocle

variable {R : Type*} [Ring R]

/-- In a countable left FPF ring, an independent sequence of two-sided ideals has a zero member.
Otherwise the subsets of the sequence give distinct projections by right multiplication. -/
theorem not_iSupIndep_of_countable [Countable R] (hfpf : P_79.left R) {I : ℕ → Ideal R}
    (hrc : ∀ n, RightClosed (I n)) (hne : ∀ n, I n ≠ ⊥) : ¬ iSupIndep I := by
  intro hind
  choose b hb using exists_proj hfpf hrc hind
  choose x hxI hx0 using fun n => Submodule.exists_mem_ne_zero_of_ne_bot (hne n)
  have hinj : Function.Injective b := by
    have key (E F : Set ℕ) (hEF : b E = b F) : E ⊆ F := by
      intro j hj
      by_contra hjF
      have h1 := (hb E j (x j) (hxI j)).1 hj
      have h2 := (hb F j (x j) (hxI j)).2 hjF
      rw [hEF, h2] at h1
      exact hx0 j h1.symm
    intro E F hEF
    exact (key E F hEF).antisymm (key F E hEF.symm)
  have : Countable (Set ℕ) := hinj.countable
  have hle := Cardinal.mk_le_aleph0 (α := Set ℕ)
  rw [Cardinal.mk_set, Cardinal.mk_nat] at hle
  exact (Cardinal.cantor _).not_ge hle

end DartLean.FPFSocle
