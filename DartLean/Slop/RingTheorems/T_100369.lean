module

public import DartLean.Slop.Localization.OreOfRegularUnits
public import DartLean.Slop.RingProperties.P_81.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100369` — a left Kasch ring is left and right Ore

**Proof.** Every regular `s` is a unit (`isUnit_of_mem_nonZeroDivisors_of_P_81_left`): if
`R s ≠ R`, pick a maximal left ideal `𝔪 ⊇ R s`. Left Kasch embeds the simple module `R/𝔪` into
`R`; the image `t` of `1 + 𝔪` is nonzero and is killed on the left by `𝔪 ∋ s`, so `s t = 0`,
contradicting regularity. So `u s = 1` for some `u`, and a regular element with a one-sided
inverse is a unit. Then `P_94_left_right_of_forall_isUnit` applies.

The statement is exactly the entry (only the embedding `R/𝔪 ↪ R` is used, not minimality of
its image). -/

variable {R : Type u} [Ring R]

/-- In a left Kasch ring every regular element is a unit. -/
theorem isUnit_of_mem_nonZeroDivisors_of_P_81_left (h : P_81.left R) {s : R}
    (hs : s ∈ nonZeroDivisors R) : IsUnit s := by
  by_cases htop : Ideal.span ({s} : Set R) = ⊤
  · have h1 : (1 : R) ∈ Ideal.span ({s} : Set R) := htop ▸ Submodule.mem_top
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp h1
    exact isUnit_of_mul_eq_one_of_mem_nonZeroDivisors hs hu
  · exfalso
    obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal _ htop
    have hsimple : IsSimpleModule R (R ⧸ m) := isSimpleModule_iff_isCoatom.mpr hm.out
    obtain ⟨I, -, ⟨e⟩⟩ := h (R ⧸ m) hsimple
    set t : R := (e (Submodule.Quotient.mk 1) : R) with ht
    have hst : s * t = 0 := by
      have hs0 : s • (Submodule.Quotient.mk 1 : R ⧸ m) = 0 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
          Submodule.Quotient.mk_eq_zero]
        exact hsm (Ideal.subset_span rfl)
      have := congrArg (fun x => (e x : R)) hs0
      simpa [ht] using this
    have ht0 : t = 0 := (mem_nonZeroDivisors_iff.mp hs).1 _ hst
    have : (Submodule.Quotient.mk 1 : R ⧸ m) = 0 := by
      apply e.injective
      rw [map_zero]
      exact Subtype.ext ht0
    rw [Submodule.Quotient.mk_eq_zero] at this
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr this)

@[dart_ring_theorem]
theorem T_100369 : P_81.left R → P_94.left R ∧ P_94.right R := fun h =>
  P_94_left_right_of_forall_isUnit fun _ hs => isUnit_of_mem_nonZeroDivisors_of_P_81_left h hs

end DartLean
