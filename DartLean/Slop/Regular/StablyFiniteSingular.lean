module

public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Matrix.SkewMatrixSubsets

@[expose] public section

/-! # Stable finiteness lifts across left singular kernels

If `f : R → S` is a ring homomorphism whose kernel consists of left singular elements and `S` is
stably finite, then so is `R` (`isStablyFiniteRing_of_ker_le_singularIdeal`). For `AB = 1` in
`Mₙ(R)`, the idempotent `1 - BA` has entries in the kernel, so it lies in the left singular ideal
of `Mₙ(R)`, which contains no nonzero idempotent.
-/

namespace DartLean

variable {R : Type*} [Ring R]

/-- A left singular idempotent vanishes. -/
theorem eq_zero_of_isIdempotentElem_of_mem_singularIdeal {e : R}
    (he : IsIdempotentElem e) (heZ : e ∈ singularIdeal R) : e = 0 := by
  by_contra he0
  obtain ⟨r, hr0, hr⟩ := exists_smul_mem_of_isEssentialIn
    (isEssentialIn_top_iff.mpr (mem_singularIdeal.mp heZ))
    (Submodule.mem_top : e ∈ (⊤ : Submodule R R)) he0
  exact hr0 (by
    rw [mem_leftAnnihilator_singleton] at hr
    simpa only [smul_eq_mul, mul_assoc, he.eq] using hr)

/-- Stable finiteness lifts along a ring homomorphism whose kernel is left singular. -/
theorem isStablyFiniteRing_of_ker_le_singularIdeal {S : Type*} [Ring S] [IsStablyFiniteRing S]
    (f : R →+* S) (hf : ∀ x, f x = 0 → x ∈ singularIdeal R) : IsStablyFiniteRing R := by
  refine ⟨fun n => ⟨fun {A B} hAB => ?_⟩⟩
  let F := f.mapMatrix (m := Fin n)
  have hBA : F (1 - B * A) = 0 := by
    rw [map_sub, map_one, map_mul, mul_eq_one_comm.mp (by rw [← map_mul, hAB, map_one] :
      F A * F B = 1), sub_self]
  have hidem : IsIdempotentElem (B * A) := by
    change B * A * (B * A) = B * A
    rw [mul_assoc, ← mul_assoc A, hAB, one_mul]
  exact (sub_eq_zero.mp (eq_zero_of_isIdempotentElem_of_mem_singularIdeal hidem.one_sub
    ((MatrixRows.mem_singularIdeal_iff _).mpr fun i j =>
      hf _ (congrFun (congrFun hBA i) j)))).symm

end DartLean
