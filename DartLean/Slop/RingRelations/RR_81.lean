module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_119.Subsets
public import DartLean.Slop.Rings.R_173.Def

@[expose] public section

namespace DartLean

open EndFinsupp R_119

namespace RR_81

/-- Every rank-one map `v ↦ v j • w` is in the image of the Toeplitz representation: it is
`∑ᵢ wᵢ ρ(Eᵢⱼ)` for the matrix units `Eᵢⱼ = yⁱ(1 - yx)xʲ`. -/
theorem rankOne_mem (j : ℕ) (w : ℕ →₀ ℚ) : rankOne j w ∈ R_119.rep.range := by
  have h : rankOne j w = ∑ i ∈ w.support, w i • R_119.rep (E i j) := by
    refine Finsupp.lhom_ext fun k c => ?_
    rw [rankOne_apply, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, rep_E_single]
    by_cases hk : k = j
    · subst hk
      simp only [Finsupp.single_eq_same, ite_true]
      conv_lhs => rw [← Finsupp.sum_single w]
      rw [Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_comm]
    · simp [hk, Ne.symm hk]
  rw [h]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (AlgHom.mem_range_self _ (E i j)) _

/-- A matrix with finitely many nonzero columns is the sum of its columns. -/
theorem FM_mem {f : Module.End ℚ (ℕ →₀ ℚ)} (hf : f ∈ R_173FM) : f ∈ R_119.rep.range := by
  have h : f = ∑ j ∈ hf.toFinset, rankOne j (f (Finsupp.single j 1)) := by
    refine Finsupp.lhom_ext fun k c => ?_
    rw [LinearMap.sum_apply]
    simp only [rankOne_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single k]
    · simp only [ite_true, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    · intro j _ hjk
      rw [ite_eq_right (Ne.symm hjk), zero_smul]
    · intro hk
      have hk' : f (Finsupp.single k 1) = 0 := by
        by_contra h
        exact hk ((Set.Finite.mem_toFinset hf).mpr h)
      rw [hk', smul_zero]
  rw [h]
  exact Subalgebra.sum_mem _ fun j _ => rankOne_mem j _

theorem le_range : R_173Sub ≤ R_119.rep.range := by
  rintro x ⟨q, hq⟩
  have hx : x = (x - algebraMap ℚ _ q) + algebraMap ℚ _ q := by abel
  rw [hx]
  exact Subalgebra.add_mem _ (FM_mem hq) (Subalgebra.algebraMap_mem _ q)

end RR_81

/-- `RINGRELATION_000081`: `RING_000173` (`ℚ + FM_ω(ℚ)`) `SUBRING_OF` `RING_000119` (the
Toeplitz–Jacobson algebra `ℚ⟨x,y⟩/(xy-1)`). Under the faithful Toeplitz representation
`R_119.rep` (injective by `R_119.NF.rep_injective`) the matrix units `yⁱ(1 - yx)xʲ` go to `E_{ij}`,
so its image contains `ℚ·1 + FM_ω(ℚ)` (`RR_81.le_range`); pull back along `rep`. -/
@[dart_ring_rel]
theorem RR_81 : SubringOf R_173 R_119 :=
  ⟨((AlgEquiv.ofInjective R_119.rep R_119.NF.rep_injective).symm.toAlgHom.comp
      (Subalgebra.inclusion RR_81.le_range)).toRingHom,
    (AlgEquiv.ofInjective R_119.rep R_119.NF.rep_injective).symm.injective.comp
      (Subalgebra.inclusion_injective RR_81.le_range)⟩

end DartLean
