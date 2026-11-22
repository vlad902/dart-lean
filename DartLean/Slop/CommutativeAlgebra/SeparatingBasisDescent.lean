module

public import DartLean.Slop.Fields.InseparableDiagram

@[expose] public section

universe u

namespace DartLean

open IntermediateField

noncomputable section

/-!
# Stacks [04KM] with the separating transcendence basis kept

`DartLean.exists_finiteDimensional_isPurelyInseparable_formallySmooth`
(`DartLean/Slop/Fields/InseparableDiagram.lean`) produces, for a finitely generated field extension `L / K`, a
*finite* purely inseparable `K' / K` inside `AlgebraicClosure L` with `L ⬝ K'` formally smooth
over `K'`.  For the base-change results of `DartLean/Slop/CommutativeAlgebra/SeparablyGeneratedRegular.lean` the
`Algebra.FormallySmooth` packaging is not enough: one needs the **separating transcendence basis**
itself, because the regularity of `T ⊗[K'] (L ⬝ K')` is proved by writing `L ⬝ K'` as a finite
separable extension of a purely transcendental one.

`exists_finiteDimensional_separatingBasis` is that stronger conclusion: the specialization of
`DartLean.exists_finiteDimensional_le_separatingBasis_of_perfectField` to the relative perfect
closure.
-/

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- **Stacks [04KM], with the separating transcendence basis retained.**

For a finitely generated field extension `L / K` there are, inside `Ω = AlgebraicClosure L`,

* a *finite* subextension `K' / K` (automatically purely inseparable, though that is not recorded
  here), and
* a finite family `v : ι → Ω` which is algebraically independent over `K'`,

such that `K'(v) ⊆ L ⬝ K'` and every element of the compositum `L ⬝ K'` is separable over
`K'(v)`.  In other words `L ⬝ K'` is finite separable over the purely transcendental extension
`K'(v)` of `K'`. -/
@[stacks 04KM "with the separating transcendence basis"]
theorem exists_finiteDimensional_separatingBasis [Algebra.EssFiniteType K L] :
    ∃ (K' : IntermediateField K (AlgebraicClosure L)) (ι : Type u) (_ : Finite ι)
      (v : ι → AlgebraicClosure L),
      FiniteDimensional K ↥K' ∧ AlgebraicIndependent ↥K' v ∧
      ((IntermediateField.adjoin ↥K' (Set.range v) : IntermediateField ↥K' (AlgebraicClosure L)) :
          Set (AlgebraicClosure L)) ⊆ (compositum K' : Set (AlgebraicClosure L)) ∧
      ∀ z ∈ compositum K', IsSeparable ↥(IntermediateField.adjoin ↥K' (Set.range v)) z := by
  have : PerfectField ↥(perfectClosure K (AlgebraicClosure L)) :=
    perfectClosure.perfectField K (AlgebraicClosure L)
  obtain ⟨K', ι, hι, v, -, hK'fin, hAI, hsub, hsep⟩ :=
    exists_finiteDimensional_le_separatingBasis_of_perfectField K L
      (perfectClosure K (AlgebraicClosure L))
  exact ⟨K', ι, hι, v, hK'fin, hAI, hsub, hsep⟩

end

end DartLean
