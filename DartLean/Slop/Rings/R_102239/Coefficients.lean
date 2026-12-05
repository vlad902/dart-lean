module

public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

/-! # The shifted rational-function field for the Björk quotient

Valuation subrings containing the nonnegative tail separate any element of the shifted
tail that is outside the tail. This follows by treating the extra variable as the
indeterminate of a one-variable rational function field.
-/

namespace DartLean.R102239Coeff

open IntermediateField

abbrev Pol := MvPolynomial ℤ ℚ
abbrev K := FractionRing Pol

noncomputable def variableAt (i : ℤ) : K := algebraMap Pol K (MvPolynomial.X i)

def indices : Set ℤ := {i | 0 ≤ i}

noncomputable def tail : IntermediateField ℚ K := IntermediateField.adjoin ℚ (variableAt '' indices)

noncomputable def σAlg : K ≃ₐ[ℚ] K :=
  IsFractionRing.algEquivOfAlgEquiv
    (MvPolynomial.renameEquiv ℚ (Equiv.addRight (1 : ℤ)))

noncomputable def σ : K ≃+* K := σAlg.toRingEquiv

@[simp] theorem σ_variableAt (i : ℤ) : σ (variableAt i) = variableAt (i + 1) := by
  change σAlg (algebraMap Pol K (MvPolynomial.X i)) = _
  rw [σAlg, IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  simp [variableAt]

@[simp] theorem σ_symm_variableAt (i : ℤ) : σ.symm (variableAt i) = variableAt (i - 1) := by
  apply σ.injective
  simp

private theorem variables_independent : AlgebraicIndependent ℚ variableAt :=
  (MvPolynomial.algebraicIndependent_X ℤ ℚ).map'
    (f := IsScalarTower.toAlgHom ℚ Pol K) (IsFractionRing.injective Pol K)

theorem shift_tail {x : K} (hx : x ∈ tail) : σ x ∈ tail := by
  have h : tail.map σAlg ≤ tail := by
    rw [tail, adjoin_map, adjoin_le_iff]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    change σ (variableAt i) ∈ IntermediateField.adjoin ℚ _
    rw [σ_variableAt]
    exact subset_adjoin _ _ ⟨i + 1, by change 0 ≤ i at hi; change 0 ≤ i + 1; omega, rfl⟩
  exact h ⟨x, hx, rfl⟩

theorem zeroVar_mem_tail : variableAt 0 ∈ tail :=
  subset_adjoin _ _ ⟨0, show (0 : ℤ) ≤ 0 from le_rfl, rfl⟩

private theorem minusOne_transcendental : Transcendental tail (variableAt (-1)) :=
  (IntermediateField.transcendental_adjoin_iff (F := ℚ) (E := K) (S := K)).mpr
    (variables_independent.transcendental_adjoin (s := indices) (by change ¬ (0 : ℤ) ≤ -1; omega))

private theorem minusOne_notMem_tail : variableAt (-1) ∉ tail := by
  intro h
  exact minusOne_transcendental (isAlgebraic_algebraMap (⟨_, h⟩ : tail))

theorem zeroVar_not_shift_tail : variableAt 0 ∉ σ '' (tail : Set K) := by
  rintro ⟨x, hx, h⟩
  have he : x = variableAt (-1) := by
    simpa using congrArg σ.symm h
  exact minusOne_notMem_tail (he ▸ hx)

abbrev Place := {W : ValuationSubring K // tail.toSubring ≤ W.toSubring}

private noncomputable def lower : IntermediateField tail K :=
  IntermediateField.adjoin tail {variableAt (-1)}

private theorem shift_symm_mem_lower {x : K} (hx : x ∈ tail) : σ.symm x ∈ lower := by
  have h : tail.map σAlg.symm ≤ lower.restrictScalars ℚ := by
    change (IntermediateField.adjoin ℚ (variableAt '' indices)).map σAlg.symm ≤
      lower.restrictScalars ℚ
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    change σ.symm (variableAt i) ∈ lower
    rw [σ_symm_variableAt]
    by_cases h0 : i = 0
    · subst i
      exact mem_adjoin_simple_self tail (variableAt (-1))
    · have htail : variableAt (i - 1) ∈ tail :=
        subset_adjoin _ _ ⟨i - 1, by change 0 ≤ i at hi; change 0 ≤ i - 1; omega, rfl⟩
      exact lower.algebraMap_mem (⟨_, htail⟩ : tail)
  exact h ⟨x, hx, rfl⟩

private theorem mem_tail_of_integral_of_mem_lower {x : K} (hx : x ∈ lower)
    (hi : IsIntegral tail x) : x ∈ tail := by
  let e : RatFunc tail ≃ₐ[tail] lower :=
    RatFunc.algEquivOfTranscendental (variableAt (-1)) minusOne_transcendental
  let y := e.symm ⟨x, hx⟩
  have hy : IsIntegral tail y := (isIntegral_algHom_iff
    (lower.val.comp e.toAlgHom) (lower.val.injective.comp e.injective)).mp (by simpa [y] using hi)
  by_contra hn
  apply RatFunc.transcendental_of_ne_C y (fun ⟨c, hc⟩ => hn ?_) hy.isAlgebraic
  have he : x = (c : K) := by
    simpa [y, ← RatFunc.algebraMap_eq_C] using congrArg (lower.val.comp e.toAlgHom) hc
  rw [he]
  exact c.property

theorem mem_tail_of_forall_place {d : K} (hd : d ∈ tail)
    (h : ∀ W : Place, σ.symm d ∈ W.val) : σ.symm d ∈ tail := by
  apply mem_tail_of_integral_of_mem_lower (shift_symm_mem_lower hd)
  have hm : σ.symm d ∈ ⨅ W : Place, W.val.toSubring :=
    Subring.mem_iInf.mpr h
  change σ.symm d ∈
    ⨅ W : {W : ValuationSubring K // (tail.toSubring : Set K) ⊆ W.toSubring}, W.val.toSubring at hm
  rw [iInf_valuationSubring_superset (s := (tail.toSubring : Set K)),
    Subring.closure_eq] at hm
  exact hm

end DartLean.R102239Coeff
