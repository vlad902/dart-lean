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

/-
`K` is a localization, so typeclass search has both the `OreLocalization` ring structure and
the `Field` structure.  They are not definitionally equal under the post-#45954 `AlgEquiv`
API, which now asks for an `SMul` rather than a `commutes'` proof.  Pin the additive and
multiplicative instances to the `Field` ones used by `IntermediateField` (and hence `tail`),
and use the `Algebra` scalar action that `algEquivOfAlgEquiv_algebraMap` is stated with.
-/
noncomputable def σAlg : @AlgEquiv ℚ K K
    (inferInstance : Field K).toAdd (inferInstance : Field K).toAdd
    (inferInstance : Field K).toMul (inferInstance : Field K).toMul
    (inferInstance : Algebra ℚ K).toSMul
    (inferInstance : Algebra ℚ K).toSMul :=
  IsFractionRing.algEquivOfAlgEquiv
    (MvPolynomial.renameEquiv ℚ (Equiv.addRight (1 : ℤ)))

/-- The ring equivalence underlying `σAlg`, with the `Field` instances used by `tail`. -/
noncomputable def σ : K ≃+* K := by
  letI : SMul ℚ K := (inferInstance : Algebra ℚ K).toSMul
  exact σAlg.toRingEquiv

@[simp] theorem σ_variableAt (i : ℤ) : σ (variableAt i) = variableAt (i + 1) := by
  change σAlg (algebraMap Pol K (MvPolynomial.X i)) = _
  rw [show σAlg = IsFractionRing.algEquivOfAlgEquiv
      (MvPolynomial.renameEquiv ℚ (Equiv.addRight (1 : ℤ))) from rfl,
    IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  simp [variableAt]

@[simp] theorem σ_symm_variableAt (i : ℤ) : σ.symm (variableAt i) = variableAt (i - 1) := by
  apply σ.injective
  simp

private theorem variables_independent : AlgebraicIndependent ℚ variableAt :=
  (MvPolynomial.algebraicIndependent_X ℤ ℚ).map'
    (f := IsScalarTower.toAlgHom ℚ Pol K) (IsFractionRing.injective Pol K)

theorem shift_tail {x : K} (hx : x ∈ tail) : σ x ∈ tail := by
  have key : ∀ x, x ∈ tail → σ x ∈ tail := by
    intro x hx
    refine IntermediateField.adjoin_induction (F := ℚ) (s := variableAt '' indices)
      (motive := fun x _ => σ x ∈ tail)
      (mem := ?_) (algebraMap := ?_) (add := ?_) (inv := ?_) (mul := ?_) (x := x) hx
    · rintro x ⟨i, hi, rfl⟩
      rw [σ_variableAt]
      exact subset_adjoin _ _ ⟨i + 1, by change 0 ≤ i at hi; change 0 ≤ i + 1; omega, rfl⟩
    · intro q
      have hq : σ (algebraMap ℚ K q) = algebraMap ℚ K q := by
        let : SMul ℚ K := (inferInstance : Algebra ℚ K).toSMul
        exact σAlg.commutes q
      rw [hq]
      exact IntermediateField.algebraMap_mem _ _
    · intro x y hx hy ihx ihy
      rw [map_add]
      exact IntermediateField.add_mem (S := tail) ihx ihy
    · intro x hx ihx
      rw [map_inv₀]
      exact IntermediateField.inv_mem (S := tail) ihx
    · intro x y hx hy ihx ihy
      rw [map_mul]
      exact IntermediateField.mul_mem (S := tail) ihx ihy
  exact key x hx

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
  have key : ∀ x, x ∈ tail → σ.symm x ∈ lower := by
    intro x hx
    refine IntermediateField.adjoin_induction (F := ℚ) (s := variableAt '' indices)
      (motive := fun x _ => σ.symm x ∈ lower)
      (mem := ?_) (algebraMap := ?_) (add := ?_) (inv := ?_) (mul := ?_) (x := x) hx
    · rintro x ⟨i, hi, rfl⟩
      rw [σ_symm_variableAt]
      by_cases h0 : i = 0
      · subst i
        exact mem_adjoin_simple_self tail (variableAt (-1))
      · have htail : variableAt (i - 1) ∈ tail :=
          subset_adjoin _ _ ⟨i - 1, by change 0 ≤ i at hi; change 0 ≤ i - 1; omega, rfl⟩
        exact lower.algebraMap_mem (⟨_, htail⟩ : tail)
    · intro q
      have hq : σ.symm (algebraMap ℚ K q) = algebraMap ℚ K q := by
        let : SMul ℚ K := (inferInstance : Algebra ℚ K).toSMul
        exact (σAlg.symm).commutes q
      rw [hq, IsScalarTower.algebraMap_apply ℚ tail K q]
      exact lower.algebraMap_mem (algebraMap ℚ tail q)
    · intro x y hx hy ihx ihy
      rw [map_add]
      exact IntermediateField.add_mem (S := lower) ihx ihy
    · intro x hx ihx
      rw [map_inv₀]
      exact IntermediateField.inv_mem (S := lower) ihx
    · intro x y hx hy ihx ihy
      rw [map_mul]
      exact IntermediateField.mul_mem (S := lower) ihx ihy
  exact key x hx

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
