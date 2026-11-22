module

public import DartLean.Slop.Valuation.CoeffFiniteSubringDVR
public import DartLean.Slop.Completion.MvPowerSeriesComplete
public import DartLean.Slop.CommutativeAlgebra.CompleteLocalDVR
public import DartLean.Slop.RingTheorems.T_396

@[expose] public section

namespace DartLean

open PowerSeries IsLocalRing

universe u v

/-! # `coeffFiniteSubring F ⊆ K⟦X⟧` is Henselian

For a field extension `K/F`, the ring `R` of power series whose coefficients generate a finite
extension of `F` is a Henselian local ring.  Any finite amount of data in `R` — the coefficients
of a monic `f ∈ R[T]` and an approximate root `a₀` — lies in the image of `E⟦X⟧ → R` for a single
finite intermediate field `F ⊆ E ⊆ K`; `E⟦X⟧` is complete local, hence Henselian, and its Hensel
root maps back into `R`.  (No hypothesis on `K/F` is needed: in particular no residue-field root
has to be adjoined, since `a₀` itself is among the data.)  Used for `RING_000129`. -/

variable {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]

namespace CoeffFiniteHensel

/-- `E⟦X⟧ → R` for a finite intermediate field `E`. -/
noncomputable def ι (E : IntermediateField F K) [FiniteDimensional F E] :
    (↥E)⟦X⟧ →+* ↥(coeffFiniteSubring (K := K) F) :=
  (PowerSeries.map (algebraMap E K)).codRestrict _ fun g =>
    coeffFinite_of_le (E := E) (coeffField_le_iff.mpr fun n => by simp [coeff_map]) inferInstance

theorem coe_ι (E : IntermediateField F K) [FiniteDimensional F E] (g : (↥E)⟦X⟧) :
    ((ι E g : ↥(coeffFiniteSubring (K := K) F)) : K⟦X⟧) = PowerSeries.map (algebraMap E K) g :=
  rfl

theorem ι_injective (E : IntermediateField F K) [FiniteDimensional F E] :
    Function.Injective (ι E) := fun a b h => by
  have h' := congrArg (fun z : ↥(coeffFiniteSubring (K := K) F) => (z : K⟦X⟧)) h
  simp only [coe_ι] at h'
  ext n
  have := congrArg (coeff n) h'
  simpa [coeff_map] using this

theorem constantCoeff_ι (E : IntermediateField F K) [FiniteDimensional F E] (g : (↥E)⟦X⟧) :
    constantCoeff ((ι E g : ↥(coeffFiniteSubring (K := K) F)) : K⟦X⟧) =
      algebraMap E K (constantCoeff g) := by
  rw [coe_ι, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

/-- A nonunit of `R` has vanishing constant term, and conversely. -/
theorem mem_maximalIdeal_iff (r : ↥(coeffFiniteSubring (K := K) F)) :
    r ∈ maximalIdeal ↥(coeffFiniteSubring (K := K) F) ↔ constantCoeff (r : K⟦X⟧) = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  refine ⟨constantCoeff_coeffFiniteSubring_eq_zero_of_not_isUnit, fun h hu => ?_⟩
  have hu' : IsUnit (r : K⟦X⟧) := hu.map (coeffFiniteSubring (K := K) F).subtype
  rw [PowerSeries.isUnit_iff_constantCoeff, h] at hu'
  exact not_isUnit_zero hu'

/-- Every finite set of elements of `R` lies in the image of some `ι E`. -/
theorem exists_field (S : Finset ↥(coeffFiniteSubring (K := K) F)) :
    ∃ E : IntermediateField F K, ∃ _ : FiniteDimensional F E,
      ∀ s ∈ S, s ∈ Set.range (ι E) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp⟩
  | insert a S _ ih =>
    obtain ⟨E, hE, hS⟩ := ih
    have ha : FiniteDimensional F (coeffField F (a : K⟦X⟧)) := a.property
    let E' := E ⊔ coeffField F (a : K⟦X⟧)
    have hE' : FiniteDimensional F E' := IntermediateField.finiteDimensional_sup _ _
    have hlift : ∀ s : ↥(coeffFiniteSubring (K := K) F), coeffField F (s : K⟦X⟧) ≤ E' →
        s ∈ Set.range (ι E') := fun s hs => by
      refine ⟨PowerSeries.mk fun n => ⟨coeff n (s : K⟦X⟧),
        coeffField_le_iff.mp hs n⟩, Subtype.ext ?_⟩
      ext n
      simp [coe_ι, coeff_map]
    refine ⟨E', hE', fun s hs => ?_⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hlift _ le_sup_right
    · obtain ⟨g, rfl⟩ := hS s hs
      refine hlift _ (coeffField_le_iff.mpr fun n => ?_)
      rw [coe_ι, coeff_map]
      exact (le_sup_left : E ≤ E') (coeff n g).property

/-- `E⟦X⟧` is Henselian. -/
theorem henselian_powerSeries (E : Type v) [Field E] : HenselianLocalRing E⟦X⟧ := by
  have : IsAdicComplete (maximalIdeal E) E := by
    rw [maximalIdeal_eq_bot]; infer_instance
  have : IsAdicComplete (maximalIdeal E⟦X⟧) E⟦X⟧ := isAdicComplete_maximalIdeal_powerSeries E
  obtain ⟨_, h⟩ := T_396 (P_143_of_isAdicComplete E⟦X⟧)
  exact h

end CoeffFiniteHensel

open CoeffFiniteHensel in
/-- **`coeffFiniteSubring F ⊆ K⟦X⟧` is a Henselian local ring.** -/
theorem henselianLocalRing_coeffFiniteSubring :
    HenselianLocalRing ↥(coeffFiniteSubring (K := K) F) where
  is_henselian f hf a₀ h₁ h₂ := by
    classical
    obtain ⟨E, hE, hS⟩ := exists_field (insert a₀ (f.support.image f.coeff))
    have hfl : f ∈ Polynomial.lifts (ι E) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      by_cases hn : n ∈ f.support
      · exact hS _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hn))
      · rw [Polynomial.notMem_support_iff.mp hn]; exact ⟨0, map_zero _⟩
    obtain ⟨fE, hfE⟩ := Polynomial.mem_lifts _ |>.mp hfl
    obtain ⟨aE, haE⟩ := hS a₀ (Finset.mem_insert_self _ _)
    have hmon : fE.Monic := Polynomial.monic_of_injective (ι_injective E) (hfE ▸ hf)
    have hev : ι E (fE.eval aE) = f.eval a₀ := by
      rw [← hfE, ← haE, Polynomial.eval_map_apply]
    have hdev : ι E (fE.derivative.eval aE) = f.derivative.eval a₀ := by
      rw [← hfE, ← haE, Polynomial.derivative_map, Polynomial.eval_map_apply]
    have := henselian_powerSeries (↥E)
    have hm : fE.eval aE ∈ maximalIdeal (↥E)⟦X⟧ := by
      rw [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
        isUnit_iff_ne_zero, not_not]
      have h := (mem_maximalIdeal_iff _).mp h₁
      rw [← hev, constantCoeff_ι] at h
      exact (FaithfulSMul.algebraMap_injective E K) (by rw [h, map_zero])
    have hu : IsUnit (fE.derivative.eval aE) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      intro h0
      have h := (mem_maximalIdeal_iff (f.derivative.eval a₀)).mpr (by
        rw [← hdev, constantCoeff_ι, h0, map_zero])
      exact (mem_maximalIdeal _).mp h h₂
    obtain ⟨b, hb, hba⟩ := HenselianLocalRing.is_henselian fE hmon aE hm hu
    refine ⟨ι E b, ?_, ?_⟩
    · rw [Polynomial.IsRoot, ← hfE, Polynomial.eval_map_apply, hb.eq_zero, map_zero]
    · rw [← haE, ← map_sub, mem_maximalIdeal_iff, constantCoeff_ι]
      have : constantCoeff (b - aE) = 0 := by
        by_contra hne
        exact (mem_maximalIdeal _).mp hba
          (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hne))
      rw [this, map_zero]

end DartLean
