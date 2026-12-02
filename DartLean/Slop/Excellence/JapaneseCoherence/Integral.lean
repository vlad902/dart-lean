module

public import DartLean.Slop.Excellence.JapaneseCoherence.Row
public import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! # Fraction field and integral closure of the quadratic chart -/

namespace DartLean.JapaneseCoherence

open MvPolynomial
open scoped BigOperators

universe u

variable {R : Type u} [CommRing R] [IsDomain R]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable section

section FractionField

variable (a : ι → R) {p : ι}

private theorem fracRange_of_mem {S A F : Type*} [CommRing S] [CommRing A] [IsDomain A]
    [Algebra S A] (B : Subalgebra S A) [Field F] [Algebra A F]
    (hB : Function.Injective (algebraMap B F)) {z : A} (hz : z ∈ B) :
    algebraMap A F z ∈
      (IsFractionRing.lift (K := FractionRing B) (g := algebraMap B F) hB).fieldRange := by
  let b : B := ⟨z, hz⟩
  refine ⟨algebraMap B (FractionRing B) b, ?_⟩
  rw [IsFractionRing.lift_algebraMap]
  rfl

theorem chart_fraction (hp : a p ≠ 0) : IsFractionRing (chartRing a p) (ChartField R p) := by
  classical
  let B := chartRing a p
  let A := Chart R p
  let F := ChartField R p
  have hB : Function.Injective (algebraMap B F) :=
    (IsFractionRing.injective A F).comp Subtype.val_injective
  let g : FractionRing B →+* F := IsFractionRing.lift (A := B) (K := FractionRing B) (L := F) (g := algebraMap B F) hB
  have hmem {z : A} (hz : z ∈ B) : algebraMap A F z ∈ g.fieldRange :=
    fracRange_of_mem B hB hz
  have hc (z : K R) : algebraMap A F (C z) ∈ g.fieldRange := by
    obtain ⟨r, s, _, rfl⟩ := IsFractionRing.div_surjective R z
    have hC (r : R) : algebraMap A F (C (algebraMap R (K R) r)) ∈ g.fieldRange :=
      hmem (B.algebraMap_mem r)
    let c : K R →+* F := (algebraMap A F).comp MvPolynomial.C
    change c (_ / _) ∈ g.fieldRange
    rw [map_div₀ c]
    exact g.fieldRange.div_mem (hC r) (hC s)
  have hy (i : {i // i ≠ p}) : algebraMap A F (y i) ∈ g.fieldRange := by
    have hm := hmem (pair_mem a p p i)
    rw [form_pair_pivot, map_mul] at hm
    have hne' := (map_ne_zero_iff _ (IsFractionRing.injective R (K R))).mpr hp
    have hneC := (map_ne_zero_iff _ (MvPolynomial.C_injective (Vars p) (K R))).mpr hne'
    have hne := (map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr hneC
    simpa only [mul_div_cancel_left₀ _ hne] using
      g.fieldRange.div_mem hm (hc (algebraMap R (K R) (a p)))
  have hX (i : Vars p) : algebraMap A F (X i) ∈ g.fieldRange := by
    rcases i with _ | i
    · exact hmem (h_mem a p)
    rcases i with i | i
    · simpa only [parameter_away] using hmem (parameter_mem a p i)
    · exact hy i
  have hA (z : A) : algebraMap A F z ∈ g.fieldRange := by
    induction z using MvPolynomial.induction_on with
    | C r => exact hc r
    | add f₁ f₂ h₁ h₂ =>
      rw [map_add]
      exact g.fieldRange.add_mem h₁ h₂
    | mul_X f i hf =>
      rw [map_mul]
      exact g.fieldRange.mul_mem hf (hX i)
  let : FaithfulSMul B F := (faithfulSMul_iff_algebraMap_injective B F).mpr hB
  refine IsFractionRing.of_field B F fun z => ?_
  have hz : z ∈ g.fieldRange := by
    obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective A z
    exact g.fieldRange.div_mem (hA x) (hA y)
  obtain ⟨w, hw⟩ := hz
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective B w
  refine ⟨x, y, hw.symm.trans ?_⟩
  have hg (b : B) : g (algebraMap B (FractionRing B) b) = algebraMap B F b :=
    IsFractionRing.lift_algebraMap hB b
  rw [map_div₀ g, hg, hg]

end FractionField

/-- An element lying in every valuation overring of a domain is integral. -/
theorem integral_of_forall_valuation {B F : Type*} [CommRing B] [Field F] [Algebra B F]
    [FaithfulSMul B F] {z : F}
    (hz : ∀ V : ValuationSubring F, (∀ b : B, algebraMap B F b ∈ V) → z ∈ V) :
    IsIntegral B z := by
  let C := (integralClosure B F).toSubring
  have hc : z ∈ C := by
    rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := C), Subring.mem_iInf]
    intro V
    exact hz V.val fun b => V.property (Subalgebra.algebraMap_mem _ b)
  exact hc

omit [Fintype ι] [DecidableEq ι] in
/-- Over a valuation ring, a finite row with a nonzero entry has a nonzero entry dividing all
entries in the valuation ring. -/
theorem exists_pivot [Finite ι] (V : ValuationSubring (K R)) (a : ι → R) {p : ι} (hp : a p ≠ 0) :
    ∃ j, algebraMap R (K R) (a j) ≠ 0 ∧
      ∀ i, algebraMap R (K R) (a i) / algebraMap R (K R) (a j) ∈ V := by
  classical
  let := Fintype.ofFinite ι
  let b := algebraMap R (K R) ∘ a
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (V.valuation ∘ b)
    ⟨p, Finset.mem_univ _⟩
  have hj' (i) : V.valuation (b i) ≤ V.valuation (b j) := hj i (Finset.mem_univ _)
  have hn : b j ≠ 0 := by
    intro he
    have := hj' p
    rw [he, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at this
    exact hp ((IsFractionRing.injective R (K R)) (by simpa [b] using this))
  refine ⟨j, hn, fun i => ?_⟩
  obtain ⟨c, hc⟩ := (V.valuation_le_iff _ _).mp (hj' i)
  change b i / b j ∈ V
  rw [← hc, mul_div_cancel_right₀ _ hn]
  exact c.property

variable (a : ι → R) {p : ι}

/-- The product of the quadratic variable and a relation's linear form is integral over the
chart. For each valuation, use the row entry of greatest value to bound the quadratic variable
and to expand the relation in the elementary pairs. -/
theorem integral_relation (hp : a p ≠ 0) (x : ι → R) (hx : ∑ i, a i * x i = 0) :
    IsIntegral (chartRing a p) (h p * form p (algebraMap R (K R) ∘ x)) := by
  classical
  let B := chartRing a p
  let A := Chart R p
  let F := ChartField R p
  let b : ι → K R := algebraMap R (K R) ∘ a
  let c : ι → K R := algebraMap R (K R) ∘ x
  let f : A →+* F := algebraMap A F
  let k : K R →+* F := f.comp C
  have hinj : Function.Injective f := IsFractionRing.injective A F
  have hk : Function.Injective k := hinj.comp (MvPolynomial.C_injective _ _)
  let g : A →ₐ[B] F := IsScalarTower.toAlgHom B A F
  suffices hi : IsIntegral B (f (h p * form p c)) from
    (isIntegral_algHom_iff g hinj).mp hi
  let : IsFractionRing B F := chart_fraction a hp
  apply integral_of_forall_valuation
  intro V hV
  let W : ValuationSubring (K R) := V.comap k
  obtain ⟨j, hj, hjV⟩ := exists_pivot W a hp
  have hj' : k (b j) ≠ 0 := fun h0 => hj (hk (h0.trans k.map_zero.symm))
  have hcomp (z : A) (hz : z ∈ B) : f z ∈ V := hV ⟨z, hz⟩
  have hdiv (i : ι) : k (b i) / k (b j) ∈ V := by
    simpa only [map_div₀] using (show k (b i / b j) ∈ V from hjV i)
  have hH : f (h p) / k (b j) ∈ V := by
    have hid : (f (h p) / k (b j)) ^ 2 =
        ∑ i, (k (b i) / k (b j)) ^ 2 * f (parameter a p i) := by
      have hh := congrArg f (parameter_identity a hp)
      simp only [map_sum, map_mul, map_pow] at hh
      simp only [div_pow, div_mul_eq_mul_div, ← Finset.sum_div]
      rw [← hh]
      rfl
    have hm : (f (h p) / k (b j)) ^ 2 ∈ V := by
      rw [hid]
      exact V.toSubring.sum_mem fun i _ => V.toSubring.mul_mem (V.toSubring.pow_mem (hdiv i) _)
        (hcomp _ (parameter_mem a p i))
    have hv := (V.valuation_le_one_iff _).mpr hm
    rw [map_pow] at hv
    exact (V.valuation_le_one_iff _).mp ((pow_le_one_iff_of_nonneg
      (zero_le) (by decide : (2 : ℕ) ≠ 0)).mp hv)
  have hrow : ∑ i, b i * c i = 0 := by
    simpa only [b, c, Function.comp_apply, map_sum, map_mul, map_zero] using
      congrArg (algebraMap R (K R)) hx
  have hform : C (b j) * form p c =
      ∑ i, C (c i) * form p (pair b j i) := by
    simp only [form, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum,
      pair_expansion b c hrow j l]
  have hsum : k (b j) * f (form p c) ∈ V := by
    have hid := congrArg f hform
    simp only [map_mul, map_sum] at hid
    change f (C (b j)) * f (form p c) ∈ V
    rw [hid]
    exact V.toSubring.sum_mem fun i _ =>
      V.toSubring.mul_mem (hcomp _ (B.algebraMap_mem (x i))) (hcomp _ (pair_mem a p j i))
  rw [map_mul]
  have hm := V.toSubring.mul_mem hH hsum
  rwa [div_mul_eq_mul_div, mul_comm (k (b j)), ← mul_assoc, mul_div_cancel_right₀ _ hj'] at hm

end
end DartLean.JapaneseCoherence
