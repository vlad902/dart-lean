module

public import DartLean.Slop.Matrix.MatrixFinTwo
public import DartLean.Slop.FreeField.Interface
public import DartLean.Slop.OreExtension.OrePolynomial

@[expose] public section

namespace DartLean.FreeField

universe u

/-! # Twisted derivations extend to the universal field of fractions

Let `ι : R →+* L` be a universal field of fractions of `R` (`IsUniversalFieldOfFractions`),
`α : R →+* R` honest and `δ` an `α`-derivation of `R`.  Then `α` extends to `α' : L →+* L`
(`IsUniversalFieldOfFractions.exists_extend_of_isHonest`) and `δ` extends to an `α'`-derivation of
`L` (`exists_oreDerivation_extend`).

The map `Δ : R →+* M₂(L)`, `r ↦ !![ι (α r), ι (δ r); 0, ι r]`, is a ring homomorphism (twisted
Leibniz rule) and is full-inverting: after a block permutation, `Δ(A)` is block upper triangular
with diagonal blocks `(A.map α).map ι` and `A.map ι`, both invertible (`deltaMat_fullInverting`).
So `Δ` factors through `L` as `Δ'`.  The elements on which `Δ'` is upper triangular with diagonal
`(α', id)` form a division subring containing `ι R` (`DerivationExtend.good`), hence all of `L`,
and `δ' := Δ' · 0 1` is the required `α'`-derivation.  This is the `M₂`-trick of P. M. Cohn,
*Free Ideal Rings and Localization in General Rings* (2006), Thm 7.5.17.
-/


variable {R : Type u} [Ring R] {L : Type u} [DivisionRing L] {ι : R →+* L}

namespace DerivationExtend

/-- `Δ : R →+* M₂(L)`, `r ↦ !![ι (α r), ι (δ r); 0, ι r]`. -/
def deltaMat (ι : R →+* L) (α : R →+* R) (δ : OreDerivation R α) :
    R →+* Matrix (Fin 2) (Fin 2) L where
  toFun r := !![ι (α r), ι (δ r); 0, ι r]
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    ext i j
    rw [mul_apply_fin_two]
    fin_cases i <;> fin_cases j <;> simp [δ.leibniz]
  map_zero' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' a b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp

theorem deltaMat_apply (ι : R →+* L) (α : R →+* R) (δ : OreDerivation R α) (r : R) :
    deltaMat ι α δ r = !![ι (α r), ι (δ r); 0, ι r] := rfl

theorem deltaMat_fullInverting (h : IsUniversalFieldOfFractions L ι) (α : R →+* R)
    (hα : IsHonest α) (δ : OreDerivation R α) : IsFullInverting (deltaMat ι α δ) := by
  intro n A hA
  rw [← isUnit_map_iff (blockSwap L n)]
  apply isUnit_of_upper_triangular
  · ext a b
    simp [blockSwap_apply, deltaMat_apply]
  · have : blockSwap L n (A.map (deltaMat ι α δ)) 0 0 = (A.map α).map ι := by
      ext a b
      simp [blockSwap_apply, deltaMat_apply]
    rw [this]
    exact h.fullInverting n _ (hα n A hA)
  · have : blockSwap L n (A.map (deltaMat ι α δ)) 1 1 = A.map ι := by
      ext a b
      simp [blockSwap_apply, deltaMat_apply]
    rw [this]
    exact h.fullInverting n A hA

/-- The set where `Δ'` has the expected upper-triangular shape, as a division subring. -/
def good (Δ' : L →+* Matrix (Fin 2) (Fin 2) L) (α' : L →+* L) : Subfield L where
  carrier := {a | Δ' a 1 0 = 0 ∧ Δ' a 0 0 = α' a ∧ Δ' a 1 1 = a}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
    simp only [Set.mem_ofPred_eq, map_add, Matrix.add_apply, ha1, ha2, ha3, hb1, hb2, hb3,
      add_zero, and_self]
  mul_mem' := by
    rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
    simp only [Set.mem_ofPred_eq, map_mul]
    rw [mul_apply_fin_two, mul_apply_fin_two, mul_apply_fin_two]
    simp only [ha1, ha2, ha3, hb1, hb2, hb3, mul_zero, zero_mul, add_zero, zero_add, and_self]
  neg_mem' := by
    rintro a ⟨ha1, ha2, ha3⟩
    simp only [Set.mem_ofPred_eq, map_neg, Matrix.neg_apply, ha1, ha2, ha3, neg_zero, and_self]
  inv_mem' := by
    rintro a ⟨ha1, ha2, ha3⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    have hαa : α' a ≠ 0 := map_ne_zero _ |>.mpr ha
    have e1 : Δ' a⁻¹ * Δ' a = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
    have e2 : Δ' a * Δ' a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    have f10 := congr_fun (congr_fun e1 1) 0
    have f11 := congr_fun (congr_fun e2 1) 1
    have f00 := congr_fun (congr_fun e2 0) 0
    simp only [mul_apply_fin_two, ha1, ha2, ha3, mul_zero, add_zero, zero_mul, zero_add,
      Matrix.one_apply_eq, Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at f10 f11 f00
    have h10 : Δ' a⁻¹ 1 0 = 0 := (mul_eq_zero.mp f10).resolve_right hαa
    rw [h10, mul_zero, add_zero] at f00
    refine ⟨h10, ?_, ?_⟩
    · rw [map_inv₀ α']
      exact (eq_inv_of_mul_eq_one_right f00)
    · exact (eq_inv_of_mul_eq_one_right f11)

end DerivationExtend

open DerivationExtend in
/-- An Ore derivation extends along the universal field of fractions. -/
theorem exists_oreDerivation_extend (h : IsUniversalFieldOfFractions L ι) (α : R →+* R)
    (hα : IsHonest α) (δ : OreDerivation R α) :
    ∃ (α' : L →+* L) (δ' : OreDerivation L α'),
      (∀ r, α' (ι r) = ι (α r)) ∧ ∀ r, δ' (ι r) = ι (δ r) := by
  obtain ⟨α', hα'⟩ := h.exists_extend_of_isHonest hα
  obtain ⟨Δ', hΔ'⟩ := h.exists_lift _ (deltaMat ι α δ) (deltaMat_fullInverting h α hα δ)
  have hΔι : ∀ r, Δ' (ι r) = deltaMat ι α δ r := fun r => RingHom.congr_fun hΔ' r
  have hent : ∀ a, Δ' a 1 0 = 0 ∧ Δ' a 0 0 = α' a ∧ Δ' a 1 1 = a := by
    intro a
    have hmem : a ∈ good Δ' α' := by
      refine h.mem_of_forall (fun r => ?_) a
      change Δ' (ι r) 1 0 = 0 ∧ Δ' (ι r) 0 0 = α' (ι r) ∧ Δ' (ι r) 1 1 = ι r
      rw [hΔι, hα', deltaMat_apply]
      simp
    exact hmem
  refine ⟨α', ⟨fun a => Δ' a 0 1, fun a b => by simp, fun a b => ?_⟩, hα', fun r => ?_⟩
  · rw [map_mul, mul_apply_fin_two, (hent a).2.1, (hent b).2.2]
  · change Δ' (ι r) 0 1 = _
    rw [hΔι, deltaMat_apply]
    simp

end DartLean.FreeField
