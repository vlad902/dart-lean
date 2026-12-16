module

public import DartLean.Slop.OreExtension.DifferentialPolynomialOre
public import DartLean.Slop.OreExtension.OrePolyMap
public import DartLean.Slop.OreExtension.DiffPolyCoeffDeriv

@[expose] public section

/-! # Changing coefficients in a differential polynomial ring -/

namespace DartLean.DiffPoly

universe u v

variable {A : Type u} [Ring A] {B : Type v} [Ring B] {d : RingDerivation A} {e : RingDerivation B}
variable (f : A →+* B) (hf : ∀ a, f (d a) = e (f a))

include hf in
/-- The coefficient map commutes with the Ore data when both endomorphisms are identities. -/
theorem oreMapCompat : OrePoly.MapCompat f d.toOreDerivation e.toOreDerivation :=
  ⟨fun _ => rfl, hf⟩

/-- A ring homomorphism commuting with the derivations induces a coefficientwise map. -/
noncomputable def mapCoefficients : DiffPoly d →+* DiffPoly e :=
  (equivOrePoly e).symm.toRingHom.comp
    ((OrePoly.mapCompat f (oreMapCompat f hf)).comp (equivOrePoly d).toRingHom)

@[simp]
theorem mapCoefficients_C (a : A) : mapCoefficients f hf (C d a) = C e (f a) :=
  OrePoly.mapCompat_C f (oreMapCompat f hf) a

@[simp]
theorem mapCoefficients_X : mapCoefficients f hf (X d) = X e :=
  OrePoly.mapCompat_X f (oreMapCompat f hf)

@[simp]
theorem coeff_mapCoefficients (p : DiffPoly d) (n : ℕ) :
    coeff e (mapCoefficients f hf p) n = f (coeff d p n) :=
  OrePoly.coeff_mapCompat f (oreMapCompat f hf) (equivOrePoly d p) n

theorem mapCoefficients_injective (hinj : Function.Injective f) :
    Function.Injective (mapCoefficients f hf) :=
  (equivOrePoly e).symm.injective.comp
    ((OrePoly.mapCompat_injective f (oreMapCompat f hf) hinj).comp (equivOrePoly d).injective)

theorem exists_mapCoefficients_eq (p : DiffPoly e)
    (hp : ∀ n, coeff e p n ∈ Set.range f) : ∃ q, mapCoefficients f hf q = p := by
  obtain ⟨q, hq⟩ := OrePoly.exists_mapCompat_eq f (oreMapCompat f hf) (equivOrePoly e p) hp
  exact ⟨(equivOrePoly d).symm q, (equivOrePoly e).injective (by simpa [mapCoefficients] using hq)⟩

/-- Left denominators in the coefficient ring also clear differential polynomials. -/
theorem exists_left_coefficient_denominator (S : Submonoid A)
    (hfrac : ∀ b : B, ∃ s : S, ∃ a : A, f s * b = f a) (p : DiffPoly e) :
    ∃ (s : S) (q : DiffPoly d), mapCoefficients f hf (C d s) * p = mapCoefficients f hf q := by
  classical
  have hclear (F : Finset ℕ) : ∃ s : S, ∀ j ∈ F, f s * coeff e p j ∈ Set.range f := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert n F _ ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨t, a, ha⟩ := hfrac (f s * coeff e p n)
      refine ⟨t * s, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨a, by rw [Submonoid.coe_mul, map_mul, mul_assoc, ha]⟩
      · obtain ⟨b, hb⟩ := hs j hj
        exact ⟨(t : A) * b, by rw [map_mul, hb, Submonoid.coe_mul, map_mul, mul_assoc]⟩
  let p' : ℕ →₀ B := p
  obtain ⟨s, hs⟩ := hclear p'.support
  have hmem (j : ℕ) : coeff e (C e (f s) * p) j ∈ Set.range f := by
    rw [coeff_C_mul]
    by_cases hj : j ∈ p'.support
    · exact hs j hj
    · have hzero : coeff e p j = 0 := Finsupp.notMem_support_iff.mp hj
      rw [hzero, mul_zero]
      exact ⟨0, map_zero _⟩
  obtain ⟨q, hq⟩ := exists_mapCoefficients_eq f hf _ hmem
  exact ⟨s, q, by rw [mapCoefficients_C, hq]⟩

/-- Pairwise commuting coefficient denominators clear differential polynomials on the right.
Moving a coefficient through one derivative introduces a term with one fewer derivative. -/
theorem exists_right_coefficient_denominator (S : Submonoid A)
    (hS : ∀ s t : S, Commute (s : A) (t : A))
    (hfrac : ∀ b : B, ∃ s : S, ∃ a : A, b * f s = f a) (p : DiffPoly e) :
    ∃ (s : S) (q : DiffPoly d), p * mapCoefficients f hf (C d s) = mapCoefficients f hf q := by
  let g := mapCoefficients f hf
  let Clear (w : DiffPoly e) := ∃ (s : S) (q : DiffPoly d), w * g (C d s) = g q
  have hadd {w v : DiffPoly e} (hw : Clear w) (hv : Clear v) : Clear (w + v) := by
    obtain ⟨s, a, ha⟩ := hw
    obtain ⟨t, b, hb⟩ := hv
    have hc : Commute (g (C d s)) (g (C d t)) := (hS s t).map (g.comp (C d))
    refine ⟨s * t, a * C d t + b * C d s, ?_⟩
    rw [Submonoid.coe_mul, map_mul, map_mul, add_mul, map_add, map_mul, map_mul]
    congr 1
    · rw [← mul_assoc, ha]
    · rw [hc.eq, ← mul_assoc, hb]
  have hneg {w : DiffPoly e} (hw : Clear w) : Clear (-w) := by
    obtain ⟨s, a, ha⟩ := hw
    exact ⟨s, -a, by rw [neg_mul, ha, map_neg]⟩
  have hx {w : DiffPoly e} (hw : Clear w) : Clear (X e * w) := by
    obtain ⟨s, a, ha⟩ := hw
    refine ⟨s, X d * a, ?_⟩
    rw [mul_assoc, ha, map_mul]
    exact congrArg (· * g a) (mapCoefficients_X f hf).symm
  have hmono (n : ℕ) (b : B) : Clear (C e b * X e ^ n) := by
    induction n generalizing b with
    | zero =>
      obtain ⟨s, a, ha⟩ := hfrac b
      refine ⟨s, C d a, ?_⟩
      change C e b * X e ^ 0 * mapCoefficients f hf (C d s) =
        mapCoefficients f hf (C d a)
      rw [pow_zero, mul_one, mapCoefficients_C, mapCoefficients_C, ← map_mul, ha]
    | succ n ih =>
      have he : C e b * X e = X e * C e b - C e (e b) := by
        rw [X_mul_C, add_sub_cancel_right]
      rw [pow_succ', ← mul_assoc, he, sub_mul, mul_assoc, sub_eq_add_neg]
      exact hadd (hx (ih b)) (hneg (ih (e b)))
  change Clear p
  induction p using induction_on' with
  | h0 => exact ⟨1, 0, by rw [zero_mul, map_zero]⟩
  | hadd a b ha hb => exact hadd ha hb
  | hmon n b => exact hmono n b

end DartLean.DiffPoly
