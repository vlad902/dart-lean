module

public import DartLean.Slop.Products.UltrafilterPiPrime
public import Mathlib.RingTheory.Jacobson.Ring

@[expose] public section

namespace DartLean

/-! # Ultraproducts of local rings, and a non-Jacobson criterion

For an ultrafilter `𝒰` on `ι`, the ultraproduct `(∏ᵢ Aᵢ) ⧸ nilGerm 𝒰` has as units exactly the
classes of tuples that are units `𝒰`-almost everywhere (`isUnit_mk_iff`), so it is **local** when
every `Aᵢ` is (`isLocalRing`).

A Jacobson ring cannot surject onto a local ring whose maximal ideal is not nil
(`not_isJacobsonRing_of_surjective`): Jacobson passes to quotients, and in a local Jacobson ring
the nilradical equals its own Jacobson radical, which is the maximal ideal. -/

namespace UltraLocal

open UPi

variable {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)] (𝒰 : Ultrafilter ι)

theorem isUnit_mk_iff {a : ∀ i, A i} :
    IsUnit (Ideal.Quotient.mk (nilGerm (R := A) 𝒰) a) ↔ {i | IsUnit (a i)} ∈ 𝒰 := by
  classical
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : (∀ i, A i) ⧸ nilGerm (R := A) 𝒰)
    have h1 : Ideal.Quotient.mk (nilGerm (R := A) 𝒰) (a * b) = 1 := by
      rw [map_mul, hb, ← hu, Units.mul_inv]
    rw [← map_one (Ideal.Quotient.mk (nilGerm (R := A) 𝒰)), Ideal.Quotient.eq, mem_nilGerm] at h1
    refine Filter.mem_of_superset h1 fun i hi => ?_
    have : a i * b i = 1 := sub_eq_zero.mp (by simpa using hi)
    exact IsUnit.of_mul_eq_one _ this
  · intro h
    let b : ∀ i, A i := fun i => if hi : IsUnit (a i) then ↑hi.unit⁻¹ else 0
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ b) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (nilGerm (R := A) 𝒰)), Ideal.Quotient.eq,
      mem_nilGerm]
    refine Filter.mem_of_superset h fun i hi => ?_
    have hi' : IsUnit (a i) := hi
    change a i * b i - 1 = 0
    simp only [b, hi', ↓reduceDIte, IsUnit.mul_val_inv, sub_self]

theorem one_notMem_nilGerm [∀ i, Nontrivial (A i)] : (1 : ∀ i, A i) ∉ nilGerm (R := A) 𝒰 := by
  rw [mem_nilGerm]
  have : {i | (1 : ∀ i, A i) i = 0} = ∅ := by
    ext i; simp
  rw [this]
  exact Filter.empty_notMem _

instance nontrivial [∀ i, Nontrivial (A i)] :
    Nontrivial ((∀ i, A i) ⧸ nilGerm (R := A) 𝒰) :=
  Ideal.Quotient.nontrivial_iff.mpr fun h =>
    one_notMem_nilGerm 𝒰 (h ▸ Submodule.mem_top)

/-- **An ultraproduct of local rings is local.** -/
theorem isLocalRing [∀ i, IsLocalRing (A i)] :
    IsLocalRing ((∀ i, A i) ⧸ nilGerm (R := A) 𝒰) := by
  refine IsLocalRing.of_nonunits_add fun x y hx hy => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have ha : {i | ¬ IsUnit (a i)} ∈ 𝒰 := by
    have := (Ultrafilter.compl_mem_iff_notMem (f := 𝒰)).mpr (mt (isUnit_mk_iff 𝒰).mpr hx)
    simpa [Set.compl_def] using this
  have hb : {i | ¬ IsUnit (b i)} ∈ 𝒰 := by
    have := (Ultrafilter.compl_mem_iff_notMem (f := 𝒰)).mpr (mt (isUnit_mk_iff 𝒰).mpr hy)
    simpa [Set.compl_def] using this
  rw [mem_nonunits_iff, ← map_add, isUnit_mk_iff]
  intro hab
  have : {i | IsUnit ((a + b) i)} ∩ ({i | ¬ IsUnit (a i)} ∩ {i | ¬ IsUnit (b i)}) ∈ 𝒰 :=
    Filter.inter_mem hab (Filter.inter_mem ha hb)
  have hempty : {i | IsUnit ((a + b) i)} ∩ ({i | ¬ IsUnit (a i)} ∩ {i | ¬ IsUnit (b i)}) = ∅ := by
    ext i
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2 h3
    exact IsLocalRing.nonunits_add h2 h3 (by simpa using h1)
  rw [hempty] at this
  exact Filter.empty_notMem _ this

end UltraLocal

/-- **A Jacobson ring has no local quotient with a non-nil maximal ideal.** -/
theorem not_isJacobsonRing_of_surjective_isLocalRing {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing S] (f : R →+* S) (hf : Function.Surjective f) {m : S} (hm : ¬ IsUnit m)
    (hnil : m ∉ nilradical S) : ¬ IsJacobsonRing R := by
  intro hR
  have hS : IsJacobsonRing S := isJacobsonRing_of_surjective ⟨f, hf⟩
  have hrad : (nilradical S).IsRadical := (Ideal.radical_isRadical ⊥)
  have heq := hS.out hrad
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ (by
    intro htop
    have : (1 : S) ∈ nilradical S := htop ▸ Submodule.mem_top
    exact not_isNilpotent_one (mem_nilradical.mp this))] at heq
  have : m ∈ nilradical S := heq ▸ (IsLocalRing.mem_maximalIdeal m).mpr hm
  exact hnil this

end DartLean
