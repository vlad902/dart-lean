module

public import DartLean.Slop.Rings.R_151.Coordinates
public import DartLean.Slop.Products.UltraproductLocal

@[expose] public section

open NumberField IsDedekindDomain

namespace DartLean

/-! # The ultraproduct quotients `𝔸_ℚ ↠ ∏_𝒰 ℤ_p`

Fix the non-principal ultrafilter `𝒰` (`Filter.hyperfilter`) on the finite places `v` of `ℚ`, and
write `𝒪_v = v.adicCompletionIntegers ℚ` (`≅ ℤ_p`, a DVR).  An adele `x` has `x_v ∈ 𝒪_v` for
all but finitely many `v`, hence `𝒰`-almost everywhere, so

  `ψ x = [v ↦ x_v if x_v ∈ 𝒪_v else 0] ∈ V = (∏_v 𝒪_v) ⧸ nilGerm 𝒰`

is a ring homomorphism; it is onto (an integral tuple is itself a finite adele).  `V` is local
(`UltraLocal.isLocalRing`).  Uniformizers `ϖ_v` give a non-unit, non-nilpotent class `[ϖ]`. -/

namespace R_151

open UPi

open R_151

/-- The finite places. -/
abbrev Pl := HeightOneSpectrum ℤ

/-- `𝒪_v` as a valuation subring. -/
noncomputable abbrev OS (v : Pl) := v.adicCompletionIntegers ℚ

/-- `𝒪_v`. -/
noncomputable abbrev O (v : Pl) : Type := ↥(v.adicCompletionIntegers ℚ)

/-- The non-principal ultrafilter on the finite places. -/
noncomputable abbrev U : Ultrafilter Pl := Filter.hyperfilter Pl

/-- `V = ∏_𝒰 𝒪_v`. -/
abbrev V := (∀ v, O v) ⧸ nilGerm (R := O) U

instance : IsLocalRing V := UltraLocal.isLocalRing U

open Classical in
/-- Truncate a finite adele to an integral tuple (non-integral coordinates become `0`). -/
noncomputable def toInt (x : FiniteAdeleRing ℤ ℚ) : ∀ v, O v :=
  fun v => if h : x v ∈ OS v then ⟨x v, h⟩ else 0

theorem integral_mem (x : FiniteAdeleRing ℤ ℚ) : {v : Pl | x v ∈ OS v} ∈ U :=
  Filter.hyperfilter_le_cofinite x.cofinite_mem_adicCompletionIntegers

theorem toInt_apply_of_mem {x : FiniteAdeleRing ℤ ℚ} {v : Pl} (h : x v ∈ OS v) :
    toInt x v = ⟨x v, h⟩ := by
  simp [toInt, h]

theorem coe_toInt_of_mem {x : FiniteAdeleRing ℤ ℚ} {v : Pl} (h : x v ∈ OS v) :
    (toInt x v : v.adicCompletion ℚ) = x v := by
  rw [toInt_apply_of_mem h]

/-- Tuples agreeing on a set in an ultrafilter `U` have the same image modulo `nilGerm U`. -/
theorem mk_eq_of_aeU (U : Ultrafilter Pl) {a b : ∀ v, O v} (h : {v | a v = b v} ∈ U) :
    Ideal.Quotient.mk (nilGerm (R := O) U) a = Ideal.Quotient.mk _ b := by
  rw [Ideal.Quotient.eq, mem_nilGerm]
  exact Filter.mem_of_superset h fun v hv => by simp [show a v = b v from hv]

theorem mk_eq_of_ae {a b : ∀ v, O v} (h : {v | a v = b v} ∈ U) :
    Ideal.Quotient.mk (nilGerm (R := O) U) a = Ideal.Quotient.mk _ b :=
  mk_eq_of_aeU U h

/-- `ψ : 𝔸_ℚ → V`. -/
noncomputable def ψ : R_151 →+* V where
  toFun x := Ideal.Quotient.mk _ (toInt (R_151.equiv x).2)
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (nilGerm (R := O) U))]
    refine mk_eq_of_ae (Filter.Eventually.of_forall fun v => ?_)
    have h1 : (R_151.equiv 1).2 v ∈ OS v := by
      change (1 : v.adicCompletion ℚ) ∈ OS v
      exact one_mem _
    exact Subtype.ext (by rw [coe_toInt_of_mem h1]; rfl)
  map_mul' x y := by
    rw [← map_mul]
    refine mk_eq_of_ae (Filter.mem_of_superset (Filter.inter_mem
      (integral_mem (R_151.equiv x).2) (integral_mem (R_151.equiv y).2)) fun v ⟨hx, hy⟩ => ?_)
    have hxy : (R_151.equiv (x * y)).2 v ∈ OS v := by
      change (R_151.equiv x).2 v * (R_151.equiv y).2 v ∈ OS v
      exact mul_mem hx hy
    refine Subtype.ext ?_
    rw [coe_toInt_of_mem hxy, Pi.mul_apply, MulMemClass.coe_mul, coe_toInt_of_mem hx,
      coe_toInt_of_mem hy]
    rfl
  map_zero' := by
    rw [← map_zero (Ideal.Quotient.mk (nilGerm (R := O) U))]
    refine mk_eq_of_ae (Filter.Eventually.of_forall fun v => ?_)
    have h0 : (R_151.equiv 0).2 v ∈ OS v := by
      change (0 : v.adicCompletion ℚ) ∈ OS v
      exact zero_mem _
    exact Subtype.ext (by rw [coe_toInt_of_mem h0]; rfl)
  map_add' x y := by
    rw [← map_add]
    refine mk_eq_of_ae (Filter.mem_of_superset (Filter.inter_mem
      (integral_mem (R_151.equiv x).2) (integral_mem (R_151.equiv y).2)) fun v ⟨hx, hy⟩ => ?_)
    have hxy : (R_151.equiv (x + y)).2 v ∈ OS v := by
      change (R_151.equiv x).2 v + (R_151.equiv y).2 v ∈ OS v
      exact add_mem hx hy
    refine Subtype.ext ?_
    rw [coe_toInt_of_mem hxy, Pi.add_apply, AddMemClass.coe_add, coe_toInt_of_mem hx,
      coe_toInt_of_mem hy]
    rfl

theorem ψ_apply (x : R_151) : ψ x = Ideal.Quotient.mk _ (toInt (R_151.equiv x).2) := rfl

/-- An integral tuple, as a finite adele. -/
def ofInt (b : ∀ v, O v) : FiniteAdeleRing ℤ ℚ :=
  ⟨fun v => (b v : v.adicCompletion ℚ), Filter.Eventually.of_forall fun v => (b v).property⟩

theorem toInt_ofInt (b : ∀ v, O v) : toInt (ofInt b) = b := by
  funext v
  exact Subtype.ext (coe_toInt_of_mem (x := ofInt b) (b v).property)

theorem ψ_surjective : Function.Surjective ψ := by
  intro y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨R_151.equiv.symm (0, ofInt b), by rw [ψ_apply, RingEquiv.apply_symm_apply, toInt_ofInt]⟩

/-! ### Uniformizers -/

theorem exists_irreducible (v : Pl) : ∃ ϖ : O v, Irreducible ϖ :=
  IsDiscreteValuationRing.exists_irreducible (O v)

/-- A choice of uniformizer at every place. -/
noncomputable def ϖ : ∀ v, O v := fun v => (exists_irreducible v).choose

theorem ϖ_irreducible (v : Pl) : Irreducible (ϖ v) := (exists_irreducible v).choose_spec

theorem ϖ_prime (v : Pl) : Prime (ϖ v) := (ϖ_irreducible v).prime

theorem ϖ_finiteMultiplicity (v : Pl) (a : O v) (ha : a ≠ 0) : FiniteMultiplicity (ϖ v) a :=
  FiniteMultiplicity.of_prime_left (ϖ_prime v) ha

theorem dvd_total (v : Pl) (a b : O v) : a ∣ b ∨ b ∣ a := ValuationRing.dvd_total a b

/-- `n ↦ p_v` tends to infinity along `𝒰`. -/
noncomputable def hgt (v : Pl) : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)

theorem tail_mem (n : ℕ) : {v : Pl | n ≤ hgt v} ∈ U := by
  refine Filter.mem_hyperfilter_of_finite_compl ?_
  have hinj : Function.Injective hgt := fun a b h =>
    Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)
  have : ({v : Pl | n ≤ hgt v}ᶜ) = hgt ⁻¹' (Set.Iio n) := by
    ext v; simp
  rw [this]
  exact (Set.finite_Iio n).preimage hinj.injOn

end R_151

end DartLean
