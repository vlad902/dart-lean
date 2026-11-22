module

public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.Rings.R_47.P_76

@[expose] public section

open AddMonoidAlgebra IsLocalRing

namespace DartLean

/-! # Structure of `RING_000047 = ℚ[x^{1/2}, x^{1/4}, …]/(x)`

`R_47` is a commutative chain ring (`preValuationRing_R_47`), so every nonzero element is
`x^a · unit` for a unique nonnegative dyadic `a < 1`, and the ideal lattice is the lattice of
up-sets of the dyadic rationals in `[0, 1)`.

The single computation everything else runs off is the **annihilator of a monomial**:

`ann(x^a) = (x^{1-a})`   for every dyadic `0 ≤ a ≤ 1`

(`ann_x47`), since `x^a x^b = x^{a+b}` vanishes exactly when `a + b ≥ 1`.  In particular every
element-annihilator is *principal*, which is DART's own reason for `PROP_000087` (coherent), and
`ann(x^a) = ⊥` only for `a = 0`, i.e. only units are non-zero-divisors.

Contrast with `RING_000051`: there the exponent `1` is still present in the ring, giving a
minimum nonzero ideal `(X¹)`; here `x¹ = 0`, the exponents available are exactly the dyadics in
`[0,1)`, which have no largest member, and consequently `R_47` has **zero socle**. -/

/-- The monomial `x^a` in `R_47`. -/
noncomputable def x47 (a : dyadicMonoid) : R_47 := π_47 (single a 1)

theorem x47_mul (a b : dyadicMonoid) : x47 a * x47 b = x47 (a + b) := by
  rw [x47, x47, x47, ← map_mul, single_mul_single, one_mul]

@[simp] theorem x47_zero : x47 0 = 1 := by
  rw [x47, ← one_def, map_one]

theorem x47_eq_zero_iff {a : dyadicMonoid} : x47 a = 0 ↔ 1 ≤ (a : ℚ) := by
  rw [x47, π_47_eq_zero_iff, mem_I_47_iff]
  constructor
  · intro h
    refine h a ?_
    rw [coeff_single, Finsupp.mem_support_iff, Finsupp.single_eq_same]
    exact one_ne_zero
  · intro ha b hb
    rw [coeff_single] at hb
    rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hb)]

theorem x47_ne_zero {a : dyadicMonoid} (ha : (a : ℚ) < 1) : x47 a ≠ 0 := by
  rw [Ne, x47_eq_zero_iff]
  exact not_le.mpr ha

theorem dOne_coe : ((dOne : dyadicMonoid) : ℚ) = 1 := rfl

/-- **Every nonzero element of `R_47` is a monomial times a unit.** -/
theorem exists_x47_mul_unit {z : R_47} (hz : z ≠ 0) :
    ∃ (a : dyadicMonoid) (u : R_47), IsUnit u ∧ z = x47 a * u :=
  MonoidAlgebraChain.exists_single_mul_unit π_47 (fun c hc ↦ isUnit_iff_ne_zero.mpr hc)
    dyadicMonoid_exists_add
    (fun g hg ↦ R_47_isNilpotent_of_ε_eq_zero (by rw [ε_47_π, ε_S_eq_coeff_zero, hg]))
    π_47_surjective z hz

/-- A product `x^a · h` has no exponent below `a`; in particular `x^t ∉ (x^a)` for `t < a < 1`. -/
theorem x47_notMem_span_of_lt {t a : dyadicMonoid} (hta : (t : ℚ) < (a : ℚ)) (ht : (t : ℚ) < 1) :
    x47 t ∉ Ideal.span {x47 a} := by
  classical
  intro hmem
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨H, rfl⟩ := π_47_surjective y
  have hsub : single t (1 : ℚ) - H * single a 1 ∈ I_47 := by
    rw [← π_47_eq_zero_iff, map_sub, sub_eq_zero, map_mul]
    exact hy.symm
  have hzero : (H * single a (1 : ℚ)).coeff t = 0 := by
    rw [← Finsupp.notMem_support_iff]
    intro hmem'
    obtain ⟨b, hb, c, hc, hbc⟩ :=
      Finset.mem_add.mp (support_coeff_mul_subset H (single a 1) hmem')
    rw [coeff_single] at hc
    have hca : c = a := Finset.mem_singleton.mp (Finsupp.support_single_subset hc)
    have hab : (a : ℚ) ≤ ((b + c : dyadicMonoid) : ℚ) := by
      have hcoe : ((b + c : dyadicMonoid) : ℚ) = (b : ℚ) + (c : ℚ) := rfl
      rw [hcoe, hca]
      have := dyadicMonoid_nonneg b
      linarith
    rw [hbc] at hab
    linarith
  rw [mem_I_47_iff] at hsub
  have hts : t ∈ (single t (1 : ℚ) - H * single a 1).coeff.support := by
    rw [Finsupp.mem_support_iff, coeff_sub]
    simp [hzero, coeff_single]
  have := hsub t hts
  linarith

/-! ### The annihilator of a monomial -/

/-- **`ann(x^a) = (x^{1-a})`** for every dyadic exponent `a ≤ 1`, with `d` the complement
`a + d = 1`. -/
theorem ann_x47 {a d : dyadicMonoid} (hd : a + d = dOne) :
    leftAnnihilator ({x47 a} : Set R_47) = Ideal.span {x47 d} := by
  refine le_antisymm ?_ ?_
  · intro y hy
    rw [mem_leftAnnihilator_singleton] at hy
    rcases eq_or_ne y 0 with rfl | hy0
    · exact Ideal.zero_mem _
    obtain ⟨b, u, hu, rfl⟩ := exists_x47_mul_unit hy0
    obtain ⟨U, rfl⟩ := hu
    have hba : x47 (b + a) = 0 := by
      have h1 : x47 b * (U : R_47) * x47 a * (↑U⁻¹ : R_47) = 0 := by rw [hy, zero_mul]
      rw [← x47_mul]
      have : x47 b * (U : R_47) * x47 a * (↑U⁻¹ : R_47) = x47 b * x47 a := by
        rw [show x47 b * (U : R_47) * x47 a * (↑U⁻¹ : R_47)
            = x47 b * x47 a * ((U : R_47) * (↑U⁻¹ : R_47)) by ring]
        simp
      rwa [this] at h1
    have hge : (d : ℚ) ≤ (b : ℚ) := by
      have h1 : 1 ≤ ((b + a : dyadicMonoid) : ℚ) := x47_eq_zero_iff.mp hba
      have h2 : ((b + a : dyadicMonoid) : ℚ) = (b : ℚ) + (a : ℚ) := rfl
      have h3 : ((a + d : dyadicMonoid) : ℚ) = (a : ℚ) + (d : ℚ) := rfl
      have h4 : (a : ℚ) + (d : ℚ) = 1 := by rw [← h3, hd]; rfl
      rw [h2] at h1
      linarith
    obtain ⟨e, he⟩ := dyadicMonoid_exists_add d b hge
    refine Ideal.mul_mem_right _ _ ?_
    rw [← he, ← x47_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      mem_leftAnnihilator_singleton, x47_mul, add_comm, hd, x47_eq_zero_iff, dOne_coe]

/-- Every element-annihilator in `R_47` is principal, hence finitely generated. -/
theorem fg_ann_R_47 (g : R_47) : (leftAnnihilator ({g} : Set R_47)).FG := by
  rcases eq_or_ne g 0 with rfl | hg
  · refine ⟨{1}, ?_⟩
    rw [show ((({1} : Finset R_47) : Set R_47)) = ({1} : Set R_47) by simp,
      Ideal.span_singleton_one]
    ext y
    simp []
  obtain ⟨a, u, hu, rfl⟩ := exists_x47_mul_unit hg
  obtain ⟨U, rfl⟩ := hu
  have hane : x47 a ≠ 0 := fun h ↦ hg (by rw [h, zero_mul])
  have ha1 : (a : ℚ) ≤ 1 := le_of_not_ge fun h ↦ hane (x47_eq_zero_iff.mpr h)
  obtain ⟨d, hd⟩ := dyadicMonoid_exists_add a dOne ha1
  have hsame : leftAnnihilator ({x47 a * (U : R_47)} : Set R_47)
      = leftAnnihilator ({x47 a} : Set R_47) := by
    ext y
    simp only [mem_leftAnnihilator_singleton]
    constructor
    · intro h
      have := congrArg (fun z : R_47 ↦ z * (↑U⁻¹ : R_47)) h
      simpa [mul_assoc] using this
    · intro h
      rw [← mul_assoc, h, zero_mul]
  rw [hsame, ann_x47 hd]
  exact ⟨{x47 d}, by simp⟩

end DartLean
