module

public import DartLean.Slop.Rings.R_158.KillMaps
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import DartLean.Slop.Rings.R_148.P_157

@[expose] public section

open MvPolynomial

namespace DartLean

/-- DART's recorded subset `Jacobson radical = {0}` (equivalently `PROP_000006`, semiprimitive). -/
@[dart_ring_fact]
theorem R_158_jacobson_eq : Ring.jacobson R_158 = ⊥ := by
  rw [eq_bot_iff]
  intro r hr
  obtain ⟨f, rfl⟩ := R_158.mk_surjective r
  rw [Ideal.mem_bot, R_158.mk, Ideal.Quotient.eq_zero_iff_mem]
  by_contra hf
  obtain ⟨c, hker, hne⟩ := exists_point_ne_zero hf
  -- the induced `ℚ`-point of `R_158`
  set ψ : MvPolynomial ℤ ℚ →+* ℚ := (aeval c : MvPolynomial ℤ ℚ →ₐ[ℚ] ℚ).toRingHom with hψ
  have hker' : ∀ g ∈ R_158Ideal, ψ g = 0 := fun g hg => hker hg
  set φ : R_158 →+* ℚ := Ideal.Quotient.lift R_158Ideal ψ hker' with hφ
  have hsurj : Function.Surjective φ := fun q =>
    ⟨R_158.mk (C q), by rw [hφ, R_158.mk, Ideal.Quotient.lift_mk, hψ]; simp⟩
  have hmax : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ hsurj
  have hle : Ring.jacobson R_158 ≤ RingHom.ker φ := by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    exact sInf_le hmax
  have hmem : R_158.mk f ∈ RingHom.ker φ := hle hr
  rw [RingHom.mem_ker, hφ, R_158.mk, Ideal.Quotient.lift_mk] at hmem
  exact hne hmem

/-- DART's recorded subset `Idempotents = {0,1}` (equivalently `PROP_000037`, strongly
connected). -/
@[dart_ring_fact]
theorem R_158_idempotents_eq : idempotents R_158 = {0, 1} := by
  have key : ∀ e : R_158, IsIdempotentElem e → constantCoeffQuot e = 0 → e = 0 := by
    intro e he hc
    obtain ⟨f, rfl⟩ := R_158.mk_surjective e
    rw [R_158.mk, Ideal.Quotient.eq_zero_iff_mem]
    refine mem_R_158Ideal_of_constantCoeff_zero ?_ ?_
    · rwa [constantCoeffQuot_mk] at hc
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow]
      have : (Ideal.Quotient.mk R_158Ideal f) ^ (f.totalDegree + 1)
          = Ideal.Quotient.mk R_158Ideal f := he.pow_succ_eq _
      rw [this, sub_self]
  ext e
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  change IsIdempotentElem e ↔ _
  refine ⟨fun he => ?_, ?_⟩
  · have hc : constantCoeffQuot e * constantCoeffQuot e = constantCoeffQuot e := by
      rw [← map_mul, he]
    have hc' : constantCoeffQuot e * (constantCoeffQuot e - 1) = 0 := by
      rw [mul_sub, mul_one, hc, sub_self]
    rcases mul_eq_zero.mp hc' with h | h
    · exact Or.inl (key e he h)
    · refine Or.inr ?_
      have he' : IsIdempotentElem (1 - e) := he.one_sub
      have h1 : constantCoeffQuot e = 1 := sub_eq_zero.mp h
      have hz : constantCoeffQuot (1 - e) = 0 := by rw [map_sub, map_one, h1, sub_self]
      exact (sub_eq_zero.mp (key _ he' hz)).symm
  · rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

/-- DART's recorded subset `Nilpotents = {0}` — a restatement of reducedness. -/
@[dart_ring_fact]
theorem R_158_nilpotents_eq : nilpotents R_158 = {0} := by
  ext r
  simp only [Set.mem_singleton_iff]
  change IsNilpotent r ↔ r = 0
  exact ⟨fun h => h.eq_zero, fun h => h ▸ IsNilpotent.zero⟩

/-- The units of the progression-free polynomial ring are the nonzero scalars: under every
"kill outside `V`" map a unit becomes a unit of `ℚ[x_i]`, i.e. its constant term, and these maps
are jointly injective. -/
theorem R_158_mem_units_iff (u : R_158) :
    u ∈ units R_158 ↔ ∃ c : ℚ, c ≠ 0 ∧ u = R_158.mk (C c) := by
  constructor
  · intro hu
    refine ⟨constantCoeffQuot u, (hu.map constantCoeffQuot).ne_zero, ?_⟩
    refine R_158.eq_of_forall_piS fun V hV => ?_
    obtain ⟨a, -, ha⟩ := (isUnit_iff_eq_C_of_isReduced (P := R_158.piS V hV u)).mp
      (hu.map (R_158.piS V hV))
    have hca : a = constantCoeffQuot u := by
      rw [← R_158.constantCoeff_piS V hV u, ha, constantCoeff_C]
    rw [ha, hca, R_158.piS_mk, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  · rintro ⟨c, hc, rfl⟩
    exact (IsUnit.mk0 c hc).map (R_158.mk.comp C)

/-- `units R_158` as a set (`R_158_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_158_units_eq :
    (units R_158 : Set R_158) = {u : R_158 | ∃ c : ℚ, c ≠ 0 ∧ u = R_158.mk (C c)} :=
  Set.ext fun y => R_158_mem_units_iff (u := y)

namespace R_158

/-- A progression-free set that cannot be enlarged. -/
def MaxProgressionFree (T : Set ℤ) : Prop :=
  ProgressionFree T ∧ ∀ i ∉ T, ¬ ProgressionFree (insert i T)

/-- Every progression-free set lies in a maximal one (Zorn: progression-freeness is a condition
on three elements at a time). -/
theorem exists_maxProgressionFree {V : Set ℤ} (hV : ProgressionFree V) :
    ∃ T, V ⊆ T ∧ MaxProgressionFree T := by
  obtain ⟨T, hVT, hmax⟩ := zorn_subset_nonempty {T : Set ℤ | ProgressionFree T} (fun c hcS hc hne => by
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    rintro z a ha ⟨⟨s1, hs1, h1⟩, ⟨s2, hs2, h2⟩, ⟨s3, hs3, h3⟩⟩
    have up : ∀ {u v : Set ℤ}, u ∈ c → v ∈ c → ∃ w ∈ c, u ⊆ w ∧ v ⊆ w := fun {u v} hu hv => by
      rcases hc.total hu hv with h | h
      · exact ⟨v, hv, h, le_rfl⟩
      · exact ⟨u, hu, le_rfl, h⟩
    obtain ⟨w, hw, h1w, h2w⟩ := up hs1 hs2
    obtain ⟨w', hw', hww', h3w'⟩ := up hw hs3
    exact hcS hw' z a ha ⟨hww' (h1w h1), hww' (h2w h2), h3w' h3⟩) V hV
  refine ⟨T, hVT, hmax.prop, fun i hi hPF => hi ?_⟩
  exact hmax.eq_of_subset hPF (Set.subset_insert i T) ▸ Set.mem_insert i T

/-- For a maximal progression-free `T`, `ker piS T = (xᵢ : i ∉ T)` is a **minimal** prime. -/
theorem ker_piS_mem_minimalPrimes {T : Set ℤ} (hT : MaxProgressionFree T) :
    RingHom.ker (piS T hT.1) ∈ minimalPrimes R_158 := by
  rw [minimalPrimes_eq_minimals]
  refine ⟨RingHom.ker_isPrime _, fun P hP hle => ?_⟩
  -- every `xᵢ`, `i ∉ T`, lies in `P`
  have hxT : ∀ j ∈ T, x j ∉ P := fun j hj hjP => by
    have := hle hjP
    rw [RingHom.mem_ker, piS_x_of_mem hT.1 hj] at this
    exact MvPolynomial.X_ne_zero j this
  have hxi : ∀ i ∉ T, x i ∈ P := fun i hi => by
    have hnot := hT.2 i hi
    simp only [ProgressionFree, not_forall, not_not] at hnot
    obtain ⟨z, a, ha, h1, h2, h3⟩ := hnot
    have hprod : x z * x (z + a) * x (z + 2 * a) ∈ P := by
      rw [DartLean.R_148.x_ap z a ha]; exact P.zero_mem
    have key : ∀ j ∈ insert i T, x j ∈ P → x i ∈ P := fun j hj hjP => by
      rcases hj with rfl | hj
      · exact hjP
      · exact absurd hjP (hxT j hj)
    rcases hP.mem_or_mem hprod with h | h
    · rcases hP.mem_or_mem h with h | h
      · exact key _ h1 h
      · exact key _ h2 h
    · exact key _ h3 h
  -- `ker piS T ≤ P`
  intro r hr
  obtain ⟨f, rfl⟩ := mk_surjective r
  rw [RingHom.mem_ker, piS_mk] at hr
  set J : Ideal (MvPolynomial ℤ ℚ) := Ideal.span (X '' Tᶜ)
  have hq : (Ideal.Quotient.mkₐ ℚ J).comp (killOutside T) = Ideal.Quotient.mkₐ ℚ J := by
    classical
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, killOutside, aeval_X]
    split_ifs with hi
    · rfl
    · rw [map_zero, eq_comm, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨i, hi, rfl⟩
  have hfJ : f ∈ J := by
    have := congrArg (fun φ : MvPolynomial ℤ ℚ →ₐ[ℚ] _ => φ f) hq
    simp only [AlgHom.comp_apply, hr, map_zero] at this
    rw [Ideal.Quotient.mkₐ_eq_mk] at this
    exact Ideal.Quotient.eq_zero_iff_mem.mp this.symm
  have hJ : J ≤ P.comap mk := by
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact hxi i hi
  exact hJ hfJ

end R_158

/-- **Zero divisors** of the reduced ring `RING_000158`: the union of its minimal primes
`ker piS T = (xᵢ : i ∉ T)`, `T ⊆ ℤ` a maximal progression-free set. -/
theorem R_158_mem_zeroDivisors_iff (r : R_158) :
    r ∈ zeroDivisors R_158 ↔
      ∃ (T : Set ℤ) (hT : R_158.MaxProgressionFree T), R_158.piS T hT.1 r = 0 := by
  constructor
  · intro hr
    obtain ⟨g, hg, hgr⟩ := mem_zeroDivisors_iff_exists_ne_zero.mp hr
    obtain ⟨V, hV, hgV⟩ := R_158.exists_finset_piS_ne_zero hg
    obtain ⟨T, hVT, hT⟩ := R_158.exists_maxProgressionFree hV
    have hgT : R_158.piS T hT.1 g ≠ 0 := fun h => hgV (by
      rw [← R_158.killOutside_piS hV hT.1 hVT, h, map_zero])
    refine ⟨T, hT, R_158.piS_eq_zero_of_mul_eq_zero hT.1 hT.1 le_rfl (mul_comm g r ▸ hgr) hgT⟩
  · rintro ⟨T, hT, hr⟩
    exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes (RingHom.mem_ker.mpr hr)
      (R_158.ker_piS_mem_minimalPrimes hT)

/-- `zeroDivisors R_158` as a set (`R_158_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_158_zeroDivisors_eq :
    (zeroDivisors R_158 : Set R_158) =
      {r : R_158 | ∃ (T : Set ℤ) (hT : R_158.MaxProgressionFree T), R_158.piS T hT.1 r = 0} :=
  Set.ext fun y => R_158_mem_zeroDivisors_iff (r := y)

end DartLean
