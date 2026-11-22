module

public import DartLean.Slop.Rings.R_215.Def
public import DartLean.Slop.Rings.R_214.Subsets
public import DartLean.Slop.Radicals.Amitsur
public import DartLean.Slop.Products.PiNilpotencyIndex

@[expose] public section

namespace DartLean

universe u

/-- The units of `R_214[x]`: constant term a unit of the local ring `R_214` (i.e. outside its
maximal ideal) and all higher coefficients nilpotent. -/
theorem R_215_mem_units_iff (prm : R_214.Param.{u}) (p : R_215 prm) :
    p ∈ units (R_215 prm) ↔
      (p : Polynomial (R_214 prm)).coeff 0 ∉ IsLocalRing.maximalIdeal (R_214 prm) ∧
        ∀ i, i ≠ 0 → IsNilpotent ((p : Polynomial (R_214 prm)).coeff i) := by
  change IsUnit (p : Polynomial (R_214 prm)) ↔ _
  rw [Polynomial.isUnit_iff_coeff_isUnit_isNilpotent, ← IsLocalRing.notMem_maximalIdeal]

/-- `units (R_215 prm)` as a set (`R_215_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_215_units_eq (prm : R_215.Param.{u}) :
    (units (R_215 prm) : Set (R_215 prm)) =
      {p : R_215 prm | (p : Polynomial (R_214 prm)).coeff 0 ∉ IsLocalRing.maximalIdeal (R_214 prm) ∧
        ∀ i, i ≠ 0 → IsNilpotent ((p : Polynomial (R_214 prm)).coeff i)} :=
  Set.ext fun y => R_215_mem_units_iff (p := y)


/-- **Nilpotents** of `R_214[x]`: the polynomials all of whose coefficients are nilpotent in
`R_214`, i.e. killed by every point `θ_k`. -/
theorem R_215_mem_nilpotents_iff (prm : R_214.Param.{u}) (p : R_215 prm) :
    p ∈ nilpotents (R_215 prm) ↔
      ∀ i, ∀ k : ℕ∞, R_214.θ prm k ((p : Polynomial (R_214 prm)).coeff i) = 0 := by
  change IsNilpotent (p : Polynomial (R_214 prm)) ↔ _
  rw [Polynomial.isNilpotent_iff]
  exact forall_congr' fun i => R_214_mem_nilpotents_iff prm _

/-- `nilpotents (R_215 prm)` as a set (`R_215_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_215_nilpotents_eq (prm : R_215.Param.{u}) :
    (nilpotents (R_215 prm) : Set (R_215 prm)) =
      {p : R_215 prm | ∀ i, ∀ k : ℕ∞, R_214.θ prm k ((p : Polynomial (R_214 prm)).coeff i) = 0} :=
  Set.ext fun y => R_215_mem_nilpotents_iff (p := y)


/-- **The prime radical** (`SUBSET_000011`) of `R_214[x]`: the nilpotent polynomials. -/
theorem R_215_mem_primeRadical_iff (prm : R_214.Param.{u}) (p : R_215 prm) :
    p ∈ primeRadical (R_215 prm) ↔
      ∀ i, ∀ k : ℕ∞, R_214.θ prm k ((p : Polynomial (R_214 prm)).coeff i) = 0 := by
  rw [← SetLike.mem_coe, primeRadical_eq_nilpotents_of_commRing]
  exact R_215_mem_nilpotents_iff prm p

/-- `primeRadical (R_215 prm)` as a set (`R_215_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_215_primeRadical_eq (prm : R_215.Param.{u}) :
    (primeRadical (R_215 prm) : Set (R_215 prm)) =
      {p : R_215 prm | ∀ i, ∀ k : ℕ∞, R_214.θ prm k ((p : Polynomial (R_214 prm)).coeff i) = 0} :=
  Set.ext fun y => R_215_mem_primeRadical_iff (p := y)


/-- **The Jacobson radical** of `R_214[x]` is its nilradical (Amitsur): the polynomials with
nilpotent coefficients. -/
theorem R_215_mem_jacobson_iff (prm : R_214.Param.{u}) (p : R_215 prm) :
    p ∈ Ring.jacobson (R_215 prm) ↔
      ∀ i, ∀ k : ℕ∞, R_214.θ prm k ((p : Polynomial (R_214 prm)).coeff i) = 0 := by
  rw [← R_215_mem_nilpotents_iff]
  constructor
  · intro hp
    change IsNilpotent (p : Polynomial (R_214 prm))
    rw [Polynomial.isNilpotent_iff]
    exact fun i => Amitsur.isNilpotent_coeff (R := R_214 prm) hp i
  · exact fun hp => PiNilIndex.mem_jacobson_of_isNilpotent hp

/-- `Ring.jacobson (R_215 prm)` as a set (`R_215_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_215_jacobson_eq (prm : R_215.Param.{u}) :
    (Ring.jacobson (R_215 prm) : Set (R_215 prm)) =
      {p : R_215 prm | ∀ i, ∀ k : ℕ∞, R_214.θ prm k ((p : Polynomial (R_214 prm)).coeff i) = 0} :=
  Set.ext fun y => R_215_mem_jacobson_iff (p := y)


/-- **Zero divisors** of `R_214[X]`: the polynomials whose coefficients all lie in one minimal
prime `Q_{k+1}` of `R_214`.  By McCoy a zero divisor is killed by some `0 ≠ a ∈ R_214`, and the
shift recursion `R_214.zd_aux` puts all the (finitely many) coefficients in one `Q_{k+1}`;
conversely `Q_{k+1}[X]` is a minimal prime of `R_214[X]`. -/
theorem R_215_mem_zeroDivisors_iff (prm : R_214.Param.{u}) (p : R_215 prm) :
    p ∈ zeroDivisors (R_215 prm) ↔
      ∃ k : ℕ, ∀ i, R_214.θ prm ((k + 1 : ℕ) : ℕ∞) ((p : Polynomial (R_214 prm)).coeff i) = 0 := by
  classical
  set P : Polynomial (R_214 prm) := p
  change P ∉ nonZeroDivisors (Polynomial (R_214 prm)) ↔ _
  constructor
  · intro hp
    obtain ⟨a, ha0, ha⟩ := Polynomial.notMem_nonZeroDivisors_iff.mp hp
    have hc : ∀ i, a * P.coeff i = 0 := fun i => by
      simpa using congrArg (fun q => AddMonoidAlgebra.coeff q i) ha
    choose f hf using fun i =>
      IsLocalization.mk'_surjective (m_214 prm).primeCompl (P.coeff i)
    choose Nf hNf using fun b => R_214.exists_σ_iterate_mem prm b
    obtain ⟨k, hk⟩ := R_214.zd_aux prm (P.support.sup fun i => Nf (f i).1)
      ((fun i => (f i).1) '' (P.support : Set ℕ))
      (by
        rintro _ ⟨i, hi, rfl⟩
        exact R_214.σ_iterate_mem_of_le prm
          (Finset.le_sup (f := fun i => Nf (f i).1) hi) (hNf _))
      a ha0
      (by
        rintro _ ⟨i, -, rfl⟩
        have hfi : IsLocalization.mk' (R_214 prm) (f i).1 (f i).2 = P.coeff i := hf i
        rw [← IsLocalization.mk'_spec (R_214 prm) (f i).1 (f i).2, hfi]
        linear_combination
          (algebraMap (R_214Base prm) (R_214 prm) ((f i).2 : R_214Base prm)) * hc i)
    refine ⟨k, fun i => ?_⟩
    by_cases hi : i ∈ P.support
    · rw [← hf i]
      exact (R_214.θ_mk'_eq_zero_iff prm _ _ _).mpr (hk _ ⟨i, hi, rfl⟩)
    · rw [Polynomial.notMem_support_iff.mp hi, map_zero]
  · rintro ⟨k, hk⟩
    have hQ := R_214.Q_mem_minimalPrimes prm k
    refine notMem_nonZeroDivisors_of_mem_mem_minimalPrimes
      (q := Ideal.map Polynomial.C (R_214.Q prm ((k + 1 : ℕ) : ℕ∞))) ?_ ?_
    · rw [Ideal.mem_map_C_iff]
      exact fun i => RingHom.mem_ker.mpr (hk i)
    · refine ⟨⟨Ideal.isPrime_map_C_of_isPrime, bot_le⟩,
        fun I ⟨hI, _⟩ hle => ?_⟩
      have hcomap : I.comap Polynomial.C ≤ R_214.Q prm ((k + 1 : ℕ) : ℕ∞) := fun x hx => by
        have h1 := hle hx
        rw [Ideal.mem_map_C_iff] at h1
        simpa using h1 0
      rw [Ideal.map_le_iff_le_comap]
      exact hQ.2 ⟨Ideal.IsPrime.comap _, bot_le⟩ hcomap

/-- `zeroDivisors (R_215 prm)` as a set (`R_215_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_215_zeroDivisors_eq (prm : R_215.Param.{u}) :
    (zeroDivisors (R_215 prm) : Set (R_215 prm)) =
      {p : R_215 prm | ∃ k : ℕ, ∀ i, R_214.θ prm ((k + 1 : ℕ) : ℕ∞)
        ((p : Polynomial (R_214 prm)).coeff i) = 0} :=
  Set.ext fun y => R_215_mem_zeroDivisors_iff (p := y)


/-- **The left singular ideal** of `R_214[X]` is its nilradical (the polynomials with nilpotent
coefficients).  If a coefficient `cᵢ` has `θ_{j+1} cᵢ ≠ 0`, take the witness `s` of
`R_214.exists_witness`: `p` is a nonzerodivisor of `B[X]`, `B = R_214 / ann s`, by McCoy
(`Polynomial.eq_zero_of_mul_eq_zero_of_smul`), so `ann p` misses the ideal `(s)` of `R_214[X]`. -/
theorem R_215_mem_singularIdeal_iff (prm : R_214.Param.{u}) (p : R_215 prm) :
    p ∈ singularIdeal (R_215 prm) ↔
      ∀ i, ∀ k : ℕ∞, R_214.θ prm k ((p : Polynomial (R_214 prm)).coeff i) = 0 := by
  constructor
  · intro hp
    by_contra hne
    obtain ⟨i, hi⟩ := not_forall.mp hne
    obtain ⟨k, hk⟩ := not_forall.mp hi
    obtain ⟨j, hj⟩ := R_214.exists_θ_succ_ne_zero prm hk
    obtain ⟨s0, hs0, hs⟩ := R_214.exists_witness prm j
    set s := algebraMap (R_214Base prm) (R_214 prm) s0
    rw [mem_singularIdeal, isEssential_iff_forall_ne_zero] at hp
    obtain ⟨q, hq0, hq⟩ := hp (Polynomial.C s : Polynomial (R_214 prm))
      (by rwa [Ne, Polynomial.C_eq_zero])
    rw [smul_eq_mul, mem_leftAnnihilator_singleton] at hq
    let Q : Polynomial (R_214 prm) := q
    let P : Polynomial (R_214 prm) := p
    change Q * Polynomial.C s * P = 0 at hq
    apply hq0
    change Q * Polynomial.C s = 0
    let I : Ideal (R_214 prm) := leftAnnihilator {s}
    have hmemI : ∀ t, Ideal.Quotient.mk I t = 0 ↔ t * s = 0 := fun t => by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact mem_leftAnnihilator_singleton
    have key := Polynomial.eq_zero_of_mul_eq_zero_of_smul
      (P.map (Ideal.Quotient.mk I)) ?_ (Q.map (Ideal.Quotient.mk I)) ?_
    · ext n
      have h1 := congrArg (fun q => AddMonoidAlgebra.coeff q n) key
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero, hmemI] at h1
      rw [Polynomial.coeff_mul_C, h1, Polynomial.coeff_zero]
    · intro r hr
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective r
      have h1 := congrArg (fun q => AddMonoidAlgebra.coeff q i) hr
      simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_map, smul_eq_mul, ← map_mul,
        Polynomial.coeff_zero, hmemI] at h1
      rw [hmemI]
      exact hs _ t hj (by linear_combination h1)
    · rw [← Polynomial.map_mul]
      ext n
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, hmemI]
      have h1 := congrArg (fun q => AddMonoidAlgebra.coeff q n) hq
      simp only [Polynomial.coeff_zero] at h1
      rw [show Q * Polynomial.C s * P = (P * Q) * Polynomial.C s by ring,
        Polynomial.coeff_mul_C] at h1
      exact h1
  · intro hp
    exact mem_singularIdeal_of_isNilpotent ((R_215_mem_nilpotents_iff prm p).mpr hp)

/-- `singularIdeal (R_215 prm)` as a set (`R_215_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_215_singularIdeal_eq (prm : R_215.Param.{u}) :
    (singularIdeal (R_215 prm) : Set (R_215 prm)) =
      {p : R_215 prm | ∀ i, ∀ k : ℕ∞, R_214.θ prm k ((p : Polynomial (R_214 prm)).coeff i) = 0} :=
  Set.ext fun y => R_215_mem_singularIdeal_iff (p := y)

/-- The right singular ideal of the commutative ring `R_215`, read off the left one
(`R_215_singularIdeal_eq`). -/
@[dart_ring_fact]
theorem R_215_singularIdeal_op_eq (prm : R_215.Param.{u}) :
    (singularIdeal (R_215 prm)ᵐᵒᵖ : Set (R_215 prm)ᵐᵒᵖ) = MulOpposite.op ''
      {p : R_215 prm | ∀ i, ∀ k : ℕ∞, R_214.θ prm k ((p : Polynomial (R_214 prm)).coeff i) = 0} :=
  coe_singularIdeal_op_eq _ (R_215_singularIdeal_eq prm)


end DartLean
