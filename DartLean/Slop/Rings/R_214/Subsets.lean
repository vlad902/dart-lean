module

public import DartLean.Slop.Rings.R_214.ZeroDivisors
public import DartLean.Slop.Annihilators.CommAlgebraSubsets
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

namespace DartLean

universe u

/-- **The maximal ideal of `RING_000214`** is the extension of `m_214 = (x₁, x₂, …)`: `R_214` is
the localization of `R_0` at that prime. -/
@[dart_ring_fact]
theorem R_214_maximalIdeal_eq (prm : R_214.Param.{u}) :
    IsLocalRing.maximalIdeal (R_214 prm) =
      Ideal.map (algebraMap (R_214Base prm) (R_214 prm)) (m_214 prm) :=
  (IsLocalization.AtPrime.map_eq_maximalIdeal (m_214 prm) (R_214 prm)).symm

@[dart_ring_fact]
theorem R_214_units_eq (prm : R_214.Param) :
    units (R_214 prm) = (IsLocalRing.maximalIdeal (R_214 prm) : Set (R_214 prm))ᶜ :=
  units_eq_compl_maximalIdeal (R_214 prm)

/-- **The Jacobson radical of `RING_000214`** is its maximal ideal, the extension of `m_214`. -/
@[dart_ring_fact]
theorem R_214_jacobson_eq (prm : R_214.Param.{u}) :
    Ring.jacobson (R_214 prm) = Ideal.map (algebraMap (R_214Base prm) (R_214 prm)) (m_214 prm) :=
  (IsLocalRing.ringJacobson_eq_maximalIdeal (R_214 prm)).trans (R_214_maximalIdeal_eq prm)

/-- **Nilpotents** of `RING_000214`: the elements killed by every `K[T]`-point
`θ_k : x_n ↦ T (n ≤ k), 0 (n > k)`, `k ∈ ℕ∞` — i.e. the intersection of the primes
`Q_k = ker θ_k`, which every prime of `R_214` contains one of (`R_214.exists_Q_le`).
(This set is nonzero: `(x₁ - x₂) x₃` squares to `0`.) -/
theorem R_214_mem_nilpotents_iff (prm : R_214.Param.{u}) (x : R_214 prm) :
    x ∈ nilpotents (R_214 prm) ↔ ∀ k : ℕ∞, R_214.θ prm k x = 0 := by
  constructor
  · intro hx k
    exact (hx.map (R_214.θ prm k)).eq_zero
  · intro hx
    change IsNilpotent x
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro p hp
    have : p.IsPrime := hp
    obtain ⟨k, hk⟩ := R_214.exists_Q_le prm p
    exact hk (RingHom.mem_ker.mpr (hx k))

/-- `nilpotents (R_214 prm)` as a set (`R_214_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_214_nilpotents_eq (prm : R_214.Param.{u}) :
    (nilpotents (R_214 prm) : Set (R_214 prm)) = {x : R_214 prm | ∀ k : ℕ∞, R_214.θ prm k x = 0} :=
  Set.ext fun y => R_214_mem_nilpotents_iff (x := y)

/-- **The prime radical** (`SUBSET_000011`) of `RING_000214`: the nilpotent elements. -/
theorem R_214_mem_primeRadical_iff (prm : R_214.Param.{u}) (x : R_214 prm) :
    x ∈ primeRadical (R_214 prm) ↔ ∀ k : ℕ∞, R_214.θ prm k x = 0 := by
  rw [← SetLike.mem_coe, primeRadical_eq_nilpotents_of_commRing]
  exact R_214_mem_nilpotents_iff prm x

/-- `primeRadical (R_214 prm)` as a set (`R_214_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_214_primeRadical_eq (prm : R_214.Param.{u}) :
    (primeRadical (R_214 prm) : Set (R_214 prm)) =
      {x : R_214 prm | ∀ k : ℕ∞, R_214.θ prm k x = 0} :=
  Set.ext fun y => R_214_mem_primeRadical_iff (x := y)

/-- **Zero divisors** of `RING_000214`: the union of the minimal primes `Q_k = ker θ_k`,
`1 ≤ k < ∞` (`Q_∞` adds nothing: an element involves finitely many `xₙ`).  An element killed by
`g ≠ 0` lies in one `Q_{k+1}` by the shift recursion `R_214.zd_aux`; conversely each `Q_{k+1}` is
a minimal prime (`R_214.Q_mem_minimalPrimes`). -/
theorem R_214_mem_zeroDivisors_iff (prm : R_214.Param.{u}) (x : R_214 prm) :
    x ∈ zeroDivisors (R_214 prm) ↔ ∃ k : ℕ, R_214.θ prm ((k + 1 : ℕ) : ℕ∞) x = 0 := by
  constructor
  · intro hx
    obtain ⟨g, hg0, hg⟩ := notMem_nonZeroDivisors_iff_right.mp hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (m_214 prm).primeCompl x
    obtain ⟨N, hN⟩ := R_214.exists_σ_iterate_mem prm a
    have hag : algebraMap (R_214Base prm) (R_214 prm) a * g = 0 := by
      rw [← IsLocalization.mk'_spec (R_214 prm) a s, mul_right_comm, mul_comm _ g, hg0, zero_mul]
    obtain ⟨k, hk⟩ := R_214.zd_aux prm N {a} (by simpa using hN) g hg (by simpa using hag)
    exact ⟨k, (R_214.θ_mk'_eq_zero_iff prm _ a s).mpr (hk a rfl)⟩
  · rintro ⟨k, hk⟩
    exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes (RingHom.mem_ker.mpr hk)
      (R_214.Q_mem_minimalPrimes prm k)

/-- `zeroDivisors (R_214 prm)` as a set (`R_214_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_214_zeroDivisors_eq (prm : R_214.Param.{u}) :
    (zeroDivisors (R_214 prm) : Set (R_214 prm)) =
      {x : R_214 prm | ∃ k : ℕ, R_214.θ prm ((k + 1 : ℕ) : ℕ∞) x = 0} :=
  Set.ext fun y => R_214_mem_zeroDivisors_iff (x := y)

/-- **The left singular ideal** of `RING_000214` is its nilradical: nilpotents are singular in a
commutative ring, and an element with `θ_{j+1} z ≠ 0` acts injectively on the nonzero ideal
`R s` of `R_214.exists_witness`, so its annihilator is not essential. -/
theorem R_214_mem_singularIdeal_iff (prm : R_214.Param.{u}) (x : R_214 prm) :
    x ∈ singularIdeal (R_214 prm) ↔ ∀ k : ℕ∞, R_214.θ prm k x = 0 := by
  constructor
  · intro hx
    by_contra hne
    obtain ⟨k, hk⟩ := not_forall.mp hne
    obtain ⟨j, hj⟩ := R_214.exists_θ_succ_ne_zero prm hk
    obtain ⟨s, hs0, hs⟩ := R_214.exists_witness prm j
    rw [mem_singularIdeal, isEssential_iff_forall_ne_zero] at hx
    obtain ⟨t, ht0, ht⟩ := hx _ hs0
    rw [smul_eq_mul, mem_leftAnnihilator_singleton] at ht
    exact ht0 (hs x t hj ht)
  · intro hx
    exact mem_singularIdeal_of_isNilpotent ((R_214_mem_nilpotents_iff prm x).mpr hx)

/-- `singularIdeal (R_214 prm)` as a set (`R_214_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_214_singularIdeal_eq (prm : R_214.Param.{u}) :
    (singularIdeal (R_214 prm) : Set (R_214 prm)) =
      {x : R_214 prm | ∀ k : ℕ∞, R_214.θ prm k x = 0} :=
  Set.ext fun y => R_214_mem_singularIdeal_iff (x := y)

/-- The right singular ideal of the commutative ring `R_214`, read off the left one
(`R_214_singularIdeal_eq`). -/
@[dart_ring_fact]
theorem R_214_singularIdeal_op_eq (prm : R_214.Param.{u}) :
    (singularIdeal (R_214 prm)ᵐᵒᵖ : Set (R_214 prm)ᵐᵒᵖ) = MulOpposite.op ''
      {x : R_214 prm | ∀ k : ℕ∞, R_214.θ prm k x = 0} :=
  coe_singularIdeal_op_eq _ (R_214_singularIdeal_eq prm)

end DartLean
