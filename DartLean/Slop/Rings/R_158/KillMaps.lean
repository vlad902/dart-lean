module

public import DartLean.Slop.Rings.R_158.Def
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section

namespace DartLean

open MvPolynomial

/-! # Ring maps out of the progression-free polynomial ring `R_158`

* `R_158.lift v hv`: any assignment `v : ℤ → T` of the variables in a commutative `ℚ`-algebra with
  `v z · v (z+a) · v (z+2a) = 0` for every progression descends to `R_158 →+* T`.
* `R_158.piS T hT`: for a progression-free `T ⊆ ℤ`, kill every variable outside `T`
  (`R_158 → ℚ[xᵢ : i ∈ ℤ]`, a domain).  These maps are jointly injective
  (`eq_zero_of_forall_piS`), already over finite `T` (`exists_finset_piS_ne_zero`), and are
  compatible with shrinking `T` (`killOutside_piS`).
* `R_158.exists_surjective`: every countable commutative `ℚ`-algebra is a quotient of `R_158`
  (send `x_{3^k}` to the `k`-th element of an enumeration, every other variable to `0`; the powers
  of `3` form a progression-free set, `progressionFree_pow3`). -/

theorem ProgressionFree.mono {T T' : Set ℤ} (h : T ⊆ T') (hT' : ProgressionFree T') :
    ProgressionFree T := fun z a ha ⟨h1, h2, h3⟩ => hT' z a ha ⟨h h1, h h2, h h3⟩

/-- The generator of `R_158Ideal` attached to a progression, as a product of variables. -/
theorem monomial_gen_eq (z a : ℤ) :
    (monomial (Finsupp.single z 1 + Finsupp.single (z + a) 1 + Finsupp.single (z + 2 * a) 1)
      (1 : ℚ) : MvPolynomial ℤ ℚ) = X z * X (z + a) * X (z + 2 * a) := by
  simp [X, monomial_mul_monomial]

namespace R_158

theorem R_158Ideal_le_ker_aeval {T : Type*} [CommRing T] [Algebra ℚ T] (v : ℤ → T)
    (hv : ∀ z a : ℤ, 0 < a → v z * v (z + a) * v (z + 2 * a) = 0) :
    R_158Ideal ≤ RingHom.ker (aeval v : MvPolynomial ℤ ℚ →ₐ[ℚ] T).toRingHom := by
  rw [R_158Ideal, Ideal.span_le]
  rintro _ ⟨g, ⟨z, a, ha, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]
  dsimp only
  rw [monomial_gen_eq]
  simp [hv z a ha]

/-- An assignment of the variables killing every progression monomial descends to `R_158`. -/
noncomputable def lift {T : Type*} [CommRing T] [Algebra ℚ T] (v : ℤ → T)
    (hv : ∀ z a : ℤ, 0 < a → v z * v (z + a) * v (z + 2 * a) = 0) : R_158 →+* T :=
  Ideal.Quotient.lift R_158Ideal (aeval v : MvPolynomial ℤ ℚ →ₐ[ℚ] T).toRingHom
    fun _ hg => R_158Ideal_le_ker_aeval v hv hg

theorem lift_mk {T : Type*} [CommRing T] [Algebra ℚ T] (v : ℤ → T)
    (hv : ∀ z a : ℤ, 0 < a → v z * v (z + a) * v (z + 2 * a) = 0) (f : MvPolynomial ℤ ℚ) :
    lift v hv (mk f) = aeval v f :=
  Ideal.Quotient.lift_mk _ _ _

theorem lift_x {T : Type*} [CommRing T] [Algebra ℚ T] (v : ℤ → T)
    (hv : ∀ z a : ℤ, 0 < a → v z * v (z + a) * v (z + 2 * a) = 0) (i : ℤ) :
    lift v hv (x i) = v i := by
  rw [x, lift_mk, aeval_X]

/-- Kill every variable outside the progression-free set `T`. -/
noncomputable def piS (T : Set ℤ) (hT : ProgressionFree T) : R_158 →+* MvPolynomial ℤ ℚ :=
  Ideal.Quotient.lift R_158Ideal (killOutside T).toRingHom
    fun _ hg => R_158Ideal_le_ker_killOutside hT hg

theorem piS_mk (T : Set ℤ) (hT : ProgressionFree T) (f : MvPolynomial ℤ ℚ) :
    piS T hT (mk f) = killOutside T f :=
  Ideal.Quotient.lift_mk _ _ _

open Classical in
theorem piS_x (T : Set ℤ) (hT : ProgressionFree T) (i : ℤ) :
    piS T hT (x i) = if i ∈ T then X i else 0 := by
  rw [x, piS_mk, killOutside, aeval_X]

theorem piS_x_of_mem {T : Set ℤ} (hT : ProgressionFree T) {i : ℤ} (hi : i ∈ T) :
    piS T hT (x i) = X i := by
  classical
  simp [piS_x, hi]

theorem piS_x_of_notMem {T : Set ℤ} (hT : ProgressionFree T) {i : ℤ} (hi : i ∉ T) :
    piS T hT (x i) = 0 := by
  classical
  simp [piS_x, hi]

theorem killOutside_killOutside {T T' : Set ℤ} (h : T ⊆ T') (f : MvPolynomial ℤ ℚ) :
    killOutside T (killOutside T' f) = killOutside T f := by
  classical
  have : (killOutside T).comp (killOutside T') = killOutside T := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, killOutside, aeval_X]
    by_cases hi : i ∈ T
    · simp [hi, h hi]
    · by_cases hi' : i ∈ T'
      · simp [hi, hi']
      · simp [hi, hi']
  exact congrArg (fun φ : MvPolynomial ℤ ℚ →ₐ[ℚ] MvPolynomial ℤ ℚ => φ f) this

/-- Shrinking the set of surviving variables. -/
theorem killOutside_piS {T T' : Set ℤ} (hT : ProgressionFree T) (hT' : ProgressionFree T')
    (h : T ⊆ T') (r : R_158) : killOutside T (piS T' hT' r) = piS T hT r := by
  obtain ⟨f, rfl⟩ := mk_surjective r
  rw [piS_mk, piS_mk, killOutside_killOutside h]

theorem ker_piS_mono {T T' : Set ℤ} (hT : ProgressionFree T) (hT' : ProgressionFree T')
    (h : T ⊆ T') : RingHom.ker (piS T' hT') ≤ RingHom.ker (piS T hT) := fun r hr => by
  rw [RingHom.mem_ker] at hr ⊢
  rw [← killOutside_piS hT hT' h, hr, map_zero]

/-- The constant term survives every `piS`. -/
theorem constantCoeff_piS (T : Set ℤ) (hT : ProgressionFree T) (r : R_158) :
    constantCoeff (piS T hT r) = constantCoeffQuot r := by
  classical
  obtain ⟨f, rfl⟩ := mk_surjective r
  rw [piS_mk, constantCoeffQuot_mk]
  have : (constantCoeff : MvPolynomial ℤ ℚ →+* ℚ).comp (killOutside T).toRingHom =
      constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [killOutside]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, killOutside,
        aeval_X, constantCoeff_X]
      split_ifs <;> simp
  exact congrArg (fun φ : MvPolynomial ℤ ℚ →+* ℚ => φ f) this

/-- **Joint injectivity over finite progression-free sets.** -/
theorem exists_finset_piS_ne_zero {r : R_158} (hr : r ≠ 0) :
    ∃ V : Finset ℤ, ∃ hV : ProgressionFree (V : Set ℤ), piS V hV r ≠ 0 := by
  obtain ⟨f, rfl⟩ := mk_surjective r
  have hf : f ∉ R_158Ideal := fun h => hr (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  rw [mem_R_158Ideal_iff] at hf
  push Not at hf
  obtain ⟨m, hmf, hm⟩ := hf
  have hV : ProgressionFree (m.support : Set ℤ) := by
    rintro z a ha ⟨h1, h2, h3⟩
    simp only [Finset.mem_coe, Finsupp.mem_support_iff] at h1 h2 h3
    refine hm _ ⟨z, a, ha, rfl⟩ ?_
    intro i
    simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply]
    by_cases h1' : i = z
    · rw [h1']
      simp [show z ≠ z + a from by omega, show z ≠ z + 2 * a from by omega]
      omega
    · by_cases h2' : i = z + a
      · rw [h2']
        simp [show z + a ≠ z from by omega, show z + a ≠ z + 2 * a from by omega]
        omega
      · by_cases h3' : i = z + 2 * a
        · rw [h3']
          simp [show z + 2 * a ≠ z from by omega, show z + 2 * a ≠ z + a from by omega]
          omega
        · simp [h1', h2', h3']
  refine ⟨m.support, hV, fun hzero => ?_⟩
  rw [piS_mk] at hzero
  have hc := coeff_killOutside (m.support : Set ℤ) f m (by simp)
  rw [hzero] at hc
  simp only [AddMonoidAlgebra.coeff_zero] at hc
  exact (Finsupp.mem_support_iff.mp hmf) hc.symm

theorem eq_zero_of_forall_piS {r : R_158}
    (h : ∀ (V : Finset ℤ) (hV : ProgressionFree (V : Set ℤ)), piS V hV r = 0) : r = 0 := by
  by_contra hr
  obtain ⟨V, hV, hne⟩ := exists_finset_piS_ne_zero hr
  exact hne (h V hV)

theorem eq_of_forall_piS {r s : R_158}
    (h : ∀ (V : Finset ℤ) (hV : ProgressionFree (V : Set ℤ)), piS V hV r = piS V hV s) :
    r = s :=
  sub_eq_zero.mp (eq_zero_of_forall_piS fun V hV => by rw [map_sub, h V hV, sub_self])

/-- If `s · a = 0` and `a` survives `piS T'`, then `s` dies under `piS T` for every `T ⊆ T'`. -/
theorem piS_eq_zero_of_mul_eq_zero {T T' : Set ℤ} (hT : ProgressionFree T)
    (hT' : ProgressionFree T') (h : T ⊆ T') {s a : R_158} (hsa : s * a = 0)
    (ha : piS T' hT' a ≠ 0) : piS T hT s = 0 := by
  have h1 : piS T' hT' s * piS T' hT' a = 0 := by rw [← map_mul, hsa, map_zero]
  have h2 : piS T' hT' s = 0 := (mul_eq_zero.mp h1).resolve_right ha
  rw [← killOutside_piS hT hT' h, h2, map_zero]

/-! ### Every countable `ℚ`-algebra is a quotient of `R_158` -/

/-- The powers of `3`. -/
def pow3 : Set ℤ := {i | ∃ k : ℕ, i = 3 ^ k}

theorem progressionFree_pow3 : ProgressionFree pow3 := by
  rintro z a ha ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩
  have hij : (3 : ℤ) ^ i < 3 ^ j := by rw [← hi, ← hj]; omega
  have hjk : (3 : ℤ) ^ j < 3 ^ k := by rw [← hj, ← hk]; omega
  have hjk' : j < k := (pow_lt_pow_iff_right₀ (by norm_num)).mp hjk
  have h3 : (3 : ℤ) ^ (j + 1) ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hjk'
  rw [pow_succ] at h3
  have hpos : (0 : ℤ) < 3 ^ i := by positivity
  omega

open Classical in
/-- **Every countable commutative `ℚ`-algebra is a homomorphic image of `R_158`.** -/
theorem exists_surjective (A : Type*) [CommRing A] [Algebra ℚ A] [Countable A] [Nonempty A] :
    ∃ f : R_158 →+* A, Function.Surjective f := by
  obtain ⟨g, hg⟩ := exists_surjective_nat A
  let v : ℤ → A := fun i => if i ∈ pow3 then g (Nat.log 3 i.toNat) else 0
  have hv : ∀ z a : ℤ, 0 < a → v z * v (z + a) * v (z + 2 * a) = 0 := by
    intro z a ha
    by_cases h1 : z ∈ pow3
    · by_cases h2 : z + a ∈ pow3
      · by_cases h3 : z + 2 * a ∈ pow3
        · exact absurd ⟨h1, h2, h3⟩ (progressionFree_pow3 z a ha)
        · simp [v, h3]
      · simp [v, h2]
    · simp [v, h1]
  refine ⟨lift v hv, fun y => ?_⟩
  obtain ⟨k, rfl⟩ := hg y
  refine ⟨x (3 ^ k), ?_⟩
  rw [lift_x]
  have hmem : ((3 : ℤ) ^ k) ∈ pow3 := ⟨k, rfl⟩
  have htn : ((3 : ℤ) ^ k).toNat = 3 ^ k := by
    rw [show ((3 : ℤ) ^ k) = ((3 ^ k : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
  simp only [v, hmem, ite_true, htn, Nat.log_pow (by norm_num : 1 < 3)]

/-! ### Zero divisors surviving localization at `ker (piS T)` -/

/-- The prime `ker (piS T)` of `R_158` (the target of `piS T` is a domain). -/
noncomputable def pt (T : Set ℤ) (hT : ProgressionFree T) : PrimeSpectrum R_158 :=
  ⟨RingHom.ker (piS T hT), RingHom.ker_isPrime _⟩

theorem algebraMap_localization_ne_zero {T T' : Set ℤ} (hT : ProgressionFree T)
    (hT' : ProgressionFree T') (h : T ⊆ T') {a : R_158} (ha : piS T' hT' a ≠ 0) :
    algebraMap R_158 (Localization.AtPrime (pt T hT).asIdeal) a ≠ 0 := by
  intro hc
  obtain ⟨⟨m, hm⟩, hma⟩ := (IsLocalization.map_eq_zero_iff
    (S := Localization.AtPrime (pt T hT).asIdeal) (pt T hT).asIdeal.primeCompl a).mp hc
  exact hm (RingHom.mem_ker.mpr (piS_eq_zero_of_mul_eq_zero hT hT' h hma ha))

/-- If `a b = 0` with `a` surviving some `piS Ta` and `b` some `piS Tb`, `Ta, Tb ⊇ T`, then the
localization of `R_158` at `ker (piS T)` is not a domain. -/
theorem not_isDomain_localization {T Ta Tb : Set ℤ} (hT : ProgressionFree T)
    (hTa : ProgressionFree Ta) (hTb : ProgressionFree Tb) (hsa : T ⊆ Ta) (hsb : T ⊆ Tb)
    {a b : R_158} (hab : a * b = 0) (ha : piS Ta hTa a ≠ 0) (hb : piS Tb hTb b ≠ 0) :
    ¬ IsDomain (Localization.AtPrime (pt T hT).asIdeal) := by
  intro hdom
  have h0 : algebraMap R_158 (Localization.AtPrime (pt T hT).asIdeal) a *
      algebraMap R_158 (Localization.AtPrime (pt T hT).asIdeal) b = 0 := by
    rw [← map_mul, hab, map_zero]
  rcases mul_eq_zero.mp h0 with h | h
  · exact algebraMap_localization_ne_zero hT hTa hsa ha h
  · exact algebraMap_localization_ne_zero hT hTb hsb hb h

end R_158

end DartLean
