module

public import DartLean.Slop.Rings.R_53.Def
public import DartLean.Slop.ChainConditions.CompositionLengthTriangular
public import DartLean.Slop.ChainConditions.ZModLength
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import DartLean.Slop.Socle.LoewyJacobsonPower
public import DartLean.Slop.Dimension.FiniteRingComputations
public import DartLean.Slop.Socle.LoewyLength
public import DartLean.Slop.ChainConditions.UdimRingEquiv

@[expose] public section

namespace DartLean

/-- **DART's recorded cardinality `n` for `RING_000053`.** -/
@[dart_ring_fact]
theorem R_53_card_eq (prm : R_53.Param) : Cardinal.mk (R_53 prm) = prm.n := by
  rw [show (R_53 prm : Type) = ZMod prm.n from rfl, Cardinal.mk_fintype, ZMod.card]

/-- **DART's recorded (left) composition length `Ω(n)` for `RING_000053`.**  By Mathlib's CRT
decomposition `ZMod.equivPi` (no squarefreeness needed, unlike `R_9`), `R_53 = ∏ p ∈ n.primeFactors,
ZMod (p ^ n.factorization p)`, so `length_pi_ring_of_fintype` plus `length_zmod_pow_eq` on each
factor give `ℓ = ∑ p, n.factorization p`, which is `Ω(n)` on the nose
(`ArithmeticFunction.cardFactors_eq_sum_factorization`). -/
@[dart_ring_fact]
theorem R_53_length_eq (prm : R_53.Param) :
    Module.length (R_53 prm) (R_53 prm) = ArithmeticFunction.cardFactors prm.n := by
  have hn : prm.n ≠ 0 := by have := prm.one_lt; omega
  have hlen : Module.length (R_53 prm) (R_53 prm)
      = ∑ p : prm.n.primeFactors, (prm.n.factorization (p : ℕ) : ℕ∞) := by
    change Module.length (ZMod prm.n) (ZMod prm.n) = _
    rw [length_eq_of_ringEquiv (ZMod.equivPi prm.n hn), length_pi_ring_of_fintype]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact length_zmod_pow_eq p (prm.n.factorization p) (Nat.prime_of_mem_primeFactors p.property)
  rw [hlen, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization, Nat.cast_sum]
  exact Finset.sum_coe_sort prm.n.primeFactors (fun p => (prm.n.factorization p : ℕ∞))

/-- **DART's recorded right composition length `Ω(n)` for `RING_000053`**: `R_53` is commutative,
so this transports from the left. -/
@[dart_ring_fact]
theorem R_53_length_op_eq (prm : R_53.Param) :
    Module.length (R_53 prm)ᵐᵒᵖ (R_53 prm)ᵐᵒᵖ = ArithmeticFunction.cardFactors prm.n := by
  rw [length_op_eq_length, R_53_length_eq]

/-! ### Loewy length

`J(ℤ/(n)) = (rad n)` with `rad n = ∏_{p ∣ n} p`, so `Jᵐ = (rad nᵐ)` vanishes iff
`v_p(n) ≤ m` for every `p ∣ n`.  The Loewy length is therefore `e = max_p v_p(n)`. -/

/-- `n ∣ (rad n)ᵐ` iff every exponent of `n` is at most `m`. -/
theorem dvd_prod_primeFactors_pow_iff {n m : ℕ} (hn : n ≠ 0) :
    n ∣ (∏ p ∈ n.primeFactors, p) ^ m ↔ ∀ p ∈ n.primeFactors, n.factorization p ≤ m := by
  constructor
  · intro h p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hrad : (∏ q ∈ n.primeFactors, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
    have h1 : p ^ n.factorization p ∣ (∏ q ∈ n.primeFactors, q) ^ m :=
      (Nat.ordProj_dvd n p).trans h
    have h2 := (hp'.pow_dvd_iff_le_factorization (pow_ne_zero m hrad)).mp h1
    rw [Nat.factorization_pow, Nat.factorization_prod
      (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero)] at h2
    simp only [Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply, smul_eq_mul] at h2
    rw [Finset.sum_eq_single p (fun q hq hqp => by
        rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply,
          ite_eq_right hqp])
      (fun h => absurd hp h), hp'.factorization_self, mul_one] at h2
    exact h2
  · intro h
    rw [← Finset.prod_pow]
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p (h p hp)

namespace R_53

/-- The radical `∏_{p ∣ n} p`. -/
def rad (prm : R_53.Param) : ℕ := ∏ p ∈ prm.n.primeFactors, p

/-- The largest exponent `max_p v_p(n)`. -/
def maxExp (prm : R_53.Param) : ℕ := prm.n.primeFactors.sup prm.n.factorization

theorem n_ne_zero (prm : R_53.Param) : prm.n ≠ 0 := by have := prm.one_lt; omega

instance (prm : R_53.Param) : NeZero prm.n := ⟨n_ne_zero prm⟩

theorem primeFactors_nonempty (prm : R_53.Param) : prm.n.primeFactors.Nonempty := by
  obtain ⟨p, -, hp, -, -, hpn, -⟩ := prm.two_primes
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, n_ne_zero prm⟩⟩

theorem rad_pow_eq_zero_iff (prm : R_53.Param) (m : ℕ) :
    ((rad prm : ℕ) : ZMod prm.n) ^ m = 0 ↔ ∀ p ∈ prm.n.primeFactors, prm.n.factorization p ≤ m := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, rad, dvd_prod_primeFactors_pow_iff (n_ne_zero prm)]

theorem jacobson_eq (prm : R_53.Param) :
    Ring.jacobson (ZMod prm.n) = Ideal.span {((rad prm : ℕ) : ZMod prm.n)} := by
  apply le_antisymm
  · intro x hx
    have hnil : IsNilpotent x := by
      have : x ∈ (primeRadical (ZMod prm.n) : Set (ZMod prm.n)) := by
        rw [primeRadical_eq_jacobson_of_finite]; exact hx
      rw [primeRadical_eq_nilpotents_of_commRing] at this
      exact this
    obtain ⟨k, hk⟩ := hnil
    by_cases hx0 : x.val = 0
    · rw [ZMod.val_eq_zero] at hx0; rw [hx0]; exact zero_mem _
    have hdvd : prm.n ∣ x.val ^ k := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_pow, ZMod.natCast_zmod_val, hk]
    have hsub : prm.n.primeFactors ⊆ x.val.primeFactors := fun p hp => by
      have hp' := Nat.prime_of_mem_primeFactors hp
      exact Nat.mem_primeFactors.mpr ⟨hp', hp'.dvd_of_dvd_pow
        ((Nat.dvd_of_mem_primeFactors hp).trans hdvd), hx0⟩
    obtain ⟨q, hq⟩ := (Nat.prod_primeFactors_dvd_iff hx0).mpr hsub
    rw [Ideal.mem_span_singleton']
    refine ⟨(q : ZMod prm.n), ?_⟩
    rw [mul_comm, ← Nat.cast_mul, rad, ← hq, ZMod.natCast_zmod_val]
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro y
    have hnil : IsNilpotent ((rad prm : ℕ) : ZMod prm.n) :=
      ⟨maxExp prm, (rad_pow_eq_zero_iff prm _).mpr fun p hp => Finset.le_sup hp⟩
    exact (Commute.isNilpotent_mul_left (Commute.all y _) hnil).isUnit_one_add

theorem jacobson_pow_eq_bot_iff (prm : R_53.Param) (m : ℕ) :
    Ring.jacobson (ZMod prm.n) ^ m = ⊥ ↔
      ∀ p ∈ prm.n.primeFactors, prm.n.factorization p ≤ m := by
  rw [jacobson_eq, Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, rad_pow_eq_zero_iff]

theorem one_le_maxExp (prm : R_53.Param) : 1 ≤ maxExp prm := by
  obtain ⟨p, hp⟩ := primeFactors_nonempty prm
  refine le_trans ?_ (Finset.le_sup hp)
  exact (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) (n_ne_zero prm)
    (Nat.dvd_of_mem_primeFactors hp))

end R_53

/-- **`DIM_000007` for `RING_000053`: Loewy length `max_p v_p(n)`.** -/
@[dart_ring_fact]
theorem R_53_loewyLength_eq (prm : R_53.Param) :
    loewyLengthLeft (R_53 prm) = (R_53.maxExp prm : WithTop Ordinal) := by
  change loewyLengthLeft (ZMod prm.n) = _
  have h1 := R_53.one_le_maxExp prm
  have heq : R_53.maxExp prm = R_53.maxExp prm - 1 + 1 := by omega
  rw [heq]
  refine loewyLengthLeft_eq_succ_of_finite ?_ ?_
  · rw [← heq, R_53.jacobson_pow_eq_bot_iff]
    exact fun p hp => Finset.le_sup hp
  · rw [Ne, R_53.jacobson_pow_eq_bot_iff]
    intro h
    obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup _ (R_53.primeFactors_nonempty prm)
      prm.n.factorization
    have := h p hp
    rw [← hpe] at this
    change R_53.maxExp prm ≤ R_53.maxExp prm - 1 at this
    omega

/-- The right Loewy length of the commutative ring `R_53` is the left one (`R_53_loewyLength_eq`).
-/
@[dart_ring_fact]
theorem R_53_loewyLength_op_eq (prm : R_53.Param) :
    loewyLengthLeft (R_53 prm)ᵐᵒᵖ = (R_53.maxExp prm : WithTop Ordinal) :=
  (loewyLengthLeft_ringEquiv (RingEquiv.toOpposite (R_53 prm))).symm.trans (R_53_loewyLength_eq prm)

/-! ### Uniform dimension

`udim (ℤ/(n)) = ℓ(soc)`, and `soc = ann(J) = ann(rad n) = (n / rad n)`, which is isomorphic to
`R / ann(n / rad n) = R / J ≅ ℤ/(rad n)`, of length `Ω(rad n) = ω(n)`. -/

/-- `ℓ(ℤ/(m)) = Ω(m)` (the argument of `R_53_length_eq`, for any `m ≠ 0`). -/
theorem length_zmod_self_eq_cardFactors (m : ℕ) (hm : m ≠ 0) :
    Module.length (ZMod m) (ZMod m) = ArithmeticFunction.cardFactors m := by
  have hlen : Module.length (ZMod m) (ZMod m)
      = ∑ p : m.primeFactors, (m.factorization (p : ℕ) : ℕ∞) := by
    rw [length_eq_of_ringEquiv (ZMod.equivPi m hm), length_pi_ring_of_fintype]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact length_zmod_pow_eq p (m.factorization p) (Nat.prime_of_mem_primeFactors p.property)
  rw [hlen, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization, Nat.cast_sum]
  exact Finset.sum_coe_sort m.primeFactors (fun p => (m.factorization p : ℕ∞))

theorem cardFactors_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ArithmeticFunction.cardFactors (∏ p ∈ s, p) = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      ArithmeticFunction.cardFactors_mul (hs a (Finset.mem_insert_self a s)).ne_zero
        (Finset.prod_ne_zero_iff.mpr fun p hp => (hs p (Finset.mem_insert_of_mem hp)).ne_zero),
      ArithmeticFunction.cardFactors_apply_prime (hs a (Finset.mem_insert_self a s)),
      ih fun p hp => hs p (Finset.mem_insert_of_mem hp), add_comm]

namespace R_53

theorem rad_dvd (prm : R_53.Param) : rad prm ∣ prm.n := Nat.prod_primeFactors_dvd prm.n

theorem rad_ne_zero (prm : R_53.Param) : rad prm ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem mem_jacobson_iff (prm : R_53.Param) (x : ZMod prm.n) :
    x ∈ Ring.jacobson (ZMod prm.n) ↔ rad prm ∣ x.val := by
  rw [jacobson_eq, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨k, rfl⟩
    rw [mul_comm, ← ZMod.natCast_zmod_val k, ← Nat.cast_mul, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (rad_dvd prm)).mpr (dvd_mul_right _ _)
  · rintro ⟨q, hq⟩
    exact ⟨q, by rw [mul_comm, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]⟩

/-- `n / rad n`, generating the socle. -/
def cosoc (prm : R_53.Param) : ℕ := prm.n / rad prm

theorem rad_mul_cosoc (prm : R_53.Param) : rad prm * cosoc prm = prm.n :=
  Nat.mul_div_cancel' (rad_dvd prm)

theorem cosoc_pos (prm : R_53.Param) : 0 < cosoc prm :=
  Nat.div_pos (Nat.le_of_dvd (by have := prm.one_lt; omega) (rad_dvd prm))
    (Nat.pos_of_ne_zero (rad_ne_zero prm))

/-- `x · (n / rad n) = 0` iff `rad n ∣ x`. -/
theorem mul_cosoc_eq_zero_iff (prm : R_53.Param) (x : ZMod prm.n) :
    x * (cosoc prm : ZMod prm.n) = 0 ↔ rad prm ∣ x.val := by
  have h : x * (cosoc prm : ZMod prm.n) = ((x.val * cosoc prm : ℕ) : ZMod prm.n) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [h, ZMod.natCast_eq_zero_iff]
  have := Nat.mul_dvd_mul_iff_right (a := rad prm) (b := x.val) (cosoc_pos prm)
  rwa [rad_mul_cosoc] at this

/-- Membership in a principal ideal `(d)` of `ℤ/(n)`, `d ∣ n`. -/
theorem mem_span_natCast_iff (prm : R_53.Param) {d : ℕ} (hd : d ∣ prm.n) (x : ZMod prm.n) :
    x ∈ Ideal.span {(d : ZMod prm.n)} ↔ d ∣ x.val := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨k, rfl⟩
    rw [mul_comm, ← ZMod.natCast_zmod_val k, ← Nat.cast_mul, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff hd).mpr (dvd_mul_right _ _)
  · rintro ⟨q, hq⟩
    exact ⟨q, by rw [mul_comm, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]⟩

theorem mul_rad_eq_zero_iff (prm : R_53.Param) (x : ZMod prm.n) :
    x * (rad prm : ZMod prm.n) = 0 ↔ cosoc prm ∣ x.val := by
  have h : x * (rad prm : ZMod prm.n) = ((x.val * rad prm : ℕ) : ZMod prm.n) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [h, ZMod.natCast_eq_zero_iff]
  have := Nat.mul_dvd_mul_iff_right (a := cosoc prm) (b := x.val)
    (Nat.pos_of_ne_zero (rad_ne_zero prm))
  rwa [mul_comm (cosoc prm), rad_mul_cosoc] at this

theorem cosoc_dvd (prm : R_53.Param) : cosoc prm ∣ prm.n :=
  ⟨rad prm, by rw [mul_comm, rad_mul_cosoc]⟩

/-- **The socle of `ℤ/(n)` is `(n / rad n)`.** -/
theorem socle_eq (prm : R_53.Param) :
    Ring.socle (ZMod prm.n) = Ideal.span {(cosoc prm : ZMod prm.n)} := by
  ext x
  rw [mem_socle_iff_of_isArtinianRing, mem_span_natCast_iff prm (cosoc_dvd prm),
    ← mul_rad_eq_zero_iff]
  constructor
  · intro h
    rw [mul_comm]
    exact h _ (by rw [jacobson_eq]; exact Ideal.mem_span_singleton_self _)
  · intro h j hj
    rw [jacobson_eq, Ideal.mem_span_singleton'] at hj
    obtain ⟨k, rfl⟩ := hj
    rw [mul_assoc, mul_comm _ x, h, mul_zero]

theorem ker_castHom_rad (prm : R_53.Param) :
    RingHom.ker (ZMod.castHom (rad_dvd prm) (ZMod (rad prm))) = Ring.jacobson (ZMod prm.n) := by
  ext x
  rw [RingHom.mem_ker, mem_jacobson_iff, ZMod.castHom_apply, ZMod.cast_eq_val,
    ZMod.natCast_eq_zero_iff]

theorem length_quotient_jacobson (prm : R_53.Param) :
    Module.length (ZMod prm.n) (ZMod prm.n ⧸ Ring.jacobson (ZMod prm.n))
      = prm.n.primeFactors.card := by
  have : RingHomSurjective (Ideal.Quotient.mk (Ring.jacobson (ZMod prm.n))) :=
    ⟨Ideal.Quotient.mk_surjective⟩
  let f : (ZMod prm.n ⧸ Ring.jacobson (ZMod prm.n)) →ₛₗ[Ideal.Quotient.mk
      (Ring.jacobson (ZMod prm.n))] (ZMod prm.n ⧸ Ring.jacobson (ZMod prm.n)) :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl }
  rw [length_eq_of_semilinear f Function.bijective_id]
  have : NeZero (rad prm) := ⟨rad_ne_zero prm⟩
  have e : (ZMod prm.n ⧸ Ring.jacobson (ZMod prm.n)) ≃+* ZMod (rad prm) :=
    (Ideal.quotEquivOfEq (ker_castHom_rad prm).symm).trans
      (RingHom.quotientKerEquivOfSurjective (ZMod.castHom_surjective (rad_dvd prm)))
  rw [length_eq_of_ringEquiv e, length_zmod_self_eq_cardFactors _ (rad_ne_zero prm), rad,
    cardFactors_prod_primes _ fun p hp => Nat.prime_of_mem_primeFactors hp]

theorem length_socle (prm : R_53.Param) :
    Module.length (ZMod prm.n) (Ring.socle (ZMod prm.n)) = prm.n.primeFactors.card := by
  let f := LinearMap.toSpanSingleton (ZMod prm.n) (ZMod prm.n) (cosoc prm : ZMod prm.n)
  have hker : LinearMap.ker f = Ring.jacobson (ZMod prm.n) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_cosoc_eq_zero_iff,
      mem_jacobson_iff]
  have hrange : Ring.socle (ZMod prm.n) = LinearMap.range f := by
    rw [socle_eq, ← LinearMap.span_singleton_eq_range]
  rw [hrange, ← (f.quotKerEquivRange).length_eq, (Submodule.quotEquivOfEq _ _ hker).length_eq,
    length_quotient_jacobson]

end R_53

/-- **`DIM_000006` for `RING_000053`: uniform dimension `ω(n)`**, the number of distinct prime
divisors of `n`. -/
@[dart_ring_fact]
theorem R_53_udim_eq (prm : R_53.Param) :
    udim (R_53 prm) (R_53 prm) = prm.n.primeFactors.card := by
  change udim (ZMod prm.n) (ZMod prm.n) = _
  exact udim_self_eq_of_length_socle (R_53.length_socle prm)

/-- The right uniform dimension of the commutative ring `R_53` is the left one (`R_53_udim_eq`). -/
@[dart_ring_fact]
theorem R_53_udim_op_eq (prm : R_53.Param) :
    udim (R_53 prm)ᵐᵒᵖ (R_53 prm)ᵐᵒᵖ = prm.n.primeFactors.card :=
  (udim_ringEquiv (RingEquiv.toOpposite (R_53 prm))).symm.trans (R_53_udim_eq prm)

end DartLean
