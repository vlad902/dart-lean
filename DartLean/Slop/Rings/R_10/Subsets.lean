module

public import DartLean.Slop.Rings.R_10.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.Rings.R_10.P_generated

@[expose] public section

namespace DartLean

/-- **DART's `SUBSET_000001`** (Jacobson radical) for `RING_000010`: `(p)/(pᵏ)`, the maximal
ideal of the local ring `R_10`. -/
@[dart_ring_fact]
theorem R_10_jacobson_eq (prm : R_10.Param) :
    Ring.jacobson (R_10 prm) = Ideal.span {(prm.p : R_10 prm)} := by
  have hpv : PreValuationRing (R_10 prm) := preValuationRing_zmod_pow prm.prime prm.k
  have hloc : IsLocalRing (R_10 prm) := inferInstance
  have hpnu : ¬ IsUnit (prm.p : R_10 prm) := by
    intro hu
    have h0 : (prm.p : R_10 prm) ^ prm.k = 0 := by
      change ((prm.p : ℕ) : ZMod (prm.p ^ prm.k)) ^ prm.k = 0
      rw [← Nat.cast_pow, ZMod.natCast_self]
    exact not_isUnit_zero (h0 ▸ hu.pow prm.k)
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal (R_10 prm)]
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_span_singleton]
  have hxval : ((x.val : ℕ) : R_10 prm) = x := ZMod.natCast_rightInverse x
  have hone_lt_k : 0 < prm.k := lt_trans Nat.zero_lt_one prm.one_lt_k
  constructor
  · intro hx
    have hnu : ¬ IsUnit ((x.val : ℕ) : R_10 prm) := by rw [hxval]; exact hx
    have hdvd : prm.p ∣ x.val :=
      not_not.mp (fun h => hnu (ZMod.isUnit_natCast_iff_not_dvd_pow prm.prime hone_lt_k |>.mpr h))
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨(m : R_10 prm), ?_⟩
    rw [← hxval, hm]
    push_cast
    ring
  · rintro ⟨c, rfl⟩ hu'
    exact hpnu (isUnit_of_mul_isUnit_left hu')

/-- **DART's `SUBSET_000004`** (idempotents) for `RING_000010`: `{0, 1}` — a local ring has no
nontrivial idempotents. -/
@[dart_ring_fact]
theorem R_10_idempotents_eq (prm : R_10.Param) : idempotents (R_10 prm) = {0, 1} := by
  have hpv : PreValuationRing (R_10 prm) := preValuationRing_zmod_pow prm.prime prm.k
  have hloc : IsLocalRing (R_10 prm) := inferInstance
  dsimp only [idempotents]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    exact IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing hx
  · rintro (rfl | rfl)
    · simp [IsIdempotentElem]
    · simp [IsIdempotentElem]

/-- **Nilpotents** of `ℤ/(pᵏ)`: the ideal `(p)`. -/
@[dart_ring_fact]
theorem R_10_nilpotents_eq (prm : R_10.Param) :
    nilpotents (R_10 prm) = (Ideal.span {(prm.p : R_10 prm)} : Set (R_10 prm)) := by
  have : Finite (R_10 prm) := by
    have : NeZero (prm.p ^ prm.k) := ⟨by have := prm.one_lt_pow; omega⟩
    change Finite (ZMod (prm.p ^ prm.k))
    infer_instance
  have : IsArtinianRing (R_10 prm) := IsArtinianRing.of_finite (R_10 prm) (R_10 prm)
  have h : (nilradical (R_10 prm) : Set (R_10 prm)) = ↑(Ideal.span {(prm.p : R_10 prm)}) := by
    rw [← R_10_jacobson_eq, Ring.jacobson_eq_nilradical_of_krullDimLE_zero]
  rw [← h]
  ext x
  simp only [nilpotents, Set.mem_ofPred_eq, SetLike.mem_coe, mem_nilradical]

/-- The prime radical of `R_10`: its nilpotents, `R_10` being 2-primal (`T_100030`). -/
@[dart_ring_fact]
theorem R_10_primeRadical_eq (prm : R_10.Param) :
    (primeRadical (R_10 prm) : Set (R_10 prm)) =
      (Ideal.span {(prm.p : R_10 prm)} : Set (R_10 prm)) :=
  (T_100030 (P_34_R_10 prm)).trans (R_10_nilpotents_eq prm)

@[dart_ring_fact]
theorem R_10_units_eq (prm : R_10.Param) : units (R_10 prm) = {x | ¬ prm.p ∣ (x : ZMod (prm.p ^ prm.k)).val} := by
  ext x
  exact isUnit_zmod_pow_iff prm.prime (by have := prm.one_lt_k; omega) x

@[dart_ring_fact]
theorem R_10_zeroDivisors_eq (prm : R_10.Param) :
    zeroDivisors (R_10 prm) = {x | prm.p ∣ (x : ZMod (prm.p ^ prm.k)).val} := by
  have : NeZero (prm.p ^ prm.k) := ⟨pow_ne_zero _ prm.prime.ne_zero⟩
  have : Finite (R_10 prm) := inferInstanceAs (Finite (ZMod (prm.p ^ prm.k)))
  rw [zeroDivisors_eq_compl_units_of_finite, R_10_units_eq]
  ext x
  exact not_not

theorem R_10_finite (prm : R_10.Param) : Finite (R_10 prm) := by
  have : NeZero (prm.p ^ prm.k) := ⟨pow_ne_zero _ prm.prime.ne_zero⟩
  exact inferInstanceAs (Finite (ZMod (prm.p ^ prm.k)))

/-- `p * x = 0` in `ℤ/(pᵏ)` iff `x` is a multiple of `pᵏ⁻¹`. -/
theorem R_10_p_mul_eq_zero_iff (prm : R_10.Param) (x : R_10 prm) :
    (prm.p : R_10 prm) * x = 0 ↔ x ∈ Ideal.span {(prm.p : R_10 prm) ^ (prm.k - 1)} := by
  have hk : prm.k - 1 + 1 = prm.k := Nat.sub_add_cancel (by have := prm.one_lt_k; omega)
  have hxval : ((x.val : ℕ) : R_10 prm) = x := ZMod.natCast_rightInverse x
  rw [Ideal.mem_span_singleton']
  constructor
  · intro h
    rw [← hxval, ← Nat.cast_mul] at h
    have hd : prm.p ^ prm.k ∣ prm.p * x.val := (ZMod.natCast_eq_zero_iff _ _).mp h
    have hd' : prm.p * prm.p ^ (prm.k - 1) ∣ prm.p * x.val := by rwa [← pow_succ', hk]
    obtain ⟨m, hm⟩ := (Nat.mul_dvd_mul_iff_left prm.prime.pos).mp hd'
    refine ⟨(m : R_10 prm), ?_⟩
    rw [← hxval, hm]
    push_cast
    ring
  · rintro ⟨c, rfl⟩
    have h0 : (prm.p : R_10 prm) ^ prm.k = 0 := by
      change ((prm.p : ℕ) : ZMod (prm.p ^ prm.k)) ^ prm.k = 0
      rw [← Nat.cast_pow, ZMod.natCast_self]
    calc (prm.p : R_10 prm) * (c * (prm.p : R_10 prm) ^ (prm.k - 1))
        = c * (prm.p : R_10 prm) ^ (prm.k - 1 + 1) := by ring
      _ = 0 := by rw [hk, h0, mul_zero]

/-- **`SUB_8`**: the socle of `ℤ/(pᵏ)` is `(pᵏ⁻¹)`. -/
@[dart_ring_fact]
theorem R_10_socle_eq (prm : R_10.Param) :
    Ring.socle (R_10 prm) = Ideal.span {(prm.p : R_10 prm) ^ (prm.k - 1)} := by
  have := R_10_finite prm
  ext x
  rw [mem_socle_iff_of_finite, R_10_jacobson_eq, ← R_10_p_mul_eq_zero_iff]
  constructor
  · intro h
    simpa using h (prm.p : R_10 prm) (Ideal.subset_span rfl)
  · intro h j hj
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hj
    rw [mul_assoc, h, mul_zero]

/-- The right socle of the commutative ring `R_10`, read off the left one (`R_10_socle_eq`). -/
@[dart_ring_fact]
theorem R_10_socle_op_eq (prm : R_10.Param) :
    (Ring.socle (R_10 prm)ᵐᵒᵖ : Set (R_10 prm)ᵐᵒᵖ) = MulOpposite.op ''
      (Ideal.span {(prm.p : R_10 prm) ^ (prm.k - 1)} : Set (R_10 prm)) :=
  coe_socle_op_eq _ (congrArg SetLike.coe (R_10_socle_eq prm))

/-- **`SUB_6`**: the left singular ideal of `ℤ/(pᵏ)` is `(p)`. -/
@[dart_ring_fact]
theorem R_10_singularIdeal_eq (prm : R_10.Param) :
    (singularIdeal (R_10 prm) : Set (R_10 prm)) = (Ideal.span {(prm.p : R_10 prm)} : Set (R_10 prm)) := by
  have := R_10_finite prm
  have hk : prm.k - 1 + 1 = prm.k := Nat.sub_add_cancel (by have := prm.one_lt_k; omega)
  have h0 : (prm.p : R_10 prm) ^ prm.k = 0 := by
    change ((prm.p : ℕ) : ZMod (prm.p ^ prm.k)) ^ prm.k = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  ext z
  have hxval : ((z.val : ℕ) : R_10 prm) = z := ZMod.natCast_rightInverse z
  rw [SetLike.mem_coe, mem_singularIdeal_iff_socle_mul, SetLike.mem_coe, Ideal.mem_span_singleton']
  constructor
  · intro h
    have h1 := h _ (by rw [R_10_socle_eq]; exact Ideal.subset_span rfl)
    rw [← hxval, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h1
    have hd : prm.p ^ (prm.k - 1) * prm.p ∣ prm.p ^ (prm.k - 1) * z.val := by
      rw [← pow_succ, hk]; exact h1
    obtain ⟨m, hm⟩ := (Nat.mul_dvd_mul_iff_left (pow_pos prm.prime.pos _)).mp hd
    refine ⟨(m : R_10 prm), ?_⟩
    rw [← hxval, hm]; push_cast; ring
  · rintro ⟨c, rfl⟩ s hs
    rw [R_10_socle_eq] at hs
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hs
    calc d * (prm.p : R_10 prm) ^ (prm.k - 1) * (c * prm.p)
        = d * c * (prm.p : R_10 prm) ^ (prm.k - 1 + 1) := by ring
      _ = 0 := by rw [hk, h0, mul_zero]

/-- The right singular ideal of the commutative ring `R_10`, read off the left one
(`R_10_singularIdeal_eq`). -/
@[dart_ring_fact]
theorem R_10_singularIdeal_op_eq (prm : R_10.Param) :
    (singularIdeal (R_10 prm)ᵐᵒᵖ : Set (R_10 prm)ᵐᵒᵖ) = MulOpposite.op ''
      (Ideal.span {(prm.p : R_10 prm)} : Set (R_10 prm)) :=
  coe_singularIdeal_op_eq _ (R_10_singularIdeal_eq prm)

/-- `R_10` is local: a valuation ring (`preValuationRing_zmod_pow`). -/
instance R_10_isLocalRing (prm : R_10.Param) : IsLocalRing (R_10 prm) :=
  have : PreValuationRing (R_10 prm) := preValuationRing_zmod_pow prm.prime prm.k
  inferInstance

/-- **`SUBSET_000010` for `RING_000010`**: the unique maximal ideal is the Jacobson radical
(`T_100031`), `R_10_jacobson_eq`. -/
@[dart_ring_fact]
theorem R_10_maximalIdeal_eq (prm : R_10.Param) :
    IsLocalRing.maximalIdeal (R_10 prm) = Ideal.span {(prm.p : R_10 prm)} := by
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]; exact R_10_jacobson_eq prm

end DartLean
