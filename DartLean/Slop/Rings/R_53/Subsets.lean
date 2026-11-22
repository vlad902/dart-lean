module

public import DartLean.Slop.Rings.R_53.Def
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

namespace DartLean

/-- **Nilpotents** of `ℤ/(n)`: `x` is nilpotent iff every prime dividing `n` divides `x`. -/
theorem R_53_mem_nilpotents_iff (prm : R_53.Param) (x : R_53 prm) :
    x ∈ nilpotents (R_53 prm) ↔ ∀ q : ℕ, q.Prime → q ∣ prm.n → q ∣ ZMod.val (n := prm.n) x := by
  have : NeZero prm.n := ⟨by have := prm.one_lt; omega⟩
  exact isNilpotent_zmod_iff (n := prm.n) x

/-- `nilpotents (R_53 prm)` as a set (`R_53_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_53_nilpotents_eq (prm : R_53.Param) :
    (nilpotents (R_53 prm) : Set (R_53 prm)) =
      {x : R_53 prm | ∀ q : ℕ, q.Prime → q ∣ prm.n → q ∣ ZMod.val (n := prm.n) x} :=
  Set.ext fun y => R_53_mem_nilpotents_iff (x := y)

@[dart_ring_fact]
theorem R_53_units_eq (prm : R_53.Param) :
    units (R_53 prm) = {x | (x : ZMod prm.n).val.Coprime prm.n} := by
  have : NeZero prm.n := ⟨by have := prm.one_lt; omega⟩
  ext x
  exact isUnit_zmod_iff_val_coprime x

@[dart_ring_fact]
theorem R_53_zeroDivisors_eq (prm : R_53.Param) :
    zeroDivisors (R_53 prm) = {x | ¬ (x : ZMod prm.n).val.Coprime prm.n} := by
  have : NeZero prm.n := ⟨by have := prm.one_lt; omega⟩
  have : Finite (R_53 prm) := inferInstanceAs (Finite (ZMod prm.n))
  rw [zeroDivisors_eq_compl_units_of_finite, R_53_units_eq]
  rfl

/-- **The prime radical** (`SUBSET_000011`): the nilpotent elements. -/
theorem R_53_mem_primeRadical_iff (prm : R_53.Param) (x : R_53 prm) :
    x ∈ primeRadical (R_53 prm) ↔ ∀ q : ℕ, q.Prime → q ∣ prm.n → q ∣ ZMod.val (n := prm.n) x := by
  rw [← SetLike.mem_coe, primeRadical_eq_nilpotents_of_commRing]
  exact R_53_mem_nilpotents_iff prm x

/-- `primeRadical (R_53 prm)` as a set (`R_53_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_53_primeRadical_eq (prm : R_53.Param) :
    (primeRadical (R_53 prm) : Set (R_53 prm)) =
      {x : R_53 prm | ∀ q : ℕ, q.Prime → q ∣ prm.n → q ∣ ZMod.val (n := prm.n) x} :=
  Set.ext fun y => R_53_mem_primeRadical_iff (x := y)

/-- **The Jacobson radical** of `ℤ/(n)`: `x` lies in it iff every prime dividing `n` divides `x`
(`ℤ/(n)` is zero-dimensional, so `J` is the nilradical). -/
theorem R_53_mem_jacobson_iff (prm : R_53.Param) (x : R_53 prm) :
    x ∈ Ring.jacobson (R_53 prm) ↔ ∀ q : ℕ, q.Prime → q ∣ prm.n → q ∣ ZMod.val (n := prm.n) x := by
  have : NeZero prm.n := ⟨by have := prm.one_lt; omega⟩
  have : Finite (R_53 prm) := inferInstanceAs (Finite (ZMod prm.n))
  have : Ring.KrullDimLE 0 (R_53 prm) := inferInstance
  rw [Ring.jacobson_eq_nilradical_of_krullDimLE_zero, mem_nilradical]
  exact R_53_mem_nilpotents_iff prm x

/-- `Ring.jacobson (R_53 prm)` as a set (`R_53_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_53_jacobson_eq (prm : R_53.Param) :
    (Ring.jacobson (R_53 prm) : Set (R_53 prm)) =
      {x : R_53 prm | ∀ q : ℕ, q.Prime → q ∣ prm.n → q ∣ ZMod.val (n := prm.n) x} :=
  Set.ext fun y => R_53_mem_jacobson_iff (x := y)

/-- The radical `rad n = ∏_{q ∣ n} q` of the modulus. -/
def R_53_rad (prm : R_53.Param) : ℕ := prm.n.primeFactors.prod id

theorem R_53_rad_dvd (prm : R_53.Param) : R_53_rad prm ∣ prm.n := Nat.prod_primeFactors_dvd prm.n

theorem R_53_rad_dvd_iff (prm : R_53.Param) (k : ℕ) :
    R_53_rad prm ∣ k ↔ ∀ q : ℕ, q.Prime → q ∣ prm.n → q ∣ k := by
  have hn : prm.n ≠ 0 := by have := prm.one_lt; omega
  constructor
  · intro h q hq hqn
    exact (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩)).trans h
  · intro h
    exact Finset.prod_primes_dvd k (fun a ha => (Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors ha)))
      (fun a ha => h a (Nat.prime_of_mem_primeFactors ha) (Nat.dvd_of_mem_primeFactors ha))

theorem R_53_mem_jacobson_iff_rad (prm : R_53.Param) (x : R_53 prm) :
    x ∈ Ring.jacobson (R_53 prm) ↔ R_53_rad prm ∣ ZMod.val (n := prm.n) x := by
  rw [R_53_mem_jacobson_iff, R_53_rad_dvd_iff]

theorem R_53_natCast_mul_eq_zero_iff (prm : R_53.Param) (a : ℕ) (x : R_53 prm) :
    (a : R_53 prm) * x = 0 ↔ prm.n ∣ a * ZMod.val (n := prm.n) x := by
  have : NeZero prm.n := ⟨by have := prm.one_lt; omega⟩
  have hxval : ((ZMod.val (n := prm.n) x : ℕ) : R_53 prm) = x := ZMod.natCast_zmod_val x
  conv_lhs => rw [← hxval]
  rw [← Nat.cast_mul]
  exact ZMod.natCast_eq_zero_iff _ _

theorem R_53_exists_eq_mul_rad (prm : R_53.Param) (z : R_53 prm)
    (h : R_53_rad prm ∣ ZMod.val (n := prm.n) z) : ∃ c : R_53 prm, z = c * (R_53_rad prm : R_53 prm) := by
  have : NeZero prm.n := ⟨by have := prm.one_lt; omega⟩
  obtain ⟨m, hm⟩ := h
  refine ⟨(m : R_53 prm), ?_⟩
  have hxval : ((ZMod.val (n := prm.n) z : ℕ) : R_53 prm) = z := ZMod.natCast_zmod_val z
  rw [← hxval, hm]; push_cast; ring

/-- **`SUB_8`**: `x` lies in the socle of `ℤ/(n)` iff `n / rad n` divides `x`. -/
theorem R_53_mem_socle_iff (prm : R_53.Param) (x : R_53 prm) :
    x ∈ Ring.socle (R_53 prm) ↔ prm.n / R_53_rad prm ∣ ZMod.val (n := prm.n) x := by
  have : NeZero prm.n := ⟨by have := prm.one_lt; omega⟩
  have : Finite (R_53 prm) := inferInstanceAs (Finite (ZMod prm.n))
  have hrpos : 0 < R_53_rad prm := Nat.pos_of_dvd_of_pos (R_53_rad_dvd prm) (by have := prm.one_lt; omega) |> fun _ =>
    Finset.prod_pos fun a ha => (Nat.prime_of_mem_primeFactors ha).pos
  obtain ⟨t, ht⟩ := R_53_rad_dvd prm
  have hdiv : prm.n / R_53_rad prm = t := by
    rw [ht]; exact Nat.mul_div_cancel_left t hrpos
  rw [mem_socle_iff_of_finite]
  have hrJ : ((R_53_rad prm : ℕ) : R_53 prm) ∈ Ring.jacobson (R_53 prm) := by
    rw [R_53_mem_jacobson_iff]
    intro q hq hqn
    have hvr : ZMod.val (n := prm.n) ((R_53_rad prm : ℕ) : R_53 prm) = R_53_rad prm % prm.n :=
      ZMod.val_natCast _ _
    rw [hvr]
    exact (Nat.dvd_mod_iff hqn).mpr ((R_53_rad_dvd_iff prm _).mp dvd_rfl q hq hqn)
  constructor
  · intro h
    have h2 := (R_53_natCast_mul_eq_zero_iff prm _ x).mp (h _ hrJ)
    generalize ZMod.val (n := prm.n) x = v at h2 ⊢
    rw [hdiv]
    rw [ht] at h2
    exact (Nat.mul_dvd_mul_iff_left hrpos).mp (by simpa [mul_comm, mul_assoc] using h2)
  · intro h j hj
    obtain ⟨c, rfl⟩ := R_53_exists_eq_mul_rad prm j ((R_53_mem_jacobson_iff_rad prm j).mp hj)
    rw [mul_assoc]
    have hz : (R_53_rad prm : R_53 prm) * x = 0 := by
      rw [R_53_natCast_mul_eq_zero_iff]
      generalize ZMod.val (n := prm.n) x = v at h ⊢
      rw [hdiv] at h
      obtain ⟨u, hu⟩ := h
      rw [hu, ht]
      exact ⟨u, by ring⟩
    rw [hz, mul_zero]

/-- `Ring.socle (R_53 prm)` as a set (`R_53_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_53_socle_eq (prm : R_53.Param) :
    (Ring.socle (R_53 prm) : Set (R_53 prm)) =
      {x : R_53 prm | prm.n / R_53_rad prm ∣ ZMod.val (n := prm.n) x} :=
  Set.ext fun y => R_53_mem_socle_iff (x := y)

/-- The right socle of the commutative ring `R_53`, read off the left one (`R_53_socle_eq`). -/
@[dart_ring_fact]
theorem R_53_socle_op_eq (prm : R_53.Param) :
    (Ring.socle (R_53 prm)ᵐᵒᵖ : Set (R_53 prm)ᵐᵒᵖ) = MulOpposite.op ''
      {x : R_53 prm | prm.n / R_53_rad prm ∣ ZMod.val (n := prm.n) x} :=
  coe_socle_op_eq _ (R_53_socle_eq prm)

/-- **`SUB_6`**: the singular ideal of `ℤ/(n)` is its Jacobson radical: `z` is singular iff every
prime dividing `n` divides `z`. -/
theorem R_53_mem_singularIdeal_iff (prm : R_53.Param) (z : R_53 prm) :
    z ∈ singularIdeal (R_53 prm) ↔
      ∀ q : ℕ, q.Prime → q ∣ prm.n → q ∣ ZMod.val (n := prm.n) z := by
  have : NeZero prm.n := ⟨by have := prm.one_lt; omega⟩
  have : Finite (R_53 prm) := inferInstanceAs (Finite (ZMod prm.n))
  have hrpos : 0 < R_53_rad prm :=
    Finset.prod_pos fun a ha => (Nat.prime_of_mem_primeFactors ha).pos
  obtain ⟨t, ht⟩ := R_53_rad_dvd prm
  have hdiv : prm.n / R_53_rad prm = t := by
    rw [ht]; exact Nat.mul_div_cancel_left t hrpos
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · exfalso; rw [h0, mul_zero] at ht; have := prm.one_lt; omega
    · exact h0
  rw [mem_singularIdeal_iff_socle_mul, ← R_53_rad_dvd_iff]
  constructor
  · intro h
    have hs : ((t : ℕ) : R_53 prm) ∈ Ring.socle (R_53 prm) := by
      rw [R_53_mem_socle_iff, hdiv, ZMod.val_natCast]
      exact (Nat.dvd_mod_iff ⟨R_53_rad prm, by rw [ht]; ring⟩).mpr dvd_rfl
    have h2 := (R_53_natCast_mul_eq_zero_iff prm _ z).mp (h _ hs)
    generalize ZMod.val (n := prm.n) z = v at h2 ⊢
    rw [ht] at h2
    exact (Nat.mul_dvd_mul_iff_right htpos).mp (by simpa [mul_comm] using h2)
  · intro h s hs
    rw [R_53_mem_socle_iff, hdiv] at hs
    have hsval : (ZMod.val (n := prm.n) s : R_53 prm) = s := ZMod.natCast_zmod_val s
    rw [← hsval, R_53_natCast_mul_eq_zero_iff]
    generalize ZMod.val (n := prm.n) z = v at h ⊢
    generalize ZMod.val (n := prm.n) s = w at hs ⊢
    obtain ⟨u, hu⟩ := hs
    obtain ⟨y, hy⟩ := h
    rw [hu, hy, ht]
    exact ⟨u * y, by ring⟩

/-- `singularIdeal (R_53 prm)` as a set (`R_53_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_53_singularIdeal_eq (prm : R_53.Param) :
    (singularIdeal (R_53 prm) : Set (R_53 prm)) =
      {z : R_53 prm | ∀ q : ℕ, q.Prime → q ∣ prm.n → q ∣ ZMod.val (n := prm.n) z} :=
  Set.ext fun y => R_53_mem_singularIdeal_iff (z := y)

/-- The right singular ideal of the commutative ring `R_53`, read off the left one
(`R_53_singularIdeal_eq`). -/
@[dart_ring_fact]
theorem R_53_singularIdeal_op_eq (prm : R_53.Param) :
    (singularIdeal (R_53 prm)ᵐᵒᵖ : Set (R_53 prm)ᵐᵒᵖ) = MulOpposite.op ''
      {z : R_53 prm | ∀ q : ℕ, q.Prime → q ∣ prm.n → q ∣ ZMod.val (n := prm.n) z} :=
  coe_singularIdeal_op_eq _ (R_53_singularIdeal_eq prm)

/-- **Idempotents** of `ℤ/(n)`: the residues `x` with `x ≡ 0 (mod d)` and `x ≡ 1 (mod n/d)` for
some divisor `d` of `n` (Chinese remainder theorem). -/
theorem R_53_mem_idempotents_iff (prm : R_53.Param) (x : R_53 prm) :
    x ∈ idempotents (R_53 prm) ↔
      ∃ d : ℕ, d ∣ prm.n ∧ (d : ℤ) ∣ ((show ZMod prm.n from x).val : ℤ) ∧
        ((prm.n / d : ℕ) : ℤ) ∣ ((show ZMod prm.n from x).val : ℤ) - 1 := by
  have : NeZero prm.n := ⟨by have := prm.one_lt; omega⟩
  exact zmod_isIdempotentElem_iff_exists_dvd (show ZMod prm.n from x)

/-- `idempotents (R_53 prm)` as a set (`R_53_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_53_idempotents_eq (prm : R_53.Param) :
    (idempotents (R_53 prm) : Set (R_53 prm)) =
      {x : R_53 prm | ∃ d : ℕ, d ∣ prm.n ∧ (d : ℤ) ∣ ((show ZMod prm.n from x).val : ℤ) ∧
        ((prm.n / d : ℕ) : ℤ) ∣ ((show ZMod prm.n from x).val : ℤ) - 1} :=
  Set.ext fun y => R_53_mem_idempotents_iff (x := y)

end DartLean
