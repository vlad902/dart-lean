module

public import DartLean.Slop.Rings.R_43.Def
public import DartLean.Slop.Rings.R_43.Socle
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

open TrivSqZeroExt

namespace DartLean

/-- **The idempotents of `RING_000043` are `0` and `1`.** -/
@[dart_ring_fact]
theorem R_43_idempotents_eq : idempotents R_43 = {0, 1} :=
  TrivInt.idempotents_trivSqZeroExt

/-- **Nilpotents** of the trivial extension `ℤ ⋉ ⊕_p ℤ/p`: the elements with zero `ℤ`-coordinate. -/
@[dart_ring_fact]
theorem R_43_nilpotents_eq : nilpotents R_43 = {x | TrivSqZeroExt.fst x = 0} :=
  nilpotents_trivSqZeroExt_of_isReduced (R := ℤ) (M := R_43M)

@[dart_ring_fact]
theorem R_43_units_eq : units R_43 = {x | TrivSqZeroExt.fst x = 1 ∨ TrivSqZeroExt.fst x = -1} := by
  ext x
  exact (TrivSqZeroExt.isUnit_iff_isUnit_fst (x := x)).trans Int.isUnit_iff

@[dart_ring_fact]
theorem R_43_zeroDivisors_eq :
    zeroDivisors R_43 = {x | TrivSqZeroExt.fst x ≠ 1 ∧ TrivSqZeroExt.fst x ≠ -1} := by
  ext x
  refine (mem_zeroDivisors_trivSqZeroExt_iff (x := x)).trans ?_
  constructor
  · rintro ⟨m, hm, h⟩
    constructor
    · intro h1
      rw [h1, one_smul] at h
      exact hm h
    · intro h1
      rw [h1, neg_smul, one_smul, neg_eq_zero] at h
      exact hm h
  · rintro ⟨h1, h2⟩
    by_cases h0 : TrivSqZeroExt.fst x = 0
    · exact ⟨R_43M.single R_43M.primeTwo 1, fun h' => by
        have h5 := R_43M.single_eq_zero_iff.mp h'
        revert h5; decide, by rw [h0, zero_smul]⟩
    · have hn : (TrivSqZeroExt.fst x).natAbs ≠ 1 := by
        intro h
        rcases Int.natAbs_eq_iff.mp h with h | h
        · exact h1 (by simpa using h)
        · exact h2 (by simpa using h)
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn
      have hpd' : ((p : ℕ) : ℤ) ∣ TrivSqZeroExt.fst x := Int.natCast_dvd.mpr hpd
      let q : Nat.Primes := ⟨p, hp⟩
      have : Fact p.Prime := ⟨hp⟩
      refine ⟨R_43M.single q 1, fun h' => ?_, ?_⟩
      · exact one_ne_zero (R_43M.single_eq_zero_iff.mp h')
      · have : (TrivSqZeroExt.fst x) • R_43M.single q 1 = R_43M.single q ((TrivSqZeroExt.fst x) • (1 : ZMod p)) :=
          (map_zsmul (DirectSum.of (fun p : Nat.Primes => ZMod (p : ℕ)) q) _ _).symm
        rw [this]
        have h3 : ((TrivSqZeroExt.fst x : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpd'
        have : (TrivSqZeroExt.fst x) • (1 : ZMod p) = 0 := by
          rw [zsmul_eq_mul, mul_one, h3]
        rw [this]
        exact (R_43M.single_eq_zero_iff).mpr rfl

/-- **The prime radical** (`SUBSET_000011`): the nilpotent elements (`R_43` is commutative). -/
@[dart_ring_fact]
theorem R_43_primeRadical_eq :
    (primeRadical R_43 : Set R_43) = {x | TrivSqZeroExt.fst x = 0} := by
  rw [primeRadical_eq_nilpotents_of_commRing, R_43_nilpotents_eq]

/-- `J(ℤ ⋉ M) = {x | x.fst = 0}`. -/
@[dart_ring_fact]
theorem R_43_jacobson_eq : (Ring.jacobson R_43 : Set R_43) = {x | TrivSqZeroExt.fst x = 0} :=
  TrivSqZeroExt.coe_jacobson_eq_of_jacobson_eq_bot (R := ℤ) (M := R_43M) jacobson_int_eq_bot

/-- Every `(0, m)` lies in the socle of `R_43`. -/
theorem R_43_inr_mem_socle (m : R_43M) :
    (inr m : TrivSqZeroExt ℤ R_43M) ∈ Ring.socle (TrivSqZeroExt ℤ R_43M) := by
  induction m using DirectSum.induction_on with
  | zero =>
    have h0 : (inr (0 : R_43M) : TrivSqZeroExt ℤ R_43M) = 0 := TrivSqZeroExt.inr_zero _
    convert Submodule.zero_mem (Ring.socle (TrivSqZeroExt ℤ R_43M)) using 1
    exact h0
  | of p c =>
    exact R_43.K_le_socle p (R_43.mem_K_iff.mpr ⟨c, rfl⟩)
  | add a b ha hb =>
    have : (inr (a + b) : TrivSqZeroExt ℤ R_43M) = inr a + inr b := TrivSqZeroExt.inr_add _ _ _
    rw [this]
    exact Submodule.add_mem _ ha hb

/-- **`SUB_8`**: the socle of `ℤ ⋉ ⨁_p ℤ/p` is the square-zero ideal `0 ⋉ M`. -/
@[dart_ring_fact]
theorem R_43_socle_eq : (Ring.socle R_43 : Set R_43) = {x | TrivSqZeroExt.fst x = 0} := by
  ext x
  change x ∈ Ring.socle (TrivSqZeroExt ℤ R_43M) ↔ TrivSqZeroExt.fst x = 0
  constructor
  · intro h
    exact TrivInt.mem_kerIdeal_iff_fst.mp (R_43.socle_le_kerIdeal h)
  · intro h
    have : x = inr (TrivSqZeroExt.snd x) :=
      TrivSqZeroExt.ext (by simp [h]) (by simp)
    rw [this]
    exact R_43_inr_mem_socle _

/-- The right socle of the commutative ring `R_43`, read off the left one (`R_43_socle_eq`). -/
@[dart_ring_fact]
theorem R_43_socle_op_eq :
    (Ring.socle R_43ᵐᵒᵖ : Set R_43ᵐᵒᵖ) = MulOpposite.op '' {x | TrivSqZeroExt.fst x = 0} :=
  coe_socle_op_eq _ (R_43_socle_eq)

theorem R_43_mem_singularIdeal_iff (z : TrivSqZeroExt ℤ R_43M) :
    z ∈ singularIdeal (TrivSqZeroExt ℤ R_43M) ↔ TrivSqZeroExt.fst z = 0 := by
  rw [mem_singularIdeal_iff_forall]
  constructor
  · intro h
    by_contra hz
    obtain ⟨q, hq⟩ := R_43.exists_prime_not_dvd _ hz
    have : Fact (q : ℕ).Prime := ⟨q.property⟩
    have hy : (inr (R_43M.single q (1 : ZMod (q : ℕ))) : TrivSqZeroExt ℤ R_43M) ≠ 0 :=
      R_43.inr_single_ne_zero (one_ne_zero)
    obtain ⟨r, hr, hr0⟩ := h _ hy
    rw [TrivInt.mul_inr, R_43.single_zsmul] at hr hr0
    rw [mul_comm, TrivInt.mul_inr, R_43.single_zsmul] at hr0
    have hz1 : ∀ c : ZMod (q : ℕ), (inr (R_43M.single q c) : TrivSqZeroExt ℤ R_43M) = 0 → c = 0 :=
      fun c hc => by
        by_contra hne
        exact R_43.inr_single_ne_zero hne hc
    have h1 := hz1 _ hr0
    have hr' : ¬ (((q : ℕ) : ℤ) ∣ TrivSqZeroExt.fst r) := by
      intro hd
      apply hr
      rw [zsmul_eq_mul, mul_one, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd,
        R_43.single_zero, TrivSqZeroExt.inr_zero]
    rw [smul_smul, zsmul_eq_mul, mul_one, Int.cast_mul,
      ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    rcases (Nat.prime_iff_prime_int.mp q.property).dvd_or_dvd h1 with h2 | h2
    · exact hq h2
    · exact hr' h2
  · intro hz y hy
    by_cases hy0 : TrivSqZeroExt.fst y = 0
    · refine ⟨1, by simpa using hy, ?_⟩
      rw [one_mul]
      have e1 : y = inr (TrivSqZeroExt.snd y) := TrivSqZeroExt.ext (by simp [hy0]) (by simp)
      have e2 : z = inr (TrivSqZeroExt.snd z) := TrivSqZeroExt.ext (by simp [hz]) (by simp)
      rw [e1, e2, TrivSqZeroExt.inr_mul_inr]
    · obtain ⟨d, hd, hdm⟩ := R_43.exists_pos_zsmul_eq_zero (TrivSqZeroExt.snd z)
      refine ⟨inl (d : ℤ), ?_, ?_⟩
      · intro h0
        have := congrArg TrivSqZeroExt.fst h0
        simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_zero] at this
        rcases mul_eq_zero.mp this with h | h
        · omega
        · exact hy0 h
      · have e2 : z = inr (TrivSqZeroExt.snd z) := TrivSqZeroExt.ext (by simp [hz]) (by simp)
        rw [e2, TrivInt.mul_inr]
        simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl]
        rw [mul_comm, mul_smul, hdm, smul_zero, TrivSqZeroExt.inr_zero]

/-- **`SUB_6`**: the singular ideal of `ℤ ⋉ ⨁_p ℤ/p` is the square-zero ideal `0 ⋉ M`. -/
@[dart_ring_fact]
theorem R_43_singularIdeal_eq :
    (singularIdeal R_43 : Set R_43) = {x | TrivSqZeroExt.fst x = 0} := by
  ext x
  exact R_43_mem_singularIdeal_iff x

/-- The right singular ideal of the commutative ring `R_43`, read off the left one
(`R_43_singularIdeal_eq`). -/
@[dart_ring_fact]
theorem R_43_singularIdeal_op_eq :
    (singularIdeal R_43ᵐᵒᵖ : Set R_43ᵐᵒᵖ) = MulOpposite.op '' {x | TrivSqZeroExt.fst x = 0} :=
  coe_singularIdeal_op_eq _ (R_43_singularIdeal_eq)

end DartLean
