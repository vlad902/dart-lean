module

public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.Products.PiSocle
public import DartLean.Slop.Products.PiNilpotencyIndex
public import DartLean.Slop.Socle.MinIdealSocle
public import DartLean.Slop.Rings.R_179.Def
public import DartLean.Slop.Distributive.PreValuationDistributive
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Radicals.FiniteRingData

@[expose] public section

namespace DartLean

namespace R_179

/-! # DART's socle cells for `RING_000179` = `∏_{i≥1} ℤ/(2ⁱ)`

DART records both `SUBSET_000007` (right socle) and `SUBSET_000008` (left socle) of
`∏_{i≥1} ℤ/(2ⁱ)` as `⊕_{i≥1} (2^{i-1})/(2^i)`.  In this file's `0`-indexed model
(`R_179 = ∀ i : ℕ, ZMod (2 ^ (i + 1))`, coordinate `i` being `ℤ/(2^{i+1})`) that set is

`FS_179 = {x | x has finite support and x i ∈ (2^i) for every i}`,

and it is obtained from two ingredients:

* `PiSocle.socle_eq_finsupp_inf_pi` — for an **arbitrary** index type, `soc(∏ᵢ Rᵢ)` is the
  finitely supported elements whose coordinates lie in `soc(Rᵢ)`.  (The `⊆` half is the existing
  `socle_le_pi` / `socle_le_finsupp`; the `⊇` half writes a finitely supported `x` as the finite
  sum `∑ᵢ Pi.single i (x i)`.)
* `socle_zmod_two_pow` — `soc(ℤ/2ⁿ⁺¹) = (2ⁿ)`: the ideal `(2ⁿ)` is the **minimum** nonzero ideal
  of `ℤ/2ⁿ⁺¹`, because a nonzero `x` factors as `2ᵏ·u` with `u` odd and `k ≤ n`, whence
  `2^{n-k}·x = 2ⁿ·u = 2ⁿ` (`u = 2t+1` and `2ⁿ⁺¹ = 0`).  `socle_eq_of_isLeast` turns "minimum
  nonzero ideal" into "socle".

`R_179` is commutative, so the right socle is the `op`-image of the left one
(`socle_op_eq_map_toOpposite`). -/

/-! ### The socle of `ℤ/2ⁿ⁺¹` -/

section ZMod

variable (i : ℕ)

theorem two_pow_succ_eq_zero : ((2 : ZMod (2 ^ (i + 1))) ^ (i + 1)) = 0 := by
  have h : ((2 ^ (i + 1) : ℕ) : ZMod (2 ^ (i + 1))) = 0 := ZMod.natCast_self _
  push_cast at h
  exact h

theorem two_pow_ne_zero : ((2 : ZMod (2 ^ (i + 1))) ^ i) ≠ 0 := by
  intro h
  have h' : ((2 ^ i : ℕ) : ZMod (2 ^ (i + 1))) = 0 := by push_cast; exact h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have hle : 2 ^ (i + 1) ≤ 2 ^ i := Nat.le_of_dvd (by positivity) h'
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle
  omega

/-- **A nonzero element of `ℤ/2ⁿ⁺¹` generates an ideal containing `2ⁿ`.**  Write the
representative as `2ᵏ·u` with `u` odd; then `k ≤ n` and `2^{n-k}·x = 2ⁿ·u = 2ⁿ`. -/
theorem exists_mul_eq_two_pow {x : ZMod (2 ^ (i + 1))} (hx : x ≠ 0) :
    ∃ y : ZMod (2 ^ (i + 1)), y * x = 2 ^ i := by
  have hv0 : x.val ≠ 0 := fun h => hx ((ZMod.val_eq_zero x).mp h)
  obtain ⟨k, u, hodd, hsplit⟩ := Nat.exists_eq_two_pow_mul_odd hv0
  have hk : k ≤ i := by
    have hdvd : 2 ^ k ∣ x.val := ⟨u, hsplit⟩
    have hle : 2 ^ k ≤ x.val := Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) hdvd
    have hlt : x.val < 2 ^ (i + 1) := ZMod.val_lt x
    have hpow : 2 ^ k < 2 ^ (i + 1) := lt_of_le_of_lt hle hlt
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
    omega
  have hxval : ((x.val : ℕ) : ZMod (2 ^ (i + 1))) = x := ZMod.natCast_rightInverse x
  have hxk : x = (2 : ZMod (2 ^ (i + 1))) ^ k * (u : ZMod (2 ^ (i + 1))) := by
    rw [← hxval, hsplit]
    push_cast
    ring
  obtain ⟨t, ht⟩ : ∃ t, u = 2 * t + 1 := by
    obtain ⟨t, ht⟩ := hodd
    exact ⟨t, by omega⟩
  refine ⟨(2 : ZMod (2 ^ (i + 1))) ^ (i - k), ?_⟩
  rw [hxk, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk, ht]
  push_cast
  have h0 : (2 : ZMod (2 ^ (i + 1))) ^ (i + 1) = 0 := two_pow_succ_eq_zero i
  calc (2 : ZMod (2 ^ (i + 1))) ^ i * (2 * (t : ZMod (2 ^ (i + 1))) + 1)
      = (2 : ZMod (2 ^ (i + 1))) ^ (i + 1) * t + 2 ^ i := by ring
    _ = 2 ^ i := by rw [h0]; ring

/-- **The socle of `ℤ/2ⁿ⁺¹` is `(2ⁿ)`**, its minimum nonzero ideal. -/
theorem socle_zmod_two_pow :
    Ring.socle (ZMod (2 ^ (i + 1))) = Ideal.span {((2 : ZMod (2 ^ (i + 1))) ^ i)} := by
  refine socle_eq_of_isLeast _ ?_ ?_
  · rw [Ne, Ideal.span_singleton_eq_bot]
    exact two_pow_ne_zero i
  · intro I hI
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨y, hy⟩ := exists_mul_eq_two_pow i hz0
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hy ▸ Ideal.mul_mem_left _ _ hz

end ZMod

/-! ### The socle of `RING_000179` -/

/-- DART's `⊕_{i≥1} (2^{i-1})/(2^i)`: the elements of `∏_{i≥1} ℤ/(2ⁱ)` with finite support whose
`i`-th coordinate is divisible by `2^{i-1}` (here, `0`-indexed, by `2^i` in `ℤ/2^{i+1}`). -/
def FS_179 : Ideal R_179 :=
  PiSocle.finsuppIdeal (R := fun i : ℕ => ZMod (2 ^ (i + 1))) ⊓
    Ideal.pi (fun i : ℕ => Ideal.span {((2 : ZMod (2 ^ (i + 1))) ^ i)})

/-- **DART's `SUBSET_000008` (left socle) for `RING_000179`**: the socle of `∏_{i≥1} ℤ/(2ⁱ)` is
`⊕_{i≥1} (2^{i-1})/(2^i)`. -/
@[dart_ring_fact]
theorem R_179_socle_eq : Ring.socle R_179 = FS_179 := by
  rw [FS_179, ← congrArg Ideal.pi (funext fun i => socle_zmod_two_pow i)]
  exact PiSocle.socle_eq_finsupp_inf_pi (R := fun i : ℕ => ZMod (2 ^ (i + 1)))

/-- **DART's `SUBSET_000007` (right socle) for `RING_000179`**: `R_179` is commutative, so the
right socle is the `op`-image of the left one. -/
@[dart_ring_fact]
theorem R_179_socle_op_eq :
    Ring.socle R_179ᵐᵒᵖ = FS_179.map (RingEquiv.toOpposite R_179 : R_179 →+* R_179ᵐᵒᵖ) := by
  rw [socle_op_eq_map_toOpposite, R_179_socle_eq]


/-! ### The Jacobson radical of `RING_000179` -/

/-- The Jacobson radical of `ℤ/2ⁿ⁺¹` is `(2)`. -/
theorem jacobson_zmod_two_pow (i : ℕ) :
    Ring.jacobson (ZMod (2 ^ (i + 1))) = Ideal.span {(2 : ZMod (2 ^ (i + 1)))} := by
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_span_singleton]
    have hu := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx) (-1)
    set f : ZMod (2 ^ (i + 1)) →+* ZMod 2 :=
      ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero i)) (ZMod 2) with hf
    have hfu := hu.map f
    have hx0 : f x = 0 := by
      simp only [map_add, map_one, map_mul, map_neg] at hfu
      generalize f x = a at hfu ⊢
      fin_cases a
      · rfl
      · exfalso
        revert hfu
        decide
    have hv : ((x.val : ℕ) : ZMod 2) = 0 := by
      rw [← hx0, hf]
      conv_rhs => rw [← ZMod.natCast_zmod_val x]
      simp
    rw [ZMod.natCast_eq_zero_iff] at hv
    obtain ⟨k, hk⟩ := hv
    refine ⟨(k : ZMod (2 ^ (i + 1))), ?_⟩
    rw [← ZMod.natCast_zmod_val x, hk]
    push_cast
    rfl
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact PiNilIndex.mem_jacobson_of_isNilpotent ⟨i + 1, two_pow_succ_eq_zero i⟩

/-- **`SUBSET_000001` (Jacobson radical) for `RING_000179`**: `J(∏ᵢ ℤ/2ⁱ) = ∏ᵢ (2)`, the tuples
of even residues. -/
@[dart_ring_fact]
theorem R_179_jacobson_eq :
    Ring.jacobson R_179 = Ideal.pi (fun i : ℕ => Ideal.span {(2 : ZMod (2 ^ (i + 1)))}) := by
  rw [show Ring.jacobson R_179 = Ring.jacobson (∀ i : ℕ, ZMod (2 ^ (i + 1))) from rfl,
    PiIdeal.jacobson_pi]
  exact congrArg Ideal.pi (funext jacobson_zmod_two_pow)

end R_179

/-- The idempotents of `ℤ/2^{i+1}` are `0` and `1` (it is a local ring). -/
theorem isIdempotentElem_zmod_two_pow_iff (i : ℕ) (e : ZMod (2 ^ (i + 1))) :
    IsIdempotentElem e ↔ e = 0 ∨ e = 1 := by
  have : PreValuationRing (ZMod (2 ^ (i + 1))) := preValuationRing_zmod_pow Nat.prime_two (i + 1)
  have : Fact (1 < 2 ^ (i + 1)) := ⟨Nat.one_lt_two_pow (by omega)⟩
  have : IsLocalRing (ZMod (2 ^ (i + 1))) := inferInstance
  constructor
  · intro he
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with hu | hu
    · right
      have h0 : e * (e - 1) = 0 := by linear_combination he.eq
      exact sub_eq_zero.mp ((IsUnit.mul_right_eq_zero hu).mp h0)
    · left
      have h0 : e * (1 - e) = 0 := by linear_combination -he.eq
      exact (IsUnit.mul_left_eq_zero hu).mp h0
  · rintro (rfl | rfl) <;> simp [IsIdempotentElem]

/-- The idempotents of `∏_{i≥1} ℤ/(2ⁱ)` are the `0/1` sequences. -/
theorem R_179_mem_idempotents_iff (f : R_179) :
    f ∈ idempotents R_179 ↔ ∀ i, f i = 0 ∨ f i = 1 := by
  change IsIdempotentElem (f : ∀ i : ℕ, ZMod (2 ^ (i + 1))) ↔ _
  refine ⟨fun h i => (isIdempotentElem_zmod_two_pow_iff i _).mp (congrFun h i), fun h => ?_⟩
  funext i
  exact (isIdempotentElem_zmod_two_pow_iff i _).mpr (h i) |>.eq

/-- `idempotents R_179` as a set (`R_179_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_179_idempotents_eq :
    (idempotents R_179 : Set R_179) = {f : R_179 | ∀ i, f i = 0 ∨ f i = 1} :=
  Set.ext fun y => R_179_mem_idempotents_iff (f := y)

/-- **Nilpotents** of `∏_{i≥1} ℤ/(2ⁱ)`: the sequences of uniformly bounded nilpotency index
(coordinatewise nilpotent with a common exponent). -/
theorem R_179_mem_nilpotents_iff (x : R_179) :
    x ∈ nilpotents R_179 ↔ ∃ n : ℕ, ∀ i, x i ^ n = 0 := by
  refine ⟨fun ⟨n, hn⟩ => ⟨n, fun i => congrFun hn i⟩, fun ⟨n, hn⟩ => ⟨n, funext hn⟩⟩

/-- `nilpotents R_179` as a set (`R_179_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_179_nilpotents_eq :
    (nilpotents R_179 : Set R_179) = {x : R_179 | ∃ n : ℕ, ∀ i, x i ^ n = 0} :=
  Set.ext fun y => R_179_mem_nilpotents_iff (x := y)

@[dart_ring_fact]
theorem R_179_units_eq : units R_179 = {x | ∀ i, (x i).val % 2 = 1} := by
  ext x
  refine (mem_units_pi_iff (A := fun i : ℕ => ZMod (2 ^ (i + 1))) (x := x)).trans
    (forall_congr' fun i => ?_)
  rw [isUnit_zmod_pow_iff Nat.prime_two (Nat.succ_pos i)]
  omega

@[dart_ring_fact]
theorem R_179_zeroDivisors_eq : zeroDivisors R_179 = {x | ∃ i, (x i).val % 2 = 0} := by
  ext x
  refine (mem_zeroDivisors_pi_iff (A := fun i : ℕ => ZMod (2 ^ (i + 1))) (x := x)).trans
    (exists_congr fun i => ?_)
  have : NeZero (2 ^ (i + 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  rw [zeroDivisors_eq_compl_units_of_finite]
  change ¬ IsUnit (x i) ↔ _
  rw [isUnit_zmod_pow_iff Nat.prime_two (Nat.succ_pos i)]
  simp only [not_not]
  omega

/-- **The prime radical** (`SUBSET_000011`): the nilpotent elements. -/
theorem R_179_mem_primeRadical_iff (x : R_179) :
    x ∈ primeRadical R_179 ↔ ∃ n : ℕ, ∀ i, x i ^ n = 0 := by
  rw [← SetLike.mem_coe, primeRadical_eq_nilpotents_of_commRing]
  exact R_179_mem_nilpotents_iff x

/-- `primeRadical R_179` as a set (`R_179_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_179_primeRadical_eq :
    (primeRadical R_179 : Set R_179) = {x : R_179 | ∃ n : ℕ, ∀ i, x i ^ n = 0} :=
  Set.ext fun y => R_179_mem_primeRadical_iff (x := y)

theorem R_179.mem_singularIdeal_pi_iff (z : ∀ j : ℕ, ZMod (2 ^ (j + 1))) :
    z ∈ singularIdeal (∀ j : ℕ, ZMod (2 ^ (j + 1))) ↔ ∀ i, (z i).val % 2 = 0 := by
  rw [mem_singularIdeal_iff_forall]
  constructor
  · intro h i
    by_contra hz
    have hz1 : (z i).val % 2 = 1 := by omega
    have : Fact (1 < 2 ^ (i + 1)) := ⟨Nat.one_lt_two_pow (by omega)⟩
    have hu : IsUnit (z i) := by
      rw [isUnit_zmod_pow_iff Nat.prime_two (Nat.succ_pos i)]; omega
    have hy : (Pi.single i (1 : ZMod (2 ^ (i + 1))) : ∀ j : ℕ, ZMod (2 ^ (j + 1))) ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp at this
    obtain ⟨r, hr, hr0⟩ := h _ hy
    apply hr
    funext j
    by_cases hji : j = i
    · subst hji
      have := congrFun hr0 j
      simp only [Pi.mul_apply, Pi.single_eq_same, mul_one, Pi.zero_apply] at this
      simp only [Pi.mul_apply, Pi.single_eq_same, mul_one, Pi.zero_apply]
      exact hu.mul_left_eq_zero.mp (by simpa using this) 
    · simp [Pi.single_eq_of_ne hji]
  · intro h y hy
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hy (funext hc)
    have : Fact (1 < 2 ^ (i + 1)) := ⟨Nat.one_lt_two_pow (by omega)⟩
    obtain ⟨t, ht⟩ := R_179.exists_mul_eq_two_pow i hi
    refine ⟨Pi.single i t, ?_, ?_⟩
    · intro h0
      have := congrFun h0 i
      simp only [Pi.mul_apply, Pi.single_eq_same, Pi.zero_apply] at this
      rw [ht] at this
      exact R_179.two_pow_ne_zero i this
    · funext j
      by_cases hji : j = i
      · subst hji
        simp only [Pi.mul_apply, Pi.single_eq_same, Pi.zero_apply]
        rw [ht]
        have hv : (z j).val % 2 = 0 := h j
        have hzx : z j = (((z j).val / 2 : ℕ) : ZMod (2 ^ (j + 1))) * 2 := by
          calc z j = (((z j).val : ℕ) : ZMod (2 ^ (j + 1))) := (ZMod.natCast_zmod_val (z j)).symm
            _ = (((z j).val / 2 * 2 : ℕ) : ZMod (2 ^ (j + 1))) := by congr 1; omega
            _ = _ := by push_cast; ring
        rw [hzx]
        calc (2 : ZMod (2 ^ (j + 1))) ^ j * ((((z j).val / 2 : ℕ) : ZMod (2 ^ (j + 1))) * 2)
            = (((z j).val / 2 : ℕ) : ZMod (2 ^ (j + 1))) * (2 : ZMod (2 ^ (j + 1))) ^ (j + 1) := by ring
          _ = 0 := by rw [R_179.two_pow_succ_eq_zero, mul_zero]
      · simp [Pi.single_eq_of_ne hji]

/-- **`SUB_6`**: `z` lies in the singular ideal of `∏ ℤ/(2ⁱ)` iff every coordinate is even. -/
theorem R_179_mem_singularIdeal_iff (z : R_179) :
    z ∈ singularIdeal R_179 ↔ ∀ i, (z i).val % 2 = 0 :=
  R_179.mem_singularIdeal_pi_iff z

/-- `singularIdeal R_179` as a set (`R_179_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_179_singularIdeal_eq :
    (singularIdeal R_179 : Set R_179) = {z : R_179 | ∀ i, (z i).val % 2 = 0} :=
  Set.ext fun y => R_179_mem_singularIdeal_iff (z := y)

/-- The right singular ideal of the commutative ring `R_179`, read off the left one
(`R_179_singularIdeal_eq`). -/
@[dart_ring_fact]
theorem R_179_singularIdeal_op_eq :
    (singularIdeal R_179ᵐᵒᵖ : Set R_179ᵐᵒᵖ) = MulOpposite.op '' {z : R_179 | ∀ i, (z i).val % 2 = 0}
      :=
  coe_singularIdeal_op_eq _ (R_179_singularIdeal_eq)

end DartLean
