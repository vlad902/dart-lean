module

public import DartLean.Slop.Rings.R_220.Properties
public import DartLean.Slop.Socle.SocleZeroCells
public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Radicals.PrimeRadical
public import DartLean.Slop.Rings.R_220.ZeroDivisors

@[expose] public section

namespace DartLean

open R_220

/-- `R_220` is reduced: a nilpotent has nilpotent, hence zero, ghost coordinates. -/
instance : IsReduced R_220 :=
  ⟨fun x ⟨k, hk⟩ ↦ eq_zero_of_ψ fun n ↦ by
    have := congrArg (ψ n) hk
    rw [map_pow, map_zero] at this
    exact IsNilpotent.eq_zero ⟨k, this⟩⟩

/-- DART's `SUBSET_000001` (Jacobson radical) for `RING_000220`: `{0}` (`P_6_R_220`). -/
@[dart_ring_fact]
theorem R_220_jacobson_eq : Ring.jacobson R_220 = ⊥ := P_6_R_220

/-- DART's `SUBSET_000003` (nilpotents) for `RING_000220`: `{0}`. -/
@[dart_ring_fact]
theorem R_220_nilpotents_eq : nilpotents R_220 = {0} := by
  dsimp [nilpotents]
  ext x
  simp [isNilpotent_iff_eq_zero]

/-- DART's `SUBSET_000004` (idempotents) for `RING_000220`: `{0, 1}` (`P_37_R_220`). -/
@[dart_ring_fact]
theorem R_220_idempotents_eq : idempotents R_220 = {0, 1} := by
  ext x
  refine ⟨fun hx ↦ P_37_R_220 x hx, ?_⟩
  rintro (rfl | rfl)
  · exact IsIdempotentElem.zero
  · exact IsIdempotentElem.one

/-- DART's `SUBSET_000006` (left singular ideal) for `RING_000220`: `{0}`; `R_220` is reduced. -/
@[dart_ring_fact]
theorem R_220_singularIdeal_eq : singularIdeal R_220 = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp (isLeftNonsingular_of_isReduced inferInstance)

/-- DART's `SUBSET_000005` (right singular ideal) for `RING_000220`: `{0}`. -/
@[dart_ring_fact]
theorem R_220_singularIdeal_op_eq : singularIdeal R_220ᵐᵒᵖ = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp (isLeftNonsingular_of_isReduced inferInstance)

/-- DART's `SUBSET_000008` (left socle) for `RING_000220`: `{0}` (`DartLean.R_220_socle_eq`). -/
@[dart_ring_fact]
theorem R_220_socle_eq : Ring.socle R_220 = ⊥ :=
  socle_eq_bot_of_intHom_separating fun b hb ↦ by
    by_contra hc
    push Not at hc
    exact hb (eq_zero_of_ψ fun n ↦ hc (ψ n).toAddMonoidHom)

/-- DART's `SUBSET_000007` (right socle) for `RING_000220`: `{0}`; `R_220` is commutative. -/
@[dart_ring_fact]
theorem R_220_socle_op_eq : Ring.socle R_220ᵐᵒᵖ = ⊥ := by
  rw [socle_op_eq_map_toOpposite, R_220_socle_eq, Ideal.map_bot]

/-- DART's `SUBSET_000011` (prime radical) for `RING_000220`: `{0}`; its elements are nilpotent
and `R_220` is reduced. -/
@[dart_ring_fact]
theorem R_220_primeRadical_eq : primeRadical R_220 = ⊥ := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have : x = 0 := (isNilpotent_of_mem_primeRadical hx).eq_zero
    rw [this]; exact zero_mem _
  · have : x = 0 := by simpa using hx
    rw [this]; exact zero_mem _

/-- DART's `SUBSET_000009` (zero divisors) for `RING_000220`: `x` is a zero divisor iff its ghost
coordinates vanish on a nonempty admissible set `U` (`n ∈ U ⟹ n pⁱ ∈ U` for all large primes `p`,
all `i ≥ 1`). Admissible sets are exactly the ghost supports of elements
(`R_220.admissible_support`, `R_220.exists_support_eq`). -/
@[dart_ring_fact]
theorem R_220_zeroDivisors_eq : zeroDivisors R_220 =
    {x | ∃ U : Set ℕ+, U.Nonempty ∧ R_220.Admissible U ∧ ∀ n ∈ U, ψ n x = 0} :=
  Set.ext R_220.mem_zeroDivisors_iff

/-- A unit's ghost coordinates are `ψ₁` at odd indices and `ψ₂` at even ones: they are `±1`, and
`ψ n ≡ ψ (n / p) (mod p)` for odd `p`, `mod 4` for `p = 2` with `4 ∣ n`. -/
theorem R_220.ψ_unit {u : R_220} (hu : IsUnit u) (n : ℕ+) :
    ψ n u = if 2 ∣ (n : ℕ) then ψ 2 u else ψ 1 u := by
  have hpm : ∀ m, ψ m u = 1 ∨ ψ m u = -1 := fun m ↦ Int.isUnit_iff.mp (hu.map (ψ m))
  -- An odd-prime step preserves the value.
  have hodd : ∀ {p : ℕ} {n m : ℕ+}, p.Prime → p ≠ 2 → (n : ℕ) = p * m → ψ n u = ψ m u :=
    fun {p n m} hp hp2 hnm ↦ by
      have hd := ψ_sub_ψ_div_dvd u hp hnm
      have h3 : (3 : ℤ) ≤ p := by have := hp.two_le; exact_mod_cast (by omega : 3 ≤ p)
      obtain ⟨k, hk⟩ := hd
      rcases hpm n with h1 | h1 <;> rcases hpm m with h2 | h2 <;> rw [h1, h2] at hk ⊢ <;>
        (exfalso; rcases lt_trichotomy k 0 with h | h | h <;> nlinarith)
  induction hn : (n : ℕ) using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    have hk0 : 0 < k := hn ▸ n.pos
    by_cases hk1 : k = 1
    · subst hk1
      have : n = 1 := PNat.coe_eq_one_iff.mp hn
      subst this; simp
    by_cases hk2 : k = 2
    · subst hk2
      have : n = 2 := PNat.coe_inj.mp hn
      subst this; simp
    -- An odd prime factor `p` of `k` reduces to `k / p`, of the same parity.
    have step : ∀ p, p.Prime → p ≠ 2 → p ∣ k → ψ n u = if 2 ∣ k then ψ 2 u else ψ 1 u := by
      intro p hp hp2 ⟨m, hm⟩
      have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm; omega
      have hlt : m < k := by rw [hm]; exact lt_mul_left hm0 hp.one_lt
      rw [hodd hp hp2 (m := ⟨m, hm0⟩) (hn.trans hm), ih m hlt ⟨m, hm0⟩ rfl]
      have : 2 ∣ m ↔ 2 ∣ k := by
        rw [hm]; exact ⟨fun h ↦ dvd_mul_of_dvd_right h p, fun h ↦
          (Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_primes Nat.prime_two hp).mpr
            (Ne.symm hp2)) h)⟩
      simp only [this]
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | hodd'
    · rw [← two_mul] at hm
      have hm2 : 2 ≤ m := by omega
      rcases Nat.even_or_odd m with ⟨m', hm'⟩ | hmo
      · -- `4 ∣ k`: the mod-4 congruence reduces to `m = k / 2`, still even.
        have hlt : m < k := by omega
        have h2m : 2 ∣ m := ⟨m', by omega⟩
        have hd := ψ_sub_ψ_dvd_four u (n := n) (m := ⟨m, by omega⟩) (hn.trans hm) h2m
        rw [ih m hlt ⟨m, by omega⟩ rfl] at hd
        simp only [h2m, ite_true] at hd
        rw [ite_eq_left ⟨m, hm⟩]
        obtain ⟨j, hj⟩ := hd
        rcases hpm n with h1 | h1 <;> rcases hpm 2 with h2 | h2 <;> rw [h1, h2] at hj ⊢ <;>
          (exfalso; rcases lt_trichotomy j 0 with h | h | h <;> nlinarith)
      · -- `k = 2m` with `m ≥ 3` odd: use an odd prime factor of `m`.
        have hm1 : m ≠ 1 := by omega
        have hp := Nat.minFac_prime hm1
        have hp2 : m.minFac ≠ 2 := fun h ↦ by
          have := Nat.minFac_dvd m; rw [h] at this
          exact (Nat.not_even_iff_odd.mpr hmo) (even_iff_two_dvd.mpr this)
        exact step _ hp hp2 (hm ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd m) 2)
    · have hp := Nat.minFac_prime hk1
      have hp2 : k.minFac ≠ 2 := fun h ↦ by
        have := Nat.minFac_dvd k; rw [h] at this
        exact (Nat.not_even_iff_odd.mpr hodd') (even_iff_two_dvd.mpr this)
      exact step _ hp hp2 (Nat.minFac_dvd k)

/-- DART's `SUBSET_000002` (units) for `RING_000220`: `{1, −1, 1 − e₂, e₂ − 1}`, as in the
`dart_data` issue #149 report. A unit is pinned down by `ψ₁, ψ₂ ∈ {±1}` (`R_220.ψ_unit`). -/
@[dart_ring_fact]
theorem R_220_units_eq : units R_220 = {1, -1, 1 - e 2, e 2 - 1} := by
  have he : ∀ n : ℕ+, ψ n (e 2) = if 2 ∣ (n : ℕ) then 2 else 0 := fun n ↦ by
    rw [ψ_e n (by norm_num)]; norm_num
  have hsq : (1 - e 2) * (1 - e 2) = 1 := eq_of_ψ_eq fun n ↦ by
    simp only [map_mul, map_sub, map_one, he]; split_ifs <;> norm_num
  ext u
  simp only [units, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hu
    have h1 := Int.isUnit_iff.mp (hu.map (ψ 1))
    have h2 := Int.isUnit_iff.mp (hu.map (ψ 2))
    have hval : ∀ n : ℕ+, ψ n u = if 2 ∣ (n : ℕ) then ψ 2 u else ψ 1 u := ψ_unit hu
    have key : ∀ c : R_220, ψ 1 c = ψ 1 u → ψ 2 c = ψ 2 u →
        (∀ n : ℕ+, ψ n c = if 2 ∣ (n : ℕ) then ψ 2 c else ψ 1 c) → u = c :=
      fun c hc1 hc2 hcv ↦ eq_of_ψ_eq fun n ↦ by rw [hval, hcv, hc1, hc2]
    have hc : ∀ (s t : ℤ) (c : R_220), (∀ n : ℕ+, ψ n c = if 2 ∣ (n : ℕ) then t else s) →
        (∀ n : ℕ+, ψ n c = if 2 ∣ (n : ℕ) then ψ 2 c else ψ 1 c) := fun s t c h n ↦ by
      rw [h n, h 1, h 2]; norm_num
    have v1 : ∀ n : ℕ+, ψ n (1 : R_220) = if 2 ∣ (n : ℕ) then 1 else 1 := by simp
    have v2 : ∀ n : ℕ+, ψ n (-1 : R_220) = if 2 ∣ (n : ℕ) then -1 else -1 := by simp
    have v3 : ∀ n : ℕ+, ψ n (1 - e 2) = if 2 ∣ (n : ℕ) then -1 else 1 := fun n ↦ by
      simp only [map_sub, map_one, he]; split_ifs <;> norm_num
    have v4 : ∀ n : ℕ+, ψ n (e 2 - 1) = if 2 ∣ (n : ℕ) then 1 else -1 := fun n ↦ by
      simp only [map_sub, map_one, he]; split_ifs <;> norm_num
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (key 1 (by simp [h1]) (by simp [h2]) (hc _ _ _ v1))
    · exact Or.inr (Or.inr (Or.inl (key _ (by rw [v3, h1]; norm_num) (by rw [v3, h2]; norm_num)
        (hc _ _ _ v3))))
    · exact Or.inr (Or.inr (Or.inr (key _ (by rw [v4, h1]; norm_num) (by rw [v4, h2]; norm_num)
        (hc _ _ _ v4))))
    · exact Or.inr (Or.inl (key _ (by simp [h1]) (by simp [h2]) (hc _ _ _ v2)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg
    · exact IsUnit.of_mul_eq_one _ hsq
    · rw [← neg_sub]; exact (IsUnit.of_mul_eq_one _ hsq).neg

end DartLean
