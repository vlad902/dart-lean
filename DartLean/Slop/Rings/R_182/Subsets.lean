module

public import DartLean.Slop.Rings.R_182.Def
public import DartLean.Slop.Socle.IdempotentSplitting
public import DartLean.Slop.Products.IdempotentsPi
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Rings.R_182.Properties
public import DartLean.Slop.Regular.CleanContinuous

@[expose] public section

namespace DartLean

/-- DART's `SUBSET_000003` for `RING_000182`: the nilpotents are `{0}`. -/
@[dart_ring_fact]
theorem R_182_nilpotents_eq : nilpotents R_182 = {0} := by
  have := R_182_isReduced
  ext x
  simp only [nilpotents, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.eq_zero, fun h ↦ h ▸ IsNilpotent.zero⟩

/-- DART's `SUBSET_000001` for `RING_000182`: the Jacobson radical is `{0}`.

In a von Neumann regular ring `x = x * y * x`, so `x * (1 - y * x) = 0`; if `x ∈ J` then
`y * x ∈ J`, so `1 - y * x` is a unit and `x = 0`. -/
@[dart_ring_fact]
theorem R_182_jacobson_eq : Ring.jacobson R_182 = ⊥ := by
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  rw [Submodule.mem_bot]
  obtain ⟨y, hy⟩ := R_182_isVonNeumannRegular x
  have hu : IsUnit (1 + (-y) * x) :=
    (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx) (-y)
  rw [neg_mul, ← sub_eq_add_neg] at hu
  have hz : x * (1 - y * x) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, ← hy, sub_self]
  exact (hu.mul_left_eq_zero).mp hz

/-- DART's `SUBSET_000005`/`SUBSET_000006` for `RING_000182`: both singular ideals are `{0}`.
Von Neumann regular rings are (left and right) nonsingular
(`CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular`), and von Neumann regularity is
side-symmetric (`P_14.symmetric`). -/
@[dart_ring_fact]
theorem R_182_singularIdeal_eq : singularIdeal R_182 = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp
    (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular R_182_isVonNeumannRegular)

@[dart_ring_fact]
theorem R_182_singularIdeal_op_eq : singularIdeal R_182ᵐᵒᵖ = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp
    (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular
      (P_14.symmetric R_182_isVonNeumannRegular))

open R_182 in
/-- **No nonzero idempotent of `R_182` is primitive.**

An idempotent of the limit is `ι n v` with `v ∈ ℚ^{2^n}` a `0/1` tuple.  At level `n+1` it is the
duplicated tuple `w = (v, v)`, and `u = (v, 0)` is an idempotent with `u * w = w * u = u`,
`u ≠ 0` (because `v ≠ 0`) and `u ≠ w` (they differ in the second half).  So `ι (n+1) u` splits
`ι n v` into two orthogonal nonzero pieces: the idempotent lattice of `R_182` is atomless. -/
theorem R_182_idempotent_splits (e : R_182) (he : e * e = e) (he0 : e ≠ 0) :
    ∃ g : R_182, g * g = g ∧ g * e = g ∧ e * g = g ∧ g ≠ 0 ∧ g ≠ e := by
  obtain ⟨n, v, rfl⟩ := exists_ι e
  have hv : v * v = v := ι_injective n (by rw [map_mul]; exact he)
  have hv0 : v ≠ 0 := fun h ↦ he0 (by rw [h, map_zero])
  have hvsq : ∀ t : Fin (2 ^ n), v t * v t = v t := fun t ↦ congrFun hv t
  have hsucc : n ≤ n + 1 := Nat.le_succ n
  set w : G (n + 1) := f n (n + 1) hsucc v with hwdef
  have hw : ι (n + 1) w = ι n v := DirectLimit.mk_apply n (n + 1) v hsucc
  have hwapp : ∀ k : Fin (2 ^ (n + 1)), w k = v (idx n k) := fun _ ↦ rfl
  set u : G (n + 1) := fun k ↦ if k.val < 2 ^ n then v (idx n k) else 0 with hudef
  have huu : u * u = u := by
    funext k
    by_cases h : k.val < 2 ^ n <;> simp [hudef, h, hvsq]
  have huw : u * w = u := by
    funext k
    by_cases h : k.val < 2 ^ n <;> simp [hudef, hwapp, h, hvsq]
  have hwu : w * u = u := by rw [mul_comm]; exact huw
  obtain ⟨j, hj⟩ : ∃ j : Fin (2 ^ n), v j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv0 (funext fun t ↦ hc t)
  have hk0 : j.val < 2 ^ (n + 1) :=
    lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by norm_num) hsucc)
  have hk1 : j.val + 2 ^ n < 2 ^ (n + 1) := by
    have hjlt := j.isLt
    rw [pow_succ]
    omega
  have hidx0 : idx n (⟨j.val, hk0⟩ : Fin (2 ^ (n + 1))) = j :=
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hidx1 : idx n (⟨j.val + 2 ^ n, hk1⟩ : Fin (2 ^ (n + 1))) = j :=
    Fin.ext ((Nat.add_mod_right j.val (2 ^ n)).trans (Nat.mod_eq_of_lt j.isLt))
  have hu0 : u ≠ 0 := by
    intro hc
    exact hj (by simpa [hudef, j.isLt, hidx0] using congrFun hc (⟨j.val, hk0⟩ : Fin (2 ^ (n + 1))))
  have huwne : u ≠ w := by
    intro hc
    refine hj ?_
    have hlt : ¬ (j.val + 2 ^ n < 2 ^ n) := Nat.not_lt.mpr (Nat.le_add_left _ _)
    have := congrFun hc (⟨j.val + 2 ^ n, hk1⟩ : Fin (2 ^ (n + 1)))
    simp only [hudef, hwapp, hidx1, hlt, ite_false] at this
    exact this.symm
  refine ⟨ι (n + 1) u, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_mul, huu]
  · rw [← hw, ← map_mul, huw]
  · rw [← hw, ← map_mul, hwu]
  · intro hc
    exact hu0 (ι_injective (n + 1) (by rw [hc, map_zero]))
  · intro hc
    rw [← hw] at hc
    exact huwne (ι_injective (n + 1) hc)

/-- DART's `SUBSET_000007`/`SUBSET_000008` for `RING_000182`: both socles are `{0}`.

`R_182` is von Neumann regular, so a minimal left ideal would be `R ∙ e` for a *primitive*
idempotent `e`; `R_182_idempotent_splits` says there are none. -/
@[dart_ring_fact]
theorem R_182_socle_eq : Ring.socle R_182 = ⊥ :=
  socle_eq_bot_of_isVonNeumannRegular_of_splits R_182_isVonNeumannRegular R_182_idempotent_splits

@[dart_ring_fact]
theorem R_182_socle_op_eq : Ring.socle R_182ᵐᵒᵖ = ⊥ :=
  socle_mop_eq_bot_of_isVonNeumannRegular_of_splits R_182_isVonNeumannRegular
    R_182_idempotent_splits

/-- **Idempotents** of `lim ℚ^{2^n}`: the images of the `0/1`-vectors in some `ℚ^{2^n}`. -/
theorem R_182_mem_idempotents_iff (e : R_182) :
    e ∈ idempotents R_182 ↔
      ∃ (n : ℕ) (v : R_182.G n), (∀ k, v k = 0 ∨ v k = 1) ∧ e = R_182.ι n v := by
  constructor
  · intro he
    obtain ⟨n, x, rfl⟩ := R_182.exists_ι e
    refine ⟨n, x, ?_, rfl⟩
    have : IsIdempotentElem x := by
      refine R_182.ι_injective n ?_
      rw [map_mul]
      exact he
    exact fun k => isIdempotentElem_pi_iff.mp this k
  · rintro ⟨n, v, hv, rfl⟩
    exact (isIdempotentElem_pi_iff.mpr hv).map (R_182.ι n)

/-- `idempotents R_182` as a set (`R_182_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_182_idempotents_eq :
    (idempotents R_182 : Set R_182) =
      {e : R_182 | ∃ (n : ℕ) (v : R_182.G n), (∀ k, v k = 0 ∨ v k = 1) ∧ e = R_182.ι n v} :=
  Set.ext fun y => R_182_mem_idempotents_iff (e := y)

/-- `R_182` is von Neumann regular, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_182_zeroDivisors_eq : zeroDivisors R_182 = (units R_182)ᶜ :=
  zeroDivisors_eq_compl_units_of_vnr P_14_R_182

open R_182 in
/-- The units of `lim ℚ^{2^n}` are the elements represented by tuples with no zero entry.  (A zero
entry `vₖ = 0` gives `v · eₖ = 0` with `eₖ ≠ 0`, which survives in the limit.) -/
theorem R_182_mem_units_iff (x : R_182) :
    x ∈ units R_182 ↔ ∃ (n : ℕ) (v : G n), x = ι n v ∧ ∀ k, v k ≠ 0 := by
  classical
  constructor
  · intro hx
    obtain ⟨n, v, rfl⟩ := exists_ι x
    refine ⟨n, v, rfl, fun k hk => ?_⟩
    set e : G n := Pi.single k 1 with he
    have hve : v * e = 0 := by
      funext j
      by_cases hj : j = k
      · subst hj; simp [e, hk]
      · simp [e, hj]
    have he0 : e ≠ 0 := fun h => by simpa [e] using congrFun h k
    have h1 : ι n e = 0 := by
      obtain ⟨u, hu⟩ := hx
      have : (↑u⁻¹ : R_182) * (ι n v * ι n e) = ι n e := by
        rw [← mul_assoc, ← hu, u.inv_mul, one_mul]
      rw [← this, ← map_mul, hve, map_zero, mul_zero]
    exact he0 (ι_injective n (by rw [h1, map_zero]))
  · rintro ⟨n, v, rfl, hv⟩
    exact (Pi.isUnit_iff.mpr fun k => isUnit_iff_ne_zero.mpr (hv k)).map (ι n)

open R_182 in
/-- `units R_182` as a set (`R_182_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_182_units_eq :
    (units R_182 : Set R_182) = {x : R_182 | ∃ (n : ℕ) (v : G n), x = ι n v ∧ ∀ k, v k ≠ 0} :=
  Set.ext fun y => R_182_mem_units_iff (x := y)

end DartLean
