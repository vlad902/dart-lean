module

public import DartLean.Slop.Rings.R_183.Def
public import DartLean.Slop.Socle.IdempotentSplitting
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Rings.R_183.Properties
public import DartLean.Slop.Regular.CleanContinuous

@[expose] public section

namespace DartLean

open BlockDoubling

/-- DART's `SUBSET_000001` for `RING_000183`: the Jacobson radical is `{0}`.

Von Neumann regular rings are semiprimitive: `x = x * y * x` gives `x * (1 - y * x) = 0`, and
`1 - y * x` is a unit when `x ∈ J`. -/
@[dart_ring_fact]
theorem R_183_jacobson_eq : Ring.jacobson R_183 = ⊥ := by
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  rw [Submodule.mem_bot]
  obtain ⟨y, hy⟩ := R_183_isVonNeumannRegular x
  have hu : IsUnit (1 + (-y) * x) :=
    (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx) (-y)
  rw [neg_mul, ← sub_eq_add_neg] at hu
  have hz : x * (1 - y * x) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, ← hy, sub_self]
  exact (hu.mul_left_eq_zero).mp hz

/-- DART's `SUBSET_000005`/`SUBSET_000006` for `RING_000183`: both singular ideals are `{0}`.
Von Neumann regular rings are (left and right) nonsingular. -/
@[dart_ring_fact]
theorem R_183_singularIdeal_eq : singularIdeal R_183 = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp
    (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular R_183_isVonNeumannRegular)

@[dart_ring_fact]
theorem R_183_singularIdeal_op_eq : singularIdeal R_183ᵐᵒᵖ = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp
    (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular
      (P_14.symmetric R_183_isVonNeumannRegular))

open Matrix in
/-- **No nonzero idempotent of `R_183` is primitive.**

An idempotent of the limit is `ι n A` with `A ∈ M_{2^n}(ℚ)` idempotent.  At level `n+1` it is the
block-diagonal `[[A,0],[0,A]]`, and `[[A,0],[0,0]]` is an idempotent `u` with
`u * w = w * u = u`, `u ≠ 0` and `u ≠ w` (they differ in the second block).  So `ι (n+1) u` splits
`ι n A` into two orthogonal nonzero pieces: the idempotent lattice of `R_183` is atomless. -/
theorem R_183_idempotent_splits (e : R_183) (he : e * e = e) (he0 : e ≠ 0) :
    ∃ g : R_183, g * g = g ∧ g * e = g ∧ e * g = g ∧ g ≠ 0 ∧ g ≠ e := by
  obtain ⟨n, A, rfl⟩ := R_183.exists_ι e
  have hA : A * A = A := R_183.ι_injective n (by rw [map_mul]; exact he)
  have hA0 : A ≠ 0 := fun h ↦ he0 (by rw [h, map_zero])
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hA0
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  have hAij : A i j ≠ 0 := hj
  have hsucc : n ≤ n + 1 := Nat.le_succ n
  set bd := Matrix.blockDiagonalRingHom (I n) (Fin 2) ℚ with hbd
  set D : Fin 2 → Mat n := fun _ ↦ A with hD
  set F : Fin 2 → Mat n := fun c ↦ if c = 0 then A else 0 with hF
  -- the image of `A` at level `n+1` is the block-diagonal `[[A,0],[0,A]] = bd D`
  have hwbd : matHom n (n + 1) hsucc A = bd D := by
    rw [show matHom n (n + 1) hsucc = tower dbl n (n + 1) hsucc from rfl,
      tower_succ dbl n n (le_refl n) hsucc]
    simp only [RingHom.comp_apply, tower_self, RingHom.id_apply]
    rfl
  have hw : R_183.ι (n + 1) (bd D) = R_183.ι n A := by
    rw [← hwbd]; exact DirectLimit.mk_apply n (n + 1) A hsucc
  -- `F` is idempotent and absorbs `D` on both sides
  have hFF : F * F = F := by
    funext c
    by_cases h : c = 0 <;> simp [hF, h, hA]
  have hFD : F * D = F := by
    funext c
    by_cases h : c = 0 <;> simp [hF, hD, h, hA]
  have hDF : D * F = F := by
    funext c
    by_cases h : c = 0 <;> simp [hF, hD, h, hA]
  refine ⟨R_183.ι (n + 1) (bd F), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, hFF]
  · rw [← hw, ← map_mul, ← map_mul, hFD]
  · rw [← hw, ← map_mul, ← map_mul, hDF]
  · intro hc
    refine hAij ?_
    have hF0 : bd F = 0 := R_183.ι_injective (n + 1) (by rw [hc, map_zero])
    have := congrFun (congrFun hF0 ((i, 0) : I n × Fin 2)) ((j, 0) : I n × Fin 2)
    simpa [hbd, hF] using this
  · intro hc
    refine hAij ?_
    rw [← hw] at hc
    have hFD' : bd F = bd D := R_183.ι_injective (n + 1) hc
    have := congrFun (congrFun hFD' ((i, 1) : I n × Fin 2)) ((j, 1) : I n × Fin 2)
    simpa [hbd, hF, hD] using this.symm

/-- DART's `SUBSET_000007`/`SUBSET_000008` for `RING_000183`: both socles are `{0}`.

`R_183` is von Neumann regular, so a minimal left ideal would be `R ∙ e` for a *primitive*
idempotent `e`; `R_183_idempotent_splits` says there are none. -/
@[dart_ring_fact]
theorem R_183_socle_eq : Ring.socle R_183 = ⊥ :=
  socle_eq_bot_of_isVonNeumannRegular_of_splits R_183_isVonNeumannRegular R_183_idempotent_splits

@[dart_ring_fact]
theorem R_183_socle_op_eq : Ring.socle R_183ᵐᵒᵖ = ⊥ :=
  socle_mop_eq_bot_of_isVonNeumannRegular_of_splits R_183_isVonNeumannRegular
    R_183_idempotent_splits

/-- `R_183` is von Neumann regular, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_183_zeroDivisors_eq : zeroDivisors R_183 = (units R_183)ᶜ :=
  zeroDivisors_eq_compl_units_of_vnr P_14_R_183

open BlockDoubling R_183 in
/-- The units of `lim M_{2^n}(ℚ)` are the elements represented by invertible matrices.  (A singular
representative `A` has a nonzero `B` with `AB = 0`, which survives in the limit.) -/
theorem R_183_mem_units_iff (x : R_183) :
    x ∈ units R_183 ↔ ∃ (n : ℕ) (A : Mat n), x = ι n A ∧ A.det ≠ 0 := by
  constructor
  · intro hx
    obtain ⟨n, A, rfl⟩ := exists_ι x
    refine ⟨n, A, rfl, fun hdet => ?_⟩
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    set B : Mat n := Matrix.of fun i _ => v i with hB
    have hAB : A * B = 0 := by
      ext i j
      have := congrFun hv i
      simpa [B, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    have hB0 : B ≠ 0 := by
      intro h
      apply hv0
      funext i
      obtain ⟨j⟩ : Nonempty (I n) := ⟨(rkEquiv n).symm ⟨0, by positivity⟩⟩
      simpa [B] using congrFun (congrFun h i) j
    have h1 : ι n B = 0 := by
      obtain ⟨u, hu⟩ := hx
      have : (↑u⁻¹ : R_183) * (ι n A * ι n B) = ι n B := by
        rw [← mul_assoc, ← hu, u.inv_mul, one_mul]
      rw [← this, ← map_mul, hAB, map_zero, mul_zero]
    exact hB0 (ι_injective n (by rw [h1, map_zero]))
  · rintro ⟨n, A, rfl, hA⟩
    exact ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)).map (ι n)

open BlockDoubling R_183 in
/-- `units R_183` as a set (`R_183_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_183_units_eq :
    (units R_183 : Set R_183) = {x : R_183 | ∃ (n : ℕ) (A : Mat n), x = ι n A ∧ A.det ≠ 0} :=
  Set.ext fun y => R_183_mem_units_iff (x := y)

open BlockDoubling R_183 in
/-- **Nilpotents** of `lim M_{2^n}(ℚ)`: the elements represented by a matrix `A ∈ M_{2^n}(ℚ)` with
`A ^ (2 ^ n) = 0`. -/
theorem R_183_mem_nilpotents_iff (x : R_183) :
    x ∈ nilpotents R_183 ↔ ∃ (n : ℕ) (A : Mat n), x = ι n A ∧ A ^ (2 ^ n) = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨n, A, rfl⟩ := exists_ι x
    have hA : IsNilpotent A := ⟨k, ι_injective n (by rw [map_pow, hk, map_zero])⟩
    rw [matrix_isNilpotent_iff_pow_card_eq_zero, card_I] at hA
    exact ⟨n, A, rfl, hA⟩
  · rintro ⟨n, A, rfl, hA⟩
    exact ⟨2 ^ n, by rw [← map_pow, hA, map_zero]⟩

open BlockDoubling R_183 in
/-- `nilpotents R_183` as a set (`R_183_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_183_nilpotents_eq :
    (nilpotents R_183 : Set R_183) =
      {x : R_183 | ∃ (n : ℕ) (A : Mat n), x = ι n A ∧ A ^ (2 ^ n) = 0} :=
  Set.ext fun y => R_183_mem_nilpotents_iff (x := y)

open BlockDoubling R_183 in
/-- **Idempotents** of `lim M_{2^n}(ℚ)`: the elements represented by a matrix acting on `ℚ^{2^n}`
as a projection onto a subspace along a complement. -/
theorem R_183_mem_idempotents_iff (x : R_183) :
    x ∈ idempotents R_183 ↔ ∃ (n : ℕ) (A : Mat n), x = ι n A ∧
      ∃ (p q : Submodule ℚ (I n → ℚ)) (h : IsCompl p q), Matrix.toLin' A = p.projection q h := by
  constructor
  · intro hx
    obtain ⟨n, A, rfl⟩ := exists_ι x
    have hA : A * A = A := ι_injective n (by rw [map_mul]; exact hx)
    exact ⟨n, A, rfl, (matrix_isIdempotentElem_iff_exists_projection A).mp hA⟩
  · rintro ⟨n, A, rfl, hA⟩
    have hA' : A * A = A := (matrix_isIdempotentElem_iff_exists_projection A).mpr hA
    change ι n A * ι n A = ι n A
    rw [← map_mul, hA']

open BlockDoubling R_183 in
/-- `idempotents R_183` as a set (`R_183_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_183_idempotents_eq :
    (idempotents R_183 : Set R_183) =
      {x : R_183 | ∃ (n : ℕ) (A : Mat n), x = ι n A ∧ ∃ (p q : Submodule ℚ (I n → ℚ))
        (h : IsCompl p q), Matrix.toLin' A = p.projection q h} :=
  Set.ext fun y => R_183_mem_idempotents_iff (x := y)

end DartLean
