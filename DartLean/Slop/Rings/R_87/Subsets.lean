module

public import DartLean.Slop.Rings.R_87.Def
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import DartLean.Slop.Triangular.TriangularIdempotents
public import DartLean.Slop.Triangular.TriangularZeroDivisors
public import DartLean.Slop.Triangular.TriangularJacobson
public import DartLean.Slop.Rings.R_87.P_63
public import DartLean.Slop.Products.IdempotentsPi

@[expose] public section

open Quaternion

namespace DartLean

/-- **DART's `SUBSET_000006` for `RING_000087`**: the left singular ideal is `{0}`. -/
@[dart_ring_fact]
theorem R_87_singularIdeal_eq : singularIdeal R_87 = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp R_87_isLeftNonsingular

/-- **DART's `SUBSET_000005` for `RING_000087`**: the right singular ideal is `{0}`. -/
@[dart_ring_fact]
theorem R_87_singularIdeal_op_eq : singularIdeal R_87ᵐᵒᵖ = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp R_87_isLeftNonsingular_mop

/-- **Nilpotents** of the triangular ring: the matrices with vanishing diagonal (strictly upper
triangular), since the diagonal is reduced. -/
@[dart_ring_fact]
theorem R_87_nilpotents_eq :
    nilpotents (R_87) = {x | TrivSqZeroExt.fst x = 0} :=
  nilpotents_trivSqZeroExt_of_isReduced (R := ℂ × ℍ[ℝ]) (M := TriBimod ℂ ℍ[ℝ] R_87N)

/-- **Idempotents** of the triangular ring: `[[0,0],[0,0]]`, `[[1,0],[0,1]]` (with vanishing
off-diagonal entry), and the matrices `[[1,n],[0,0]]`, `[[0,n],[0,1]]` with arbitrary `n`. -/
theorem R_87_mem_idempotents_iff (x : R_87) :
    x ∈ idempotents R_87 ↔
      ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 0 ∧ (TrivSqZeroExt.snd x).val = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 1 ∧ (TrivSqZeroExt.snd x).val = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 1) :=
  Triangular.isIdempotentElem_iff_of_trivial_idempotents (A := ℂ) (B := ℍ[ℝ]) (N := R_87N)
    (fun _ => isIdempotentElem_iff_of_noZeroDivisors.mp) (fun _ => isIdempotentElem_iff_of_noZeroDivisors.mp) x

/-- `idempotents R_87` as a set (`R_87_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_87_idempotents_eq :
    (idempotents R_87 : Set R_87) =
      {x : R_87 |
        ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 0 ∧ (TrivSqZeroExt.snd x).val = 0)
        ∨ ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 1 ∧ (TrivSqZeroExt.snd x).val =
        0) ∨ ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 1)} :=
  Set.ext fun y => R_87_mem_idempotents_iff (x := y)

@[dart_ring_fact]
theorem R_87_units_eq :
    units R_87 = {x | (TrivSqZeroExt.fst x).1 ≠ 0 ∧ (TrivSqZeroExt.fst x).2 ≠ 0} := by
  ext x
  exact (TrivSqZeroExt.isUnit_iff_isUnit_fst (x := x)).trans
    (Prod.isUnit_iff.trans (and_congr isUnit_iff_ne_zero isUnit_iff_ne_zero))

@[dart_ring_fact]
theorem R_87_zeroDivisors_eq :
    zeroDivisors R_87 = {x | (TrivSqZeroExt.fst x).1 = 0 ∨ (TrivSqZeroExt.fst x).2 = 0} := by
  ext x
  refine (Triangular.mem_zeroDivisors_iff (A := ℂ) (B := ℍ[ℝ]) (N := R_87N) x).trans ?_
  constructor
  · rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩)
    · left
      have h0 : R_87emb x.fst.1 * R_87N.val n = 0 := h
      have hn' : R_87N.val n ≠ 0 := hn
      exact (map_eq_zero R_87emb).mp ((mul_eq_zero.mp h0).resolve_right hn')
    · right
      have h0 : R_87N.val n * x.fst.2 = 0 := h
      have hn' : R_87N.val n ≠ 0 := hn
      exact (mul_eq_zero.mp h0).resolve_left hn'
  · rintro (h | h)
    · left
      refine ⟨R_87N.of 1, fun h' => one_ne_zero (R_87N.of_eq_zero_iff.mp h'), ?_⟩
      change R_87emb x.fst.1 * (1 : ℍ[ℝ]) = 0
      rw [h]; simp
    · right
      refine ⟨R_87N.of 1, fun h' => one_ne_zero (R_87N.of_eq_zero_iff.mp h'), ?_⟩
      change (1 : ℍ[ℝ]) * x.fst.2 = 0
      rw [h]; simp

/-- **The prime radical** (`SUBSET_000011`): the elements with vanishing diagonal, since the
diagonal is reduced and the off-diagonal part is a nilpotent ideal. -/
theorem R_87_mem_primeRadical_iff (x : R_87) :
    x ∈ primeRadical R_87 ↔ TrivSqZeroExt.fst x = 0 := by
  exact TrivSqZeroExt.mem_primeRadical_iff_of_isReduced (R := ℂ × ℍ[ℝ]) (M := TriBimod ℂ ℍ[ℝ] R_87N) (x := x)

/-- `primeRadical R_87` as a set (`R_87_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_87_primeRadical_eq :
    (primeRadical R_87 : Set R_87) = {x : R_87 | TrivSqZeroExt.fst x = 0} :=
  Set.ext fun y => R_87_mem_primeRadical_iff (x := y)

/-- **The Jacobson radical** of the triangular ring `[[ℂ, ℍ], [0, ℍ]]`-type ring: the strictly
upper triangular matrices (both diagonal blocks are division rings). -/
theorem R_87_mem_jacobson_iff (x : R_87) : x ∈ Ring.jacobson R_87 ↔ TrivSqZeroExt.fst x = 0 :=
  Triangular.mem_jacobson_iff_of_jacobson_eq_bot (A := ℂ) (B := ℍ[ℝ]) (N := R_87N)
    (IsSemisimpleRing.jacobson_eq_bot ℂ) (IsSemisimpleRing.jacobson_eq_bot ℍ[ℝ]) (p := x)

/-- `Ring.jacobson R_87` as a set (`R_87_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_87_jacobson_eq :
    (Ring.jacobson R_87 : Set R_87) = {x : R_87 | TrivSqZeroExt.fst x = 0} :=
  Set.ext fun y => R_87_mem_jacobson_iff (x := y)

theorem R_87_mk_mem_jacobson_iff (a : ℂ) (b n : ℍ[ℝ]) :
    R_87.mk a b n ∈ Ring.jacobson R_87 ↔ a = 0 ∧ b = 0 := by
  rw [R_87_mem_jacobson_iff, show TrivSqZeroExt.fst (R_87.mk a b n) = (a, b) from R_87.fst_mk a b n,
    Prod.ext_iff]
  rfl

/-- **`SUBSET_000008` (left socle) for `RING_000087`: the first row `[[a, n], [0, 0]]`**, i.e.
the right annihilator of `J = [[0, ℍ], [0, 0]]`. -/
@[dart_ring_fact]
theorem R_87_socle_eq : (Ring.socle R_87 : Set R_87) = {x | x.fst.2 = 0} := by
  have : IsArtinianRing R_87 := P_63_left_R_87
  ext x
  obtain ⟨a, b, n, rfl⟩ := R_87.exists_mk x
  rw [SetLike.mem_coe, mem_socle_iff_of_isArtinianRing, Set.mem_ofPred_eq, R_87.fst_mk]
  constructor
  · intro h
    have h1 := h (R_87.mk 0 0 1) ((R_87_mk_mem_jacobson_iff _ _ _).mpr ⟨rfl, rfl⟩)
    rw [R_87.mk_mul_mk, ← R_87.mk_zero, R_87.mk_eq_mk_iff] at h1
    simpa using h1.2.2
  · intro hb j hj
    obtain ⟨a', b', n', rfl⟩ := R_87.exists_mk j
    obtain ⟨rfl, rfl⟩ := (R_87_mk_mem_jacobson_iff _ _ _).mp hj
    rw [R_87.mk_mul_mk, ← R_87.mk_zero, R_87.mk_eq_mk_iff]
    simp [show b = 0 from hb]

/-- **`SUBSET_000007` (right socle) for `RING_000087`: the second column `[[0, n], [0, b]]`**,
i.e. the left annihilator of `J`. -/
@[dart_ring_fact]
theorem R_87_socle_op_eq : (Ring.socle R_87ᵐᵒᵖ : Set R_87ᵐᵒᵖ) = {x | x.unop.fst.1 = 0} := by
  have : IsArtinianRing R_87ᵐᵒᵖ := P_63_right_R_87
  ext x
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  obtain ⟨a, b, n, rfl⟩ := R_87.exists_mk x
  rw [SetLike.mem_coe, op_mem_socle_iff_of_isArtinianRing, Set.mem_ofPred_eq, MulOpposite.unop_op,
    R_87.fst_mk]
  constructor
  · intro h
    have h1 := h (R_87.mk 0 0 1) ((R_87_mk_mem_jacobson_iff _ _ _).mpr ⟨rfl, rfl⟩)
    rw [R_87.mk_mul_mk, ← R_87.mk_zero, R_87.mk_eq_mk_iff] at h1
    have h2 : R_87emb a = 0 := by simpa using h1.2.2
    exact (map_eq_zero_iff R_87emb R_87emb.injective).mp h2
  · intro ha j hj
    obtain ⟨a', b', n', rfl⟩ := R_87.exists_mk j
    obtain ⟨rfl, rfl⟩ := (R_87_mk_mem_jacobson_iff _ _ _).mp hj
    rw [R_87.mk_mul_mk, ← R_87.mk_zero, R_87.mk_eq_mk_iff]
    simp [show a = 0 from ha]

end DartLean
