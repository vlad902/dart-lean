module

public import DartLean.Slop.Rings.R_97.PuninskiSocle
public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import DartLean.Slop.Triangular.TriangularIdempotents
public import DartLean.Slop.Triangular.TriangularJacobson
public import DartLean.Slop.Triangular.TriangularZeroDivisors
public import DartLean.Slop.Products.IdempotentsPi
public import DartLean.Slop.Socle.SocleSingularConstructions
import DartLean.Slop.Rings.R_46.Top

@[expose] public section

namespace DartLean

section

open Triangular MulOpposite

/-- Local shorthand: the underlying `Triangular` type of `R_97` (definitionally `R_97`). -/
local notation "T97" => Triangular R_69 ℤ_[2] Zpinf

/-! ## `SUBSET_000005` for `RING_000097`: the right singular ideal

DART records the right singular ideal of `R = [[ℤ_(2), ℤ_{2^∞}], [0, ℤ₂]]` as
`[[2ℤ_(2), ℤ_{2^∞}], [0, 0]]` (`CITE_000212`, Puninski).  That is the set

`U_97 = {[[a, n], [0, 0]] : 2 ∣ a}`,

and `Z(R_R) = singularIdeal R_97ᵐᵒᵖ`, so the theorem below is
`(singularIdeal R_97ᵐᵒᵖ : Set _) = op '' U_97`.

**Why it is exactly this set.**  Write `t = [[a, n], [0, b]]`; the right annihilator is
`r(t) = {[[a', n'], [0, b']] : a a' = 0, b b' = 0, a n' + n b' = 0}`.

* If `b ≠ 0`, then `r(t) ∩ e₂₂R = 0` (`ℤ₂` is a domain), and `e₂₂R ≠ 0` — not essential.
* If `b = 0` but `a` is a unit, then `r(t) ∩ [[0, ℤ_{2^∞}], [0, 0]] = 0` — not essential.
  (In the local ring `ℤ_(2)`, "`a` is a unit" is exactly "`2 ∤ a`".)
* If `b = 0` and `2 ∣ a`, then `r(t)` **is** essential.  Given `0 ≠ s = [[a', n'], [0, b']]`, one
  of three multipliers pushes it into `r(t)`:
  - `b' ≠ 0`: multiply by `[[0,0],[0,2^j]]` for `2^j` killing both `n` and `n'`, landing on
    `[[0,0],[0,b'2^j]] ≠ 0`;
  - `b' = 0 ≠ a'`: multiply by `[[0, n''], [0, 0]]` where `a' n'' = 1/2` (divisibility of
    `ℤ_{2^∞}`), landing on `[[0, 1/2], [0, 0]] ≠ 0`;
  - `a' = b' = 0 ≠ n'`: multiply by `[[0,0],[0,β]]` where `β n' = 1/2`, again landing on
    `[[0, 1/2], [0, 0]]`.
  In each case the target is killed by `t` because `2 ∣ a` kills the order-`2` element `1/2`
  (`Zpinf.two_smul_gen_one`) and because `2^j` kills `n`.

So DART's value is **correct**. -/

/-! ### The recorded set -/

/-- DART's `SUBSET_000005` value for `RING_000097`: `[[2ℤ_(2), ℤ_{2^∞}], [0, 0]]`. -/
def U_97 : Set T97 := {x : T97 | entB x = 0 ∧ (2 : R_69) ∣ entA x}

theorem mem_U_97 {x : T97} : x ∈ U_97 ↔ entB x = 0 ∧ (2 : R_69) ∣ entA x := Iff.rfl

/-! ### The computation -/

private theorem leftAnn_op_mem {t s : T97} :
    (op s : T97ᵐᵒᵖ) ∈ leftAnnihilator {(op t : T97ᵐᵒᵖ)} ↔ t * s = 0 := by
  rw [mem_leftAnnihilator_singleton, ← op_mul, op_eq_zero_iff]

/-- **The essential half**: for `t = [[a, n], [0, 0]]` with `2 ∣ a`, the right annihilator of `t`
is an essential right ideal. -/
theorem isEssential_leftAnnihilator_op_of_mem_U_97 {t : T97} (ht : t ∈ U_97) :
    IsEssential (leftAnnihilator {(op t : T97ᵐᵒᵖ)}) := by
  obtain ⟨hb, ha⟩ := ht
  refine isEssential_of_forall_exists_smul fun z hz => ?_
  obtain ⟨s, rfl⟩ : ∃ s : T97, z = op s := ⟨z.unop, (op_unop z).symm⟩
  have hs0 : s ≠ 0 := fun h => hz (by rw [h, op_zero])
  by_cases hb' : entB s = 0
  · by_cases ha' : entA s = 0
    · -- `s = [[0, n'], [0, 0]]` with `n' ≠ 0`
      have hn' : entN s ≠ 0 := fun h => hs0 (eq_zero_iff.mpr ⟨ha', hb', h⟩)
      obtain ⟨β, hβ⟩ := Zpinf.exists_smul_eq_gen_one hn'
      have hprod : s * (mk (0 : R_69) β (0 : Zpinf) : T97)
          = (mk (0 : R_69) (0 : ℤ_[2]) (Zpinf.gen 1) : T97) := by
        refine ext' ?_ ?_ ?_
        · simp [ha']
        · simp [hb']
        · rw [entN_mul]
          simp only [entN_mk, entB_mk, smul_zero, zero_add, Zpinf.op_smul_eq, hβ, entN_mk]
      refine ⟨op (mk (0 : R_69) β (0 : Zpinf)), ?_, ?_⟩
      · rw [smul_eq_mul, ← op_mul, hprod, Ne, op_eq_zero_iff, eq_zero_iff]
        simp [Zpinf.gen_one_ne_zero]
      · rw [smul_eq_mul, ← op_mul, hprod, leftAnn_op_mem, eq_zero_iff]
        refine ⟨by simp, by simp [hb], ?_⟩
        rw [entN_mul]
        simp only [entN_mk, entB_mk, MulOpposite.op_zero, zero_smul, add_zero]
        exact Zpinf.smul_gen_one_eq_zero_of_two_dvd ha
    · -- `s = [[a', n'], [0, 0]]` with `a' ≠ 0`
      obtain ⟨m, hm⟩ := Zpinf.exists_r69_smul_eq ha' (Zpinf.gen 1)
      have hprod : s * (mk (0 : R_69) (0 : ℤ_[2]) m : T97)
          = (mk (0 : R_69) (0 : ℤ_[2]) (Zpinf.gen 1) : T97) := by
        refine ext' ?_ ?_ ?_
        · simp
        · simp [hb']
        · rw [entN_mul]
          simp only [entN_mk, entB_mk, MulOpposite.op_zero, zero_smul, add_zero, hm, entN_mk]
      refine ⟨op (mk (0 : R_69) (0 : ℤ_[2]) m), ?_, ?_⟩
      · rw [smul_eq_mul, ← op_mul, hprod, Ne, op_eq_zero_iff, eq_zero_iff]
        simp [Zpinf.gen_one_ne_zero]
      · rw [smul_eq_mul, ← op_mul, hprod, leftAnn_op_mem, eq_zero_iff]
        refine ⟨by simp, by simp [hb], ?_⟩
        rw [entN_mul]
        simp only [entN_mk, entB_mk, MulOpposite.op_zero, zero_smul, add_zero]
        exact Zpinf.smul_gen_one_eq_zero_of_two_dvd ha
  · -- `s = [[a', n'], [0, b']]` with `b' ≠ 0`
    obtain ⟨k₁, hk₁⟩ := Zpinf.exists_two_pow_smul_eq_zero (entN t)
    obtain ⟨k₂, hk₂⟩ := Zpinf.exists_two_pow_smul_eq_zero (entN s)
    have hjt : ((2 : ℤ_[2]) ^ (max k₁ k₂)) • entN t = 0 :=
      Zpinf.two_pow_smul_eq_zero_of_le hk₁ (le_max_left _ _)
    have hjs : ((2 : ℤ_[2]) ^ (max k₁ k₂)) • entN s = 0 :=
      Zpinf.two_pow_smul_eq_zero_of_le hk₂ (le_max_right _ _)
    have hpow : ((2 : ℤ_[2]) ^ (max k₁ k₂)) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hprod : s * (mk (0 : R_69) ((2 : ℤ_[2]) ^ (max k₁ k₂)) (0 : Zpinf) : T97)
        = (mk (0 : R_69) (entB s * (2 : ℤ_[2]) ^ (max k₁ k₂)) (0 : Zpinf) : T97) := by
      refine ext' ?_ ?_ ?_
      · simp
      · simp
      · rw [entN_mul]
        simp only [entN_mk, entB_mk, smul_zero, zero_add, Zpinf.op_smul_eq, hjs, entN_mk]
    refine ⟨op (mk (0 : R_69) ((2 : ℤ_[2]) ^ (max k₁ k₂)) (0 : Zpinf)), ?_, ?_⟩
    · rw [smul_eq_mul, ← op_mul, hprod, Ne, op_eq_zero_iff, eq_zero_iff]
      rintro ⟨-, h2, -⟩
      simp only [entB_mk] at h2
      rcases mul_eq_zero.mp h2 with h | h
      · exact hb' h
      · exact hpow h
    · rw [smul_eq_mul, ← op_mul, hprod, leftAnn_op_mem, eq_zero_iff]
      refine ⟨by simp, by simp [hb], ?_⟩
      rw [entN_mul]
      simp only [entN_mk, entB_mk, smul_zero, zero_add, MulOpposite.op_mul, mul_smul,
        Zpinf.op_smul_eq]
      rw [smul_comm, hjt, smul_zero]

/-- **The non-essential half, case `b ≠ 0`**: the annihilator misses the whole second row. -/
theorem not_isEssential_of_entB_ne_zero {t : T97} (hb : entB t ≠ 0) :
    ¬ IsEssential (leftAnnihilator {(op t : T97ᵐᵒᵖ)}) := by
  intro hess
  refine hess (rowTwo : Ideal T97ᵐᵒᵖ) ?_ ?_
  · refine (Submodule.ne_bot_iff _).mpr ⟨op (mk (0 : R_69) (1 : ℤ_[2]) (0 : Zpinf)), ?_, ?_⟩
    · exact ⟨by simp, by simp⟩
    · rw [Ne, op_eq_zero_iff, eq_zero_iff]
      simp
  · refine le_bot_iff.mp fun z hz => ?_
    obtain ⟨hann, hA, hN⟩ := hz
    rw [Submodule.mem_bot, ← op_unop z, ← op_zero]
    refine congrArg op (eq_zero_iff.mpr ⟨hA, ?_, hN⟩)
    have h0 : t * z.unop = 0 := by
      have h := hann
      rw [SetLike.mem_coe, ← op_unop z, leftAnn_op_mem] at h
      exact h
    have h2 : entB t * entB z.unop = 0 := by
      rw [← entB_mul, h0, entB_zero]
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hb
    · exact h

/-- **The non-essential half, case `a` a unit**: the annihilator misses the off-diagonal. -/
theorem not_isEssential_of_isUnit_entA {t : T97} (_hb : entB t = 0) (ha : IsUnit (entA t)) :
    ¬ IsEssential (leftAnnihilator {(op t : T97ᵐᵒᵖ)}) := by
  intro hess
  refine hess (rowOff : Ideal T97ᵐᵒᵖ) ?_ ?_
  · refine (Submodule.ne_bot_iff _).mpr
      ⟨op (mk (0 : R_69) (0 : ℤ_[2]) (Zpinf.gen 1)), ?_, ?_⟩
    · exact ⟨by simp, by simp⟩
    · rw [Ne, op_eq_zero_iff, eq_zero_iff]
      simp [Zpinf.gen_one_ne_zero]
  · refine le_bot_iff.mp fun z hz => ?_
    obtain ⟨hann, hA, hB⟩ := hz
    rw [Submodule.mem_bot, ← op_unop z, ← op_zero]
    refine congrArg op (eq_zero_iff.mpr ⟨hA, hB, ?_⟩)
    have h0 : t * z.unop = 0 := by
      have h := hann
      rw [SetLike.mem_coe, ← op_unop z, leftAnn_op_mem] at h
      exact h
    have h3 : entA t • entN z.unop = 0 := by
      have := congrArg entN h0
      rw [entN_mul, entN_zero, hB, MulOpposite.op_zero, zero_smul, add_zero] at this
      exact this
    exact Zpinf.eq_zero_of_isUnit_smul ha h3

/-- **DART's `SUBSET_000005` for `RING_000097`**: the right singular ideal is
`[[2ℤ_(2), ℤ_{2^∞}], [0, 0]]`. -/
@[dart_ring_fact]
theorem R_97_singularIdeal_op_eq :
    (singularIdeal R_97ᵐᵒᵖ : Set R_97ᵐᵒᵖ) = op '' U_97 := by
  ext z
  rw [SetLike.mem_coe, ← op_unop z, mem_singularIdeal]
  constructor
  · intro hess
    refine ⟨z.unop, ?_, rfl⟩
    rw [mem_U_97]
    by_cases hb : entB z.unop = 0
    · refine ⟨hb, ?_⟩
      by_contra hdvd
      exact not_isEssential_of_isUnit_entA hb (R_69_isUnit_of_not_two_dvd hdvd) hess
    · exact absurd hess (not_isEssential_of_entB_ne_zero hb)
  · rintro ⟨x, hx, hxz⟩
    have hxu : x = z.unop := op_injective hxz
    subst hxu
    exact isEssential_leftAnnihilator_op_of_mem_U_97 hx

/-- **Nilpotents** of the triangular ring: the matrices with vanishing diagonal (strictly upper
triangular), since the diagonal is reduced. -/
@[dart_ring_fact]
theorem R_97_nilpotents_eq :
    nilpotents (R_97) = {x | TrivSqZeroExt.fst x = 0} :=
  nilpotents_trivSqZeroExt_of_isReduced (R := R_69 × ℤ_[2]) (M := TriBimod R_69 ℤ_[2] Zpinf)

/-- **Idempotents** of the triangular ring: `[[0,0],[0,0]]`, `[[1,0],[0,1]]` (with vanishing
off-diagonal entry), and the matrices `[[1,n],[0,0]]`, `[[0,n],[0,1]]` with arbitrary `n`. -/
theorem R_97_mem_idempotents_iff (x : R_97) :
    x ∈ idempotents (R_97) ↔
      ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 0 ∧ (TrivSqZeroExt.snd x).val = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 1 ∧ (TrivSqZeroExt.snd x).val = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 1) := by
  exact Triangular.isIdempotentElem_iff_of_trivial_idempotents (A := R_69) (B := ℤ_[2]) (N := Zpinf)
    (fun _ => isIdempotentElem_iff_of_noZeroDivisors.mp) (fun _ => isIdempotentElem_iff_of_noZeroDivisors.mp) x

/-- `idempotents (R_97)` as a set (`R_97_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_97_idempotents_eq :
    (idempotents (R_97) : Set R_97) =
      {x : R_97 |
        ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 0 ∧ (TrivSqZeroExt.snd x).val = 0)
        ∨ ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 1 ∧ (TrivSqZeroExt.snd x).val =
        0) ∨ ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 1)} :=
  Set.ext fun y => R_97_mem_idempotents_iff (x := y)

/-- **The Jacobson radical** of `[[ℤ_(2), ℤ_{2^∞}], [0, ℤ_2]]`: the matrices with both diagonal
entries divisible by `2`. -/
theorem R_97_mem_jacobson_iff (x : R_97) :
    x ∈ Ring.jacobson R_97 ↔ (2 : R_69) ∣ (TrivSqZeroExt.fst x).1 ∧ (2 : ℤ_[2]) ∣ (TrivSqZeroExt.fst x).2 := by
  refine (Triangular.mem_jacobson_iff' (A := R_69) (B := ℤ_[2]) (N := Zpinf) (p := x)).trans ?_
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : Ring.jacobson R_69 = Ideal.span {(2 : R_69)} := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact R_69_maximalIdeal_eq
  have h2 : Ring.jacobson ℤ_[2] = Ideal.span {(2 : ℤ_[2])} := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact PadicInt.maximalIdeal_eq_span_p (p := 2)
  rw [h1, h2, Ideal.mem_span_singleton, Ideal.mem_span_singleton]

/-- `Ring.jacobson R_97` as a set (`R_97_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_97_jacobson_eq :
    (Ring.jacobson R_97 : Set R_97) =
      {x : R_97 | (2 : R_69) ∣ (TrivSqZeroExt.fst x).1 ∧ (2 : ℤ_[2]) ∣ (TrivSqZeroExt.fst x).2} :=
  Set.ext fun y => R_97_mem_jacobson_iff (x := y)

/-- **The prime radical** of `[[ℤ_(2), ℤ_{2^∞}], [0, ℤ_2]]`: the strictly upper triangular
matrices (the diagonal `ℤ_(2) × ℤ_2` is reduced). -/
theorem R_97_mem_primeRadical_iff (x : R_97) :
    x ∈ primeRadical R_97 ↔ TrivSqZeroExt.fst x = 0 :=
  TrivSqZeroExt.mem_primeRadical_iff_of_isReduced (R := R_69 × ℤ_[2]) (M := TriBimod R_69 ℤ_[2] Zpinf)
    (x := x)

/-- `primeRadical R_97` as a set (`R_97_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_97_primeRadical_eq :
    (primeRadical R_97 : Set R_97) = {x : R_97 | TrivSqZeroExt.fst x = 0} :=
  Set.ext fun y => R_97_mem_primeRadical_iff (x := y)

/-- A matrix of `[[ℤ_(2), ℤ_{2^∞}], [0, ℤ_2]]` is a unit iff its diagonal entries are units:
the `ℤ_(2)` entry lies outside the maximal ideal and the `ℤ_2` entry has norm `1`. -/
theorem R_97_mem_units_iff (x : R_97) :
    x ∈ units R_97 ↔
      x.fst.1 ∉ IsLocalRing.maximalIdeal R_69 ∧ ‖(x.fst.2 : ℤ_[2])‖ = 1 := by
  change IsUnit (x : Triangular R_69 ℤ_[2] Zpinf) ↔ _
  rw [Triangular.isUnit_iff_diag, PadicInt.isUnit_iff]
  have h := Set.ext_iff.mp R_69_units_eq x.fst.1
  simp only [units, Set.mem_ofPred_eq, Set.mem_compl_iff, SetLike.mem_coe] at h
  rw [h]

/-- `units R_97` as a set (`R_97_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_97_units_eq :
    (units R_97 : Set R_97) =
      {x : R_97 | x.fst.1 ∉ IsLocalRing.maximalIdeal R_69 ∧ ‖(x.fst.2 : ℤ_[2])‖ = 1} :=
  Set.ext fun y => R_97_mem_units_iff (x := y)

/-- **Zero divisors** of `[[ℤ_(2), ℤ_{2^∞}], [0, ℤ_2]]`: exactly the non-units.  A non-unit
diagonal entry is divisible by `2` and so kills `gen 1 = 1/2 + ℤ_2`; a unit one kills nothing. -/
@[dart_ring_fact]
theorem R_97_zeroDivisors_eq : zeroDivisors R_97 = (units R_97)ᶜ := by
  ext x
  change x ∈ zeroDivisors (Triangular R_69 ℤ_[2] Zpinf) ↔ ¬ IsUnit (x : Triangular R_69 ℤ_[2] Zpinf)
  rw [Triangular.mem_zeroDivisors_iff, Triangular.isUnit_iff_diag]
  have hA : (∃ n : Zpinf, n ≠ 0 ∧ x.fst.1 • n = 0) ↔ ¬ IsUnit x.fst.1 := by
    constructor
    · rintro ⟨n, hn, h⟩ hu
      exact hn (Zpinf.eq_zero_of_isUnit_smul hu h)
    · intro hu
      refine ⟨Zpinf.gen 1, Zpinf.gen_one_ne_zero, Zpinf.smul_gen_one_eq_zero_of_two_dvd ?_⟩
      by_contra h2
      exact hu (R_69_isUnit_of_not_two_dvd h2)
  have hB : (∃ n : Zpinf, n ≠ 0 ∧ (MulOpposite.op x.fst.2 : ℤ_[2]ᵐᵒᵖ) • n = 0) ↔
      ¬ IsUnit x.fst.2 := by
    simp only [Zpinf.op_smul_eq]
    constructor
    · rintro ⟨n, hn, h⟩ hu
      obtain ⟨u, hu'⟩ := hu
      apply hn
      have : ((↑u⁻¹ : ℤ_[2]) * (u : ℤ_[2])) • n = 0 := by rw [mul_smul, hu', h, smul_zero]
      simpa using this
    · intro hu
      have hm : x.fst.2 ∈ IsLocalRing.maximalIdeal ℤ_[2] := hu
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
      obtain ⟨c, hc⟩ := hm
      refine ⟨Zpinf.gen 1, Zpinf.gen_one_ne_zero, ?_⟩
      rw [hc, mul_comm, mul_smul, Nat.cast_ofNat, Zpinf.two_smul_gen_one, smul_zero]
  rw [hA, hB, not_and_or]

/-- **`SUB_8`**: the left socle of `R_97` is `R t`, `t = [[0, 1/2], [0, 0]]`. -/
@[dart_ring_fact]
theorem R_97_socle_eq : Ring.socle R_97 = Ideal.span {R_97.M 0 0 (Zpinf.gen 1)} := by
  rw [socle_eq_sSup_atoms]
  exact le_antisymm (sSup_le fun _ hL => (R_97.eq_span_t_of_isAtom_left hL).le)
    (le_sSup R_97.isAtom_span_t_left)

/-- **`SUB_7`**: the right socle of `R_97` is `t R`. -/
@[dart_ring_fact]
theorem R_97_socle_op_eq :
    Ring.socle R_97ᵐᵒᵖ = Ideal.span {op (R_97.M 0 0 (Zpinf.gen 1))} := by
  rw [socle_eq_sSup_atoms]
  exact le_antisymm (sSup_le fun _ hL => (R_97.eq_span_t_of_isAtom_right hL).le)
    (le_sSup R_97.isAtom_span_t_right)

end

section

open MulOpposite

/-! ## `RING_000097`: the left singular ideal (`SUB_6`)

`Z(_R R) = [[0, ℤ(2^∞)], [0, 2ℤ₂]]`.  An essential left ideal contains the socle `R t`, so
`t x = 0`, i.e. the `ℤ₂`-entry of `x` kills `1/2`; and it meets `R e₁₁ = [[ℤ_(2), 0], [0, 0]]`,
which forces the `ℤ_(2)`-entry of `x` to vanish (`ℤ_(2)` is a domain).  Conversely, for
`x = [[0, n], [0, b]]` with `2 ∣ b`, every nonzero `s` has a left multiple in `l(x)`: `t` itself
(reached from `s` by divisibility of `ℤ(2^∞)` when `s` has a nonzero `ℤ₂`- or only an
off-diagonal entry), or `2^k s` with `2^k` killing the off-diagonal entries of `x` and `s`. -/

open Triangular R_97 in
/-- **`SUB_6` (left singular ideal) for `RING_000097`**: the matrices `[[0, n], [0, b]]` with
`2 ∣ b`. -/
theorem R_97_mem_singularIdeal_iff (x : R_97) :
    x ∈ singularIdeal R_97 ↔ entA x = 0 ∧ (2 : ℤ_[2]) ∣ entB x := by
  obtain ⟨a, b, n, rfl⟩ := exists_M x
  rw [mem_singularIdeal, entA_M, entB_M]
  constructor
  · intro hx
    have ht : M 0 0 (Zpinf.gen 1) ∈ leftAnnihilator {M a b n} :=
      socle_le_of_isEssential hx (R_97_socle_eq ▸ Ideal.mem_span_singleton_self _)
    rw [mem_leftAnnihilator_singleton, M_mul_M_eq_zero_iff] at ht
    have hb : b • Zpinf.gen 1 = 0 := by simpa using ht.2.2
    rw [Zpinf.smul_gen_eq_zero_iff, pow_one, Ideal.mem_span_singleton] at hb
    refine ⟨?_, hb⟩
    have hK : (Ideal.span {M 1 0 0} : Ideal R_97) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot, M_eq_zero_iff]
      exact fun h => one_ne_zero h.1
    obtain ⟨y, ⟨hyl, hyK⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hx _ hK)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hyK
    obtain ⟨c, d, m, rfl⟩ := exists_M r
    rw [smul_eq_mul, M_mul_M] at hy0 hyl
    simp only [mul_one, mul_zero, smul_zero, zero_smul, add_zero] at hy0 hyl
    rw [SetLike.mem_coe, mem_leftAnnihilator_singleton, M_mul_M_eq_zero_iff] at hyl
    have hc : c ≠ 0 := fun h => hy0 (by rw [h, M_zero])
    exact (mul_eq_zero.mp hyl.1).resolve_left hc
  · rintro ⟨rfl, hb⟩
    have hbt : b • Zpinf.gen 1 = 0 := by
      rw [Zpinf.smul_gen_eq_zero_iff, pow_one, Ideal.mem_span_singleton]
      exact hb
    have ht : M 0 0 (Zpinf.gen 1) * M 0 b n = 0 := by
      rw [M_mul_M_eq_zero_iff]
      simp [hbt]
    have htne : M 0 0 (Zpinf.gen 1) ≠ 0 := t_ne_zero
    refine isEssential_of_forall_exists_smul fun z hz => ?_
    obtain ⟨a', b', n', rfl⟩ := exists_M z
    by_cases hb' : b' = 0
    · subst hb'
      by_cases ha' : a' = 0
      · subst ha'
        have hn' : n' ≠ 0 := fun h => hz (by rw [h, M_zero])
        obtain ⟨c, hc⟩ := exists_r69_smul_eq_gen_one hn'
        have hprod : M c 0 0 * M 0 0 n' = M 0 0 (Zpinf.gen 1) := by
          rw [M_mul_M, hc]; simp
        refine ⟨M c 0 0, ?_, ?_⟩
        · rw [smul_eq_mul, hprod]; exact htne
        · rw [smul_eq_mul, hprod, mem_leftAnnihilator_singleton]; exact ht
      · obtain ⟨k₁, hk₁⟩ := Zpinf.exists_two_pow_smul_eq_zero n
        obtain ⟨k₂, hk₂⟩ := Zpinf.exists_two_pow_smul_eq_zero n'
        set k := max k₁ k₂
        have hkn : ((2 : ℤ_[2]) ^ k) • n = 0 := Zpinf.two_pow_smul_eq_zero_of_le hk₁ (le_max_left _ _)
        have hkn' : ((2 : ℤ_[2]) ^ k) • n' = 0 :=
          Zpinf.two_pow_smul_eq_zero_of_le hk₂ (le_max_right _ _)
        have hprod : M ((2 : R_69) ^ k) 0 0 * M a' 0 n' = M ((2 : R_69) ^ k * a') 0 0 := by
          rw [M_mul_M, r69_two_pow_smul, hkn']; simp
        refine ⟨M ((2 : R_69) ^ k) 0 0, ?_, ?_⟩
        · rw [smul_eq_mul, hprod, Ne, M_eq_zero_iff]
          exact fun h => mul_ne_zero (pow_ne_zero _ R_69_two_ne_zero) ha' h.1
        · rw [smul_eq_mul, hprod, mem_leftAnnihilator_singleton, M_mul_M_eq_zero_iff]
          refine ⟨by simp, by simp, ?_⟩
          rw [mul_smul, smul_comm ((2 : R_69) ^ k) a' n, r69_two_pow_smul, hkn, smul_zero,
            smul_zero, add_zero]
    · obtain ⟨m, hm⟩ := Zpinf.exists_smul_eq hb' (Zpinf.gen 1)
      have hprod : M 0 0 m * M a' b' n' = M 0 0 (Zpinf.gen 1) := by
        rw [M_mul_M, hm]; simp
      refine ⟨M 0 0 m, ?_, ?_⟩
      · rw [smul_eq_mul, hprod]; exact htne
      · rw [smul_eq_mul, hprod, mem_leftAnnihilator_singleton]; exact ht

open Triangular R_97 in
/-- `singularIdeal R_97` as a set (`R_97_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_97_singularIdeal_eq :
    (singularIdeal R_97 : Set R_97) = {x : R_97 | entA x = 0 ∧ (2 : ℤ_[2]) ∣ entB x} :=
  Set.ext fun y => R_97_mem_singularIdeal_iff (x := y)

end

end DartLean
