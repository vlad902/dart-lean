module

public import DartLean.Ring
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.ZMod.Basic
public import DartLean.Slop.Regular.VonNeumannRegular
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public section

namespace DartLean

/-! # Generic lemmas for stating `units` and `zeroDivisors` -/

/-- In an Artinian ring the zero divisors are exactly the non-units. -/
theorem zeroDivisors_eq_compl_units_of_artinian {R : Type*} [Ring R] [IsArtinianRing R] :
    zeroDivisors R = (units R)ᶜ := by
  ext r
  simp [zeroDivisors, units, IsArtinianRing.isUnit_iff_mem_nonZeroDivisors]

/-- In a commutative ring `x` is a zero divisor iff it kills a nonzero element. -/
theorem mem_zeroDivisors_iff_exists_ne_zero {R : Type*} [CommRing R] {x : R} :
    x ∈ zeroDivisors R ↔ ∃ y, y ≠ 0 ∧ y * x = 0 := by
  have h : x ∈ nonZeroDivisors R ↔ ∀ y, y * x = 0 → y = 0 := by
    rw [mem_nonZeroDivisors_iff]; simp only [mul_comm x, and_self]
  simp only [zeroDivisors, Set.mem_ofPred_eq, h]
  push Not
  exact exists_congr fun y => and_comm

/-- Units of a product of rings are the coordinatewise units. -/
theorem mem_units_pi_iff {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)] {x : ∀ i, A i} :
    x ∈ units (∀ i, A i) ↔ ∀ i, IsUnit (x i) :=
  Pi.isUnit_iff

/-- Zero divisors of a product of commutative rings: some coordinate is a zero divisor. -/
theorem mem_zeroDivisors_pi_iff {ι : Type*} {A : ι → Type*}
    [∀ i, CommRing (A i)] {x : ∀ i, A i} :
    x ∈ zeroDivisors (∀ i, A i) ↔ ∃ i, x i ∈ zeroDivisors (A i) := by
  classical
  rw [mem_zeroDivisors_iff_exists_ne_zero]
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact ⟨i, mem_zeroDivisors_iff_exists_ne_zero.mpr
      ⟨y i, hi, by simpa using congrFun hyx i⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨b, hb, hbx⟩ := mem_zeroDivisors_iff_exists_ne_zero.mp hi
    refine ⟨Pi.single i b, fun h => hb (by simpa using congrFun h i), ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj; simpa using hbx
    · simp [hj]

/-- In a Boolean ring the only unit is `1`. -/
theorem units_eq_of_boolean {R : Type*} [CommRing R] [Nontrivial R] (h : ∀ x : R, x * x = x) :
    units R = {1} := by
  ext x
  simp only [units, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, rfl⟩
    have := h u
    calc (u : R) = u * u * (↑u⁻¹ : R) := by rw [mul_assoc, u.mul_inv, mul_one]
      _ = 1 := by rw [this, u.mul_inv]
  · rintro rfl; exact isUnit_one

/-- In a Boolean ring every element other than `1` is a zero divisor. -/
theorem zeroDivisors_eq_of_boolean {R : Type*} [CommRing R] [Nontrivial R]
    (h : ∀ x : R, x * x = x) : zeroDivisors R = {1}ᶜ := by
  ext x
  rw [mem_zeroDivisors_iff_exists_ne_zero]
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, hy, hyx⟩ rfl
    exact hy (by simpa using hyx)
  · intro hx
    refine ⟨1 - x, sub_ne_zero.mpr (Ne.symm hx), ?_⟩
    have := h x
    linear_combination -this

/-- An element of `ℤ/(n)` is a unit iff its representative is coprime to `n`. -/
theorem isUnit_zmod_iff_val_coprime {n : ℕ} [NeZero n] (x : ZMod n) :
    IsUnit x ↔ x.val.Coprime n := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact ZMod.isUnit_iff_coprime _ _

/-- An element of `ℤ/(pᵈ)` is a unit iff `p` does not divide its representative. -/
theorem isUnit_zmod_pow_iff {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (x : ZMod (p ^ d)) :
    IsUnit x ↔ ¬ p ∣ x.val := by
  have : NeZero (p ^ d) := ⟨pow_ne_zero _ hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact ZMod.isUnit_natCast_iff_not_dvd_pow hp hd

/-- In a local ring the units are the complement of the maximal ideal. -/
theorem units_eq_compl_maximalIdeal (R : Type*) [CommRing R] [IsLocalRing R] :
    units R = (IsLocalRing.maximalIdeal R : Set R)ᶜ := by
  ext x
  simp [units, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

/-- In a (nontrivial, commutative) domain the zero divisors are `{0}`. -/
theorem mem_zeroDivisors_iff_eq_zero {R : Type*} [CommRing R] [IsDomain R] {x : R} :
    x ∈ zeroDivisors R ↔ x = 0 := by
  simp [zeroDivisors, mem_nonZeroDivisors_iff_ne_zero]

/-- Zero divisors of a product of two commutative rings. -/
theorem mem_zeroDivisors_prod_iff {A B : Type*} [CommRing A] [CommRing B] {x : A × B} :
    x ∈ zeroDivisors (A × B) ↔ x.1 ∈ zeroDivisors A ∨ x.2 ∈ zeroDivisors B := by
  rw [mem_zeroDivisors_iff_exists_ne_zero, mem_zeroDivisors_iff_exists_ne_zero,
    mem_zeroDivisors_iff_exists_ne_zero]
  constructor
  · rintro ⟨⟨y, z⟩, hy, h⟩
    have h1 : y * x.1 = 0 := congrArg Prod.fst h
    have h2 : z * x.2 = 0 := congrArg Prod.snd h
    by_cases hy0 : y = 0
    · subst hy0
      right
      exact ⟨z, fun hz => hy (by simp [hz]), h2⟩
    · left; exact ⟨y, hy0, h1⟩
  · rintro (⟨y, hy, h⟩ | ⟨z, hz, h⟩)
    · exact ⟨(y, 0), fun h' => hy (congrArg Prod.fst h'), Prod.ext h (by simp)⟩
    · exact ⟨(0, z), fun h' => hz (congrArg Prod.snd h'), Prod.ext (by simp) h⟩

/-- **Zero divisors of a trivial extension** `R ⋉ M` of a commutative ring without zero divisors
by a nontrivial module (with symmetric action): `(a, m)` is a zero divisor iff `a` kills a nonzero
element of `M`. -/
theorem mem_zeroDivisors_trivSqZeroExt_iff {R M : Type*} [CommRing R] [NoZeroDivisors R]
    [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Nontrivial M]
    {x : TrivSqZeroExt R M} :
    x ∈ zeroDivisors (TrivSqZeroExt R M) ↔ ∃ m : M, m ≠ 0 ∧ x.fst • m = 0 := by
  rw [mem_zeroDivisors_iff_exists_ne_zero]
  constructor
  · rintro ⟨y, hy, hyx⟩
    by_cases hf : y.fst = 0
    · have hm : y.snd ≠ 0 := by
        intro h0
        exact hy (TrivSqZeroExt.ext hf h0)
      refine ⟨y.snd, hm, ?_⟩
      have := congrArg TrivSqZeroExt.snd hyx
      rw [TrivSqZeroExt.snd_mul, hf, zero_smul, zero_add, op_smul_eq_smul] at this
      simpa [mul_comm] using this
    · have h1 : y.fst * x.fst = 0 := by
        simpa using congrArg TrivSqZeroExt.fst hyx
      have hx0 : x.fst = 0 := (mul_eq_zero.mp h1).resolve_left hf
      obtain ⟨m, hm⟩ := exists_ne (0 : M)
      exact ⟨m, hm, by rw [hx0, zero_smul]⟩
  · rintro ⟨m, hm, h⟩
    refine ⟨TrivSqZeroExt.inr m, ?_, ?_⟩
    · intro h0
      exact hm (by simpa using congrArg TrivSqZeroExt.snd h0)
    · refine TrivSqZeroExt.ext ?_ ?_
      · simp
      · rw [TrivSqZeroExt.snd_mul]
        simp [op_smul_eq_smul, h]

/-- In a von Neumann regular ring the zero divisors are exactly the non-units. -/
theorem zeroDivisors_eq_compl_units_of_vnr {R : Type*} [Ring R] (h : IsVonNeumannRegular R) :
    zeroDivisors R = (units R)ᶜ := by
  ext x
  simp only [zeroDivisors, units, Set.mem_ofPred_eq, Set.mem_compl_iff]
  constructor
  · intro hx hu
    exact hx hu.mem_nonZeroDivisors
  · intro hx hreg
    apply hx
    obtain ⟨y, hy⟩ := h x
    have h1 : x * (y * x - 1) = 0 := by
      rw [mul_sub, ← mul_assoc, ← hy, mul_one, sub_self]
    have h2 : (x * y - 1) * x = 0 := by
      rw [sub_mul, one_mul, ← hy, sub_self]
    have e1 : y * x = 1 := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hreg).1 _ h1)
    have e2 : x * y = 1 := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hreg).2 _ h2)
    exact ⟨⟨x, y, e2, e1⟩, rfl⟩

/-- In a nontrivial ring every nilpotent element is a zero divisor. -/
theorem mem_zeroDivisors_of_isNilpotent {R : Type*} [Ring R] [Nontrivial R] {x : R}
    (hx : IsNilpotent x) : x ∈ zeroDivisors R := by
  classical
  obtain ⟨n, hn⟩ := hx
  have hex : ∃ m, x ^ m = 0 := ⟨n, hn⟩
  have hm : x ^ Nat.find hex = 0 := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hm
    exact one_ne_zero hm
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hne : x ^ k ≠ 0 := Nat.find_min hex (by omega)
  intro hreg
  apply hne
  refine (mem_nonZeroDivisors_iff.mp hreg).1 _ ?_
  rw [← pow_succ']
  rw [hk] at hm
  exact hm

/-- If every non-unit of a nontrivial ring is nilpotent, the zero divisors are the non-units. -/
theorem zeroDivisors_eq_compl_units_of_nonunits_nilpotent {R : Type*} [Ring R] [Nontrivial R]
    (h : ∀ x : R, ¬ IsUnit x → IsNilpotent x) : zeroDivisors R = (units R)ᶜ := by
  ext x
  constructor
  · intro hx hu
    exact hx hu.mem_nonZeroDivisors
  · intro hx
    exact mem_zeroDivisors_of_isNilpotent (h x hx)

/-- **Zero divisors of a trivial extension** `R ⋉ M` of a (possibly noncommutative) ring without
zero divisors by a nontrivial bimodule: `(a, m)` is a zero divisor iff `a` kills a nonzero element
of `M` on the left or on the right. -/
theorem mem_zeroDivisors_trivSqZeroExt_iff_of_noZeroDivisors {R M : Type*} [Ring R]
    [NoZeroDivisors R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
    [Nontrivial M] (x : TrivSqZeroExt R M) :
    x ∈ zeroDivisors (TrivSqZeroExt R M) ↔
      (∃ m : M, m ≠ 0 ∧ x.fst • m = 0) ∨ ∃ m : M, m ≠ 0 ∧ MulOpposite.op x.fst • m = 0 := by
  change x ∉ nonZeroDivisors _ ↔ _
  rw [mem_nonZeroDivisors_iff]
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply h
    have ha : x.fst ≠ 0 := fun h0 => by
      obtain ⟨m, hm⟩ := exists_ne (0 : M)
      exact h1 m hm (by rw [h0, zero_smul])
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · have e1 : x.fst * y.fst = 0 := by simpa using congrArg TrivSqZeroExt.fst hy
      have hy1 : y.fst = 0 := (mul_eq_zero.mp e1).resolve_left ha
      have e2 := congrArg TrivSqZeroExt.snd hy
      rw [TrivSqZeroExt.snd_mul, hy1, MulOpposite.op_zero, zero_smul, add_zero,
        TrivSqZeroExt.snd_zero] at e2
      exact TrivSqZeroExt.ext hy1 (by_contra fun hne => h1 _ hne e2)
    · have e1 : y.fst * x.fst = 0 := by simpa using congrArg TrivSqZeroExt.fst hy
      have hy1 : y.fst = 0 := (mul_eq_zero.mp e1).resolve_right ha
      have e2 := congrArg TrivSqZeroExt.snd hy
      rw [TrivSqZeroExt.snd_mul, hy1, zero_smul, zero_add, TrivSqZeroExt.snd_zero] at e2
      exact TrivSqZeroExt.ext hy1 (by_contra fun hne => h2 _ hne e2)
  · rintro (⟨m, hm, h⟩ | ⟨m, hm, h⟩) hreg
    · have := hreg.1 (TrivSqZeroExt.inr m) (TrivSqZeroExt.ext (by simp) (by
        rw [TrivSqZeroExt.snd_mul]; simp [h]))
      exact hm (by simpa using congrArg TrivSqZeroExt.snd this)
    · have := hreg.2 (TrivSqZeroExt.inr m) (TrivSqZeroExt.ext (by simp) (by
        rw [TrivSqZeroExt.snd_mul]; simp [h]))
      exact hm (by simpa using congrArg TrivSqZeroExt.snd this)

end DartLean
