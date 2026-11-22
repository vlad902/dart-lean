module

public import DartLean.Slop.Rings.R_134.NormalForm
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Nilpotent.Basic

@[expose] public section

namespace DartLean

namespace R_134

/-! # Structural consequences of the normal form of `RING_000134`

`DartLean/Slop/Rings/R_134/NormalForm.lean` proves that every element of `R_134` is
`p(c) + αa + βb`.  This file turns that into the working API used by the property files:

* `sub_evalc_mem_N` — `z - (toPoly z)(c) ∈ N`, the normal form indexed by `toPoly`;
* `N_mul` — `n · z = (toPoly z).coeff 0 · n` for `n ∈ N` (the right action of `R` on `N`
  factors through evaluation at `c = 0`);
* `mul_N` — `z · n = (toPoly z)(c) · n` for `n ∈ N` (the left action factors through `𝔽₂[c]`);
* `Nideal` — `N` as a (two-sided) left ideal, `Nideal_eq_span : Nideal = Ideal.span {a, b}`;
* `isUnit_iff_toPoly_eq_one` — `u` is a unit iff `toPoly u = 1`, i.e. `U(R_134) = 1 + N`;
* `mul_N_of_isUnit` — a unit acts trivially on `N` on the left. -/

theorem toPoly_eq_zero_of_mem_N {z : R_134} (hz : z ∈ N) : toPoly z = 0 := by
  obtain ⟨α, β, rfl⟩ := hz
  simp

/-- The normal form, indexed by `toPoly`: `z - (toPoly z)(c) ∈ N`. -/
theorem sub_evalc_mem_N (z : R_134) : z - evalc (toPoly z) ∈ N := by
  obtain ⟨p, n, hn, rfl⟩ := exists_normalForm z
  have hp : toPoly (evalc p + n) = p := by
    rw [map_add, toPoly_evalc, toPoly_eq_zero_of_mem_N hn, add_zero]
  rw [hp]
  simpa using hn

theorem eq_evalc_add_of_mem_N (z : R_134) :
    ∃ n ∈ N, z = evalc (toPoly z) + n :=
  ⟨z - evalc (toPoly z), sub_evalc_mem_N z, by abel⟩

/-- `a` and `b` are right-annihilated by `c`, so the right action of `𝔽₂[c]` on `N` is by
evaluation at `0`. -/
theorem mem_N_mul_evalc {z : R_134} (hz : z ∈ N) (p : Polynomial (ZMod 2)) :
    z * evalc p = algebraMap (ZMod 2) R_134 (p.coeff 0) * z := by
  have hab : ∀ u : R_134, (u = a ∨ u = b) → ∀ q : Polynomial (ZMod 2),
      u * evalc q = algebraMap (ZMod 2) R_134 (q.coeff 0) * u := by
    intro u hu q
    induction q using Polynomial.induction_on' with
    | add q q' hq hq' =>
        rw [map_add, mul_add, hq, hq', Polynomial.coeff_add, map_add, add_mul]
    | monomial n r =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, evalc_C, evalc_X]
        have hcoeff : ((Polynomial.C r * Polynomial.X ^ n).coeff 0) = if n = 0 then r else 0 := by
          cases n with
          | zero => simp
          | succ m => simp
        rw [hcoeff]
        cases n with
        | zero =>
            rw [ite_eq_left rfl, pow_zero, mul_one]
            exact (Algebra.commutes r u).symm
        | succ m =>
            have huc : u * c = 0 := by rcases hu with rfl | rfl <;> simp
            have h0 : u * c ^ (m + 1) = 0 := by rw [pow_succ', ← mul_assoc, huc, zero_mul]
            rw [ite_eq_right (Nat.succ_ne_zero m), map_zero, zero_mul, ← mul_assoc,
              (Algebra.commutes r u).symm, mul_assoc, h0, mul_zero]
  have hA : ∀ (r : ZMod 2) (u : R_134), (u = a ∨ u = b) →
      (algebraMap (ZMod 2) R_134 r * u) * evalc p
        = algebraMap (ZMod 2) R_134 (p.coeff 0) * (algebraMap (ZMod 2) R_134 r * u) := by
    intro r u hu
    rw [mul_assoc, hab u hu p, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_comm r]
  obtain ⟨α, β, rfl⟩ := hz
  rw [add_mul, mul_add, hA α a (Or.inl rfl), hA β b (Or.inr rfl)]

/-- **The right action of `R_134` on `N` factors through `𝔽₂[c] → 𝔽₂`, `c ↦ 0`.** -/
theorem N_mul {n : R_134} (hn : n ∈ N) (z : R_134) :
    n * z = algebraMap (ZMod 2) R_134 ((toPoly z).coeff 0) * n := by
  obtain ⟨m, hm, hz⟩ := eq_evalc_add_of_mem_N z
  nth_rewrite 1 [hz]
  rw [mul_add, N_mul_N hn hm, add_zero, mem_N_mul_evalc hn]

/-- **The left action of `R_134` on `N` factors through `R_134 ↠ 𝔽₂[c]`.** -/
theorem mul_N {n : R_134} (hn : n ∈ N) (z : R_134) : z * n = evalc (toPoly z) * n := by
  obtain ⟨m, hm, hz⟩ := eq_evalc_add_of_mem_N z
  nth_rewrite 1 [hz]
  rw [add_mul, N_mul_N hm hn, add_zero]

/-- `N` as a left ideal of `R_134`. -/
def Nideal : Ideal R_134 where
  carrier := N
  add_mem' := N_add
  zero_mem' := zero_mem_N
  smul_mem' r z hz := by
    rw [smul_eq_mul, mul_N hz]
    exact evalc_mul_mem_N _ hz

@[simp] theorem mem_Nideal {z : R_134} : z ∈ Nideal ↔ z ∈ N := Iff.rfl

instance : Nideal.IsTwoSided :=
  ⟨fun {x} b hx => by
    change x * b ∈ N
    rw [N_mul hx]
    exact algebraMap_mul_mem_N _ hx⟩

theorem Nideal_eq_span : Nideal = Ideal.span {a, b} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨α, β, rfl⟩
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.smul_mem _ _ (Ideal.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Ideal.subset_span (by simp))
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact a_mem_N
    · exact b_mem_N

theorem Nideal_eq_ker : (Nideal : Set R_134) = {z | toPoly z = 0} := by
  ext z
  exact ⟨toPoly_eq_zero_of_mem_N, mem_N_of_toPoly_eq_zero⟩

/-! ### `N` is a four-element set -/

theorem N_subset : N ⊆ ({0, a, b, a + b} : Set R_134) := by
  rintro _ ⟨α, β, rfl⟩
  have h : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  rcases h α with rfl | rfl <;> rcases h β with rfl | rfl <;> simp

instance : Finite Nideal :=
  Set.Finite.to_subtype (Set.Finite.subset (Set.toFinite _) N_subset)

/-! ### Units -/

theorem isUnit_of_mem_N {n : R_134} (hn : n ∈ N) : IsUnit (1 + n) := by
  have hnil : IsNilpotent (-n) := ⟨2, by rw [pow_two, neg_mul_neg, N_mul_N hn hn]⟩
  simpa using hnil.isUnit_one_sub

theorem isUnit_iff_toPoly_eq_one {u : R_134} : IsUnit u ↔ toPoly u = 1 := by
  constructor
  · intro hu
    have h : IsUnit (toPoly u) := hu.map toPoly
    rw [Polynomial.isUnit_iff] at h
    obtain ⟨r, hr, hru⟩ := h
    have hr1 : r = 1 := by
      rcases (by decide : ∀ s : ZMod 2, s = 0 ∨ s = 1) r with rfl | rfl
      · exact absurd hr (by simp)
      · rfl
    rw [← hru, hr1, map_one]
  · intro hu
    have hn : u - 1 ∈ N := by
      refine mem_N_of_toPoly_eq_zero ?_
      rw [map_sub, hu, map_one, sub_self]
    simpa using isUnit_of_mem_N hn

/-- A unit acts trivially on `N` on the left: `u · n = n`. -/
theorem mul_N_of_isUnit {u : R_134} (hu : IsUnit u) {n : R_134} (hn : n ∈ N) : u * n = n := by
  rw [mul_N hn, isUnit_iff_toPoly_eq_one.mp hu, map_one, one_mul]

theorem a_ne_b : a ≠ b := by
  intro h
  have : matA = matB := by rw [← toMat_a, h, toMat_b]
  revert this; decide

end R_134

end DartLean
