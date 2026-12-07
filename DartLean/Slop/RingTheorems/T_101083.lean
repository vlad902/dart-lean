module

public import DartLean.Slop.Localization.OreStructureTheorems
public import DartLean.Slop.Radicals.Levitzki
public import DartLean.Slop.Distributive.DistributiveNoetherianDuo
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingTheorems.T_165
public import DartLean.Slop.RingTheorems.T_101309
public import DartLean.Slop.Annihilators.SimpleMcCoyHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_101083` — right Noetherian ∧ uniform (both) ⟹ right Ore

*"ring is Noetherian on the right AND ring is uniform on the right AND ring is uniform on the left
===> ring is Ore ring on the right"*.  ACC on left annihilators, used in step 2, is implied by
right Noetherian ∧ left uniform (`T_101309`, via `T_165`).

**Proof.**  Let `Z = {x | l(x) ≠ 0}` (left zero-divisors).
1. *`Z` is a two-sided ideal* (left uniform): two nonzero left annihilators meet, and
   `Rr ∩ l(x) ≠ 0` for `r ≠ 0` (`mem_Z_add`, `mem_Z_mul_left`, `mem_Z_mul_right`).
2. *`Z` is the set of nilpotent elements* (left uniform ∧ ACC on left annihilators): for `p ∈ Z`,
   `l(pᵐ) = l(p²ᵐ)` for some `m ≥ 1`, so `Rpᵐ ∩ l(pᵐ) = 0`, and `l(pᵐ) ⊇ l(p) ≠ 0` forces
   `pᵐ = 0` (`isNilpotent_of_mul_eq_zero`).
3. *`Z` is nilpotent* (Levitzki, right Noetherian), and `R ⧸ Z` is reduced.
4. *Every `t ∉ Z` is regular* (right uniform ∧ ACC on right annihilators, which right Noetherian
   gives): step 2 for `Rᵐᵒᵖ` shows that `r(t) ≠ 0` makes `t` nilpotent, hence `t ∈ Z`.  So every
   element regular modulo `Z` is regular.
5. Small's theorem in the Robson–Talintyre form (T. H. Lam, *Lectures on Modules and Rings*,
   GTM 189, Springer 1999, Thm. 12.10; here `PIROre.P_94_left_of_regMod` for `Rᵐᵒᵖ`, via reduced
   rank) gives the right Ore condition.

The ingredients are standard (Lam §12, Chatters–Hajarnavis, Goodearl–Warfield), but no source
states this combination, so the citation is empty.
-/

namespace T101083

open MulOpposite

variable {B : Type u} [Ring B]

/-- The left annihilator of `q`, as a left ideal. -/
def lAnnIdeal (q : B) : Ideal B where
  carrier := {a | a * q = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [add_mul, ha, hb, add_zero]
  zero_mem' := zero_mul q
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢; rw [mul_assoc, ha, mul_zero]

theorem mem_lAnnIdeal {q a : B} : a ∈ lAnnIdeal q ↔ a * q = 0 := Iff.rfl

/-- Two nonzero elements of a left uniform ring have a common nonzero left multiple. -/
theorem exists_mul_eq (hU : P_105.toPred B) {x y : B} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ a b : B, a * x = b * y ∧ a * x ≠ 0 := by
  have h := hU.2 (Ideal.span {x}) (Ideal.span {y})
    (by rwa [Ne, Ideal.span_singleton_eq_bot]) (by rwa [Ne, Ideal.span_singleton_eq_bot])
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp hz).1
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp hz).2
  exact ⟨a, b, ha.trans hb.symm, ha ▸ hz0⟩

/-- **Step 2.**  In a left uniform ring with ACC on left annihilators, an element with a nonzero
left annihilator is nilpotent. -/
theorem isNilpotent_of_mul_eq_zero (hU : P_105.toPred B) (hacc : P_89.toPred B) {p y : B}
    (hy : y ≠ 0) (hyp : y * p = 0) : IsNilpotent p := by
  obtain ⟨n, hn⟩ := hacc (fun k => {a | a * p ^ k = 0}) (fun k => ⟨{p ^ k}, by ext; simp⟩)
    (fun k a ha => by
      simp only [Set.mem_ofPred_eq] at ha ⊢; rw [pow_succ, ← mul_assoc, ha, zero_mul])
  have hstab : ∀ k (a : B), a * p ^ (n + k) = 0 → a * p ^ n = 0 := by
    intro k
    induction k with
    | zero => intro a ha; simpa using ha
    | succ k ih =>
      intro a ha
      apply ih
      have : a * p ^ k * p ^ (n + 1) = 0 := by
        rw [mul_assoc, ← pow_add]; convert ha using 3; omega
      have h2 := hn this
      simp only [Set.mem_ofPred_eq] at h2
      rw [mul_assoc, ← pow_add] at h2
      convert h2 using 3; omega
  set m := n + 1 with hm
  have hstab' : ∀ a : B, a * p ^ (m + m) = 0 → a * p ^ m = 0 := fun a ha => by
    have h1 := hstab (m + 1) a (by convert ha using 3; omega)
    rw [hm, pow_succ, ← mul_assoc, h1, zero_mul]
  refine ⟨m, ?_⟩
  by_contra hpm
  have hyL : y ∈ lAnnIdeal (p ^ m) := by
    rw [mem_lAnnIdeal, hm, pow_succ', ← mul_assoc, hyp, zero_mul]
  obtain ⟨a, b, hab, hne⟩ := exists_mul_eq hU hpm hy
  -- `b y ∈ l(pᵐ)`, so `a pᵐ ∈ l(pᵐ)`, so `a p²ᵐ = 0`, so `a pᵐ = 0`.
  have h1 : a * p ^ m * p ^ m = 0 := by
    rw [hab, mul_assoc, (mem_lAnnIdeal.mp hyL), mul_zero]
  rw [mul_assoc, ← pow_add] at h1
  exact hne (hstab' a h1)

/-- A nilpotent element of a nontrivial ring has a nonzero left annihilator. -/
theorem exists_mul_eq_zero_of_isNilpotent [Nontrivial B] {p : B} (hp : IsNilpotent p) :
    ∃ y : B, y ≠ 0 ∧ y * p = 0 := by
  classical
  have hP : ∃ k, p ^ k = 0 := hp
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hP = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hP
    rw [h0, pow_zero] at this
    exact one_ne_zero this
  refine ⟨p ^ k, Nat.find_min hP (by omega), ?_⟩
  rw [← pow_succ, ← hk]
  exact Nat.find_spec hP

/-- **Step 1** (additivity): in a left uniform ring, `Z` is closed under addition. -/
theorem mem_Z_add (hU : P_105.toPred B) {x x' : B} (hx : x ∈ DartLean.SimpleMcCoy.RZ B) (hx' : x' ∈ DartLean.SimpleMcCoy.RZ B) :
    x + x' ∈ DartLean.SimpleMcCoy.RZ B := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨y', hy', hyx'⟩ := hx'
  obtain ⟨a, b, hab, hne⟩ := exists_mul_eq hU hy hy'
  refine ⟨a * y, hne, ?_⟩
  rw [mul_add, mul_assoc, hyx, mul_zero, zero_add, hab, mul_assoc, hyx', mul_zero]

/-- **Step 1** (left multiples): in a left uniform ring, `x ∈ Z ⟹ r x ∈ Z`. -/
theorem mem_Z_mul_left (hU : P_105.toPred B) {x : B} (hx : x ∈ DartLean.SimpleMcCoy.RZ B) (r : B) : r * x ∈ DartLean.SimpleMcCoy.RZ B := by
  have := hU.1
  obtain ⟨y, hy, hyx⟩ := hx
  by_cases hr : r = 0
  · exact ⟨1, one_ne_zero, by rw [hr, zero_mul, mul_zero]⟩
  obtain ⟨a, b, hab, hne⟩ := exists_mul_eq hU hr hy
  refine ⟨a, fun h => hne (by rw [h, zero_mul]), ?_⟩
  rw [← mul_assoc, hab, mul_assoc, hyx, mul_zero]

/-- **Step 1** (right multiples): `x ∈ Z ⟹ x r ∈ Z`. -/
theorem mem_Z_mul_right {x : B} (hx : x ∈ DartLean.SimpleMcCoy.RZ B) (r : B) : x * r ∈ DartLean.SimpleMcCoy.RZ B := by
  obtain ⟨y, hy, hyx⟩ := hx
  exact ⟨y, hy, by rw [← mul_assoc, hyx, zero_mul]⟩

variable {R : Type u} [Ring R]

/-- `Z R`, transported to a two-sided ideal of `Rᵐᵒᵖ`. -/
def opZ (hU : P_105.left R) : Ideal Rᵐᵒᵖ where
  carrier := {x | unop x ∈ DartLean.SimpleMcCoy.RZ R}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, unop_add] at ha hb ⊢; exact mem_Z_add hU ha hb
  zero_mem' := by
    have := hU.1
    exact ⟨1, one_ne_zero, by simp⟩
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, unop_mul] at ha ⊢
    exact mem_Z_mul_right ha _

theorem mem_opZ (hU : P_105.left R) {x : Rᵐᵒᵖ} : x ∈ opZ hU ↔ unop x ∈ DartLean.SimpleMcCoy.RZ R := Iff.rfl

instance (hU : P_105.left R) : (opZ hU).IsTwoSided :=
  ⟨fun {a} b ha => by
    rw [mem_opZ] at ha ⊢
    rw [unop_mul]
    exact mem_Z_mul_left hU ha _⟩

end T101083

open T101083 MulOpposite

variable {R : Type u} [Ring R]

/-- **T_101083**: *right Noetherian ∧ right uniform ∧ left uniform ⟹ right Ore.* -/
@[dart_ring_theorem]
theorem T_101083 : P_64.right R ∧ P_105.right R ∧ P_105.left R → P_94.right R := by
  rintro ⟨hN, hUr, hUl⟩
  have hacc : P_89.left R := T_101309 ⟨hN, T_165 hUl⟩
  have : IsNoetherianRing Rᵐᵒᵖ := hN
  have := hUl.1
  -- ACC on right annihilators of `R` = ACC on left annihilators of `Rᵐᵒᵖ`.
  have haccOp : P_89.toPred Rᵐᵒᵖ := DistributiveNoetherianDuo.P_89_left_of_noetherian hN
  -- Step 2: elements of `Z` are nilpotent.
  have hnil : ∀ x ∈ DartLean.SimpleMcCoy.RZ R, IsNilpotent x := fun x ⟨y, hy, hyx⟩ =>
    isNilpotent_of_mul_eq_zero hUl hacc hy hyx
  -- Step 4: elements outside `Z` are regular.
  have hreg0 : ∀ t : R, t ∉ DartLean.SimpleMcCoy.RZ R → t ∈ nonZeroDivisors R := by
    intro t ht
    refine mem_nonZeroDivisors_iff.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · by_contra hx0
      have hopn : IsNilpotent (op t) :=
        isNilpotent_of_mul_eq_zero (B := Rᵐᵒᵖ) hUr haccOp (y := op x)
          (fun h => hx0 (op_injective h)) (by rw [← op_mul, hx, op_zero])
      obtain ⟨k, hk⟩ := hopn
      exact ht (exists_mul_eq_zero_of_isNilpotent ⟨k, op_injective (by rw [op_pow, hk, op_zero])⟩)
    · by_contra hx0
      exact ht ⟨x, hx0, hx⟩
  -- Step 3: `Z` is nilpotent (Levitzki in `Rᵐᵒᵖ`).
  obtain ⟨K, hK⟩ := Levitzki.isNilpotent_of_nil (opZ hUl) (fun a ha => by
    obtain ⟨k, hk⟩ := hnil _ ha
    exact ⟨k, by rw [← op_unop a, ← op_pow, hk, op_zero]⟩)
  refine PIROre.P_94_left_of_regMod (A := Rᵐᵒᵖ) (opZ hUl) (K := K) hK ?_ ?_
  · -- `Rᵐᵒᵖ ⧸ Z` is reduced.
    intro x hx
    have h2 : unop x * unop x ∈ DartLean.SimpleMcCoy.RZ R := by
      have := hx 1
      rw [mul_one, mem_opZ, unop_mul] at this
      exact this
    obtain ⟨k, hk⟩ := hnil _ h2
    rw [mem_opZ]
    exact exists_mul_eq_zero_of_isNilpotent ⟨2 * k, by rw [pow_mul, sq, hk]⟩
  · intro c hc
    have hc1 : unop c ∉ DartLean.SimpleMcCoy.RZ R := fun h => by
      have := hc.1 1 (by rw [mul_one]; exact h)
      obtain ⟨y, hy, hy1⟩ := this
      exact hy (by simpa using hy1)
    obtain ⟨h1, h2⟩ := mem_nonZeroDivisors_iff.mp (hreg0 _ hc1)
    refine mem_nonZeroDivisors_iff.mpr ⟨fun z hz => ?_, fun z hz => ?_⟩
    · exact unop_injective (h2 _ (by simpa using congrArg unop hz))
    · exact unop_injective (h1 _ (by simpa using congrArg unop hz))

/-- The mirror of `T_101083` (DaRT applies it, since the LOG row has `symmetric: false`):
*left Noetherian ∧ left uniform ∧ right uniform ⟹ left Ore.* -/
theorem T_101083_mirror : P_64.left R ∧ P_105.left R ∧ P_105.right R → P_94.left R :=
  fun ⟨hN, hUl, hUr⟩ => (RingProperty.left_iff_right_op R).mpr
    (T_101083 (R := Rᵐᵒᵖ) ⟨(RingProperty.left_iff_right_op R).mp hN,
      (RingProperty.left_iff_right_op R).mp hUl, hUr⟩)

end DartLean
