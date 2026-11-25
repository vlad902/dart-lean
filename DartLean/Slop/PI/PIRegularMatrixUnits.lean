module

public import DartLean.Slop.RingProperties.P_46.Def
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.RingTheory.Nilpotent.Basic

/-! # Matrix units in semiprimitive π-regular rings

Elementary lemmas for step C of the π-regular PI FPF theorem (`T_101334`): systems of matrix
units inside a two-sided ideal of a ring with zero Jacobson radical.

* `exists_not_isNilpotent_mul`: if `J(S) = 0` and `z ≠ 0`, some `z * w` is not nilpotent.
* `exists_idempotent_mem`: a nonzero two-sided ideal of a semiprimitive π-regular ring contains a
  nonzero idempotent.
* `exists_pair`: from a nonzero square-zero `z = q₀ z e` build orthogonal idempotents
  `p ∈ eSe`, `q ∈ q₀Sq₀` with `y x = p`, `x y = q`.
* `IsSystem U k`: `U` contains a `k × k` system of matrix units with nonzero diagonal;
  `isSystem_succ` enlarges a system by such a pair, `le_of_isSystem` bounds `k` by the index of
  nilpotence.
* `corner_eq_zero_of_isNilpotent`, `corner_regular`: a corner `eSe` without nonzero square-zero
  elements is reduced, and, if `S` is π-regular, von Neumann regular.
-/

@[expose] public section

namespace DartLean

namespace PIRegularMatrix

open Finset

variable {S : Type*} [Ring S]

theorem mul_pow_succ_eq (y z : S) (k : ℕ) : (y * z) ^ (k + 1) = y * (z * y) ^ k * z := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, pow_succ]; simp only [mul_assoc]

/-- In a ring with zero Jacobson radical, a nonzero `z` has a non-nilpotent multiple `z * w`. -/
theorem exists_not_isNilpotent_mul (hJ : Ring.jacobson S = ⊥) {z : S} (hz : z ≠ 0) :
    ∃ w, ¬ IsNilpotent (z * w) := by
  by_contra! h
  apply hz
  have hmem : z ∈ Ring.jacobson S := by
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    have hn : IsNilpotent (y * z) := by
      obtain ⟨k, hk⟩ := h y
      exact ⟨k + 1, by rw [mul_pow_succ_eq, hk, mul_zero, zero_mul]⟩
    have hu : IsUnit (y * z + 1) := IsNilpotent.isUnit_add_one hn
    refine ⟨↑hu.unit⁻¹, ?_⟩
    have h1 : (↑hu.unit⁻¹ : S) * (y * z + 1) = 1 := hu.val_inv_mul
    rw [mul_add, mul_one] at h1
    rw [Ideal.mem_bot, mul_assoc, h1, sub_self]
  rw [hJ] at hmem
  exact hmem

/-- A nonzero two-sided ideal of a semiprimitive π-regular ring contains a nonzero idempotent. -/
theorem exists_idempotent_mem (h46 : P_46 S) (hJ : Ring.jacobson S = ⊥) {U : TwoSidedIdeal S}
    (hU : U ≠ ⊥) : ∃ u ∈ U, IsIdempotentElem u ∧ u ≠ 0 := by
  obtain ⟨c, hcU, hc0⟩ : ∃ c ∈ U, c ≠ 0 := by
    by_contra! hcon
    exact hU (eq_bot_iff.mpr fun x hx => (TwoSidedIdeal.mem_bot S).mpr (hcon x hx))
  obtain ⟨w, hw⟩ := exists_not_isNilpotent_mul hJ hc0
  obtain ⟨t, m, hm, ht⟩ := h46 (c * w)
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  refine ⟨(c * w) ^ (m' + 1) * t, ?_, ?_, ?_⟩
  · rw [pow_succ', mul_assoc, mul_assoc]
    exact U.mul_mem_right _ _ hcU
  · unfold IsIdempotentElem
    calc (c * w) ^ (m' + 1) * t * ((c * w) ^ (m' + 1) * t)
        = (c * w) ^ (m' + 1) * t * (c * w) ^ (m' + 1) * t := by simp only [mul_assoc]
      _ = _ := by rw [ht]
  · intro h0
    apply hw
    refine ⟨m' + 1, ?_⟩
    rw [← ht, h0, zero_mul]

/-- **Pair lemma.** From a nonzero square-zero `z = q₀ z e` (with `q₀ = e` or `q₀ ⊥ e`) build
orthogonal nonzero idempotents `p ∈ eSe`, `q ∈ q₀Sq₀` and `x ∈ qSp`, `y ∈ pSq` with `y x = p`,
`x y = q`. -/
theorem exists_pair (h46 : P_46 S) (hJ : Ring.jacobson S = ⊥) {e q0 z : S}
    (he : IsIdempotentElem e) (hq0 : IsIdempotentElem q0)
    (hcase : q0 = e ∨ (q0 * e = 0 ∧ e * q0 = 0))
    (hz : q0 * z * e = z) (hz2 : z * z = 0) (hz0 : z ≠ 0) :
    ∃ p q x y : S, IsIdempotentElem p ∧ IsIdempotentElem q ∧ p * q = 0 ∧ q * p = 0 ∧
      p ≠ 0 ∧ q ≠ 0 ∧ e * p = p ∧ p * e = p ∧ q0 * q = q ∧ q * q0 = q ∧
      q * x * p = x ∧ p * y * q = y ∧ y * x = p ∧ x * y = q := by
  have hqz : q0 * z = z := by
    rw [← hz, ← mul_assoc, ← mul_assoc, hq0.eq]
  have hze : z * e = z := by
    rw [← hz, mul_assoc, he.eq]
  have hqz' : ∀ r, q0 * (z * r) = z * r := fun r => by rw [← mul_assoc, hqz]
  have hze' : ∀ r, z * (e * r) = z * r := fun r => by rw [← mul_assoc, hze]
  have hq0' : ∀ r, q0 * (q0 * r) = q0 * r := fun r => by rw [← mul_assoc, hq0.eq]
  have he' : ∀ r, e * (e * r) = e * r := fun r => by rw [← mul_assoc, he.eq]
  have hzz' : ∀ r, z * (z * r) = 0 := fun r => by rw [← mul_assoc, hz2, zero_mul]
  obtain ⟨w, hw⟩ := exists_not_isNilpotent_mul hJ hz0
  set c := z * w * q0 with hc
  clear_value c
  have hqc : q0 * c = c := by simp only [hc, mul_assoc, hqz']
  have hcq : c * q0 = c := by simp only [hc, mul_assoc, hq0.eq]
  have hcpow : ∀ k, c ^ (k + 1) = (z * w) ^ (k + 1) * q0 := by
    intro k
    induction k with
    | zero => simp [hc]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ (z * w) (k + 1)]
      simp only [hc, mul_assoc, hqz']
  have hcnil : ¬ IsNilpotent c := by
    rintro ⟨k, hk⟩
    apply hw
    refine ⟨k + 2, ?_⟩
    have h1 : c ^ (k + 1) = 0 := by rw [pow_succ, hk, zero_mul]
    rw [hcpow] at h1
    calc (z * w) ^ (k + 2) = (z * w) ^ (k + 1) * q0 * (z * w) := by
          rw [pow_succ, mul_assoc _ q0, ← mul_assoc q0, hqz]
      _ = 0 := by rw [h1, zero_mul]
  have hcm : ∀ j, q0 * c ^ (j + 1) = c ^ (j + 1) ∧ c ^ (j + 1) * q0 = c ^ (j + 1) := fun j =>
    ⟨by rw [pow_succ', ← mul_assoc, hqc], by rw [pow_succ, mul_assoc, hcq]⟩
  obtain ⟨t, m, hm, ht⟩ := h46 c
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  set t' := q0 * t * q0 with ht'def
  clear_value t'
  have ht' : c ^ (m' + 1) * t' * c ^ (m' + 1) = c ^ (m' + 1) := by
    rw [show c ^ (m' + 1) * t' * c ^ (m' + 1) = c ^ (m' + 1) * q0 * t * (q0 * c ^ (m' + 1)) by
      simp only [ht'def, mul_assoc], (hcm m').1, (hcm m').2, ht]
  set u := c ^ (m' + 1) * t' with hudef
  clear_value u
  have hu : IsIdempotentElem u := by
    rw [IsIdempotentElem]; nth_rewrite 2 [hudef]; rw [← mul_assoc, ht', ← hudef]
  have hu0 : u ≠ 0 := fun h => hcnil ⟨m' + 1, by rw [← ht', h, zero_mul]⟩
  have hqu : q0 * u = u := by rw [hudef, ← mul_assoc, (hcm m').1]
  have huq : u * q0 = u := by simp only [hudef, ht'def, mul_assoc, hq0.eq]
  set a0 := e * w * q0 * c ^ m' * t' with ha0
  clear_value a0
  have hza0 : z * a0 = u := by
    rw [hudef, pow_succ']
    simp only [ha0, hc, mul_assoc, hze']
  have hea0 : e * a0 = a0 := by simp only [ha0, mul_assoc, he']
  have ha0q : a0 * q0 = a0 := by simp only [ha0, ht'def, mul_assoc, hq0.eq]
  set a := a0 * u with hadef
  clear_value a
  have hza : z * a = u := by rw [hadef, ← mul_assoc, hza0, hu.eq]
  have hau : a * u = a := by rw [hadef, mul_assoc, hu.eq]
  have hea : e * a = a := by rw [hadef, ← mul_assoc, hea0]
  have haq : a * q0 = a := by rw [hadef, mul_assoc, huq]
  set v := a * z with hvdef
  clear_value v
  have hv : IsIdempotentElem v := by
    unfold IsIdempotentElem
    rw [hvdef, mul_assoc, ← mul_assoc z, hza, ← mul_assoc, hau]
  have hvu : v * u = 0 := by
    rw [hvdef, ← hza, mul_assoc, hzz', mul_zero]
  have hva : v * a = a := by rw [hvdef, mul_assoc, hza, hau]
  have hev : e * v = v := by rw [hvdef, ← mul_assoc, hea]
  have hve : v * e = v := by rw [hvdef, mul_assoc, hze]
  have heuv : e * (u * v) = u * v := by
    rcases hcase with rfl | ⟨h1, -⟩
    · rw [← mul_assoc, hqu]
    · have haa : a * a = 0 := by
        calc a * a = a * q0 * (e * a) := by rw [haq, hea]
          _ = a * (q0 * e) * a := by simp only [mul_assoc]
          _ = 0 := by rw [h1, mul_zero, zero_mul]
      have huv : u * v = 0 := by
        rw [← hza, hvdef, mul_assoc, ← mul_assoc a a, haa, zero_mul, mul_zero]
      rw [huv, mul_zero]
  set p := v - u * v with hpdef
  clear_value p
  have hpv : p * v = p := by rw [hpdef, sub_mul, hv.eq, mul_assoc, hv.eq]
  have hpu : p * u = 0 := by rw [hpdef, sub_mul, hvu, mul_assoc, hvu, mul_zero, sub_self]
  have hup : u * p = 0 := by rw [hpdef, mul_sub, ← mul_assoc, hu.eq, sub_self]
  have hp : IsIdempotentElem p := by
    rw [IsIdempotentElem]; nth_rewrite 2 [hpdef]
    rw [mul_sub, hpv, ← mul_assoc, hpu, zero_mul, sub_zero]
  have hep : e * p = p := by rw [hpdef, mul_sub, hev, heuv]
  have hpe : p * e = p := by rw [hpdef, sub_mul, hve, mul_assoc, hve]
  have hpa : p * a = a - u * a := by rw [hpdef, sub_mul, hva, mul_assoc, hva]
  have hzu : z * u = 0 := by rw [← hza, hzz']
  refine ⟨p, u, u * z * p, p * a * u, hp, hu, hpu, hup, ?_, hu0, hep, hpe, hqu, huq, ?_, ?_, ?_,
    ?_⟩
  · intro h0
    apply hu0
    calc u = u * z * a * u := by rw [mul_assoc u, hza, hu.eq, hu.eq]
      _ = u * z * (p * a) * u + u * z * u * a * u := by
          rw [hpa, mul_sub, sub_mul]; simp only [mul_assoc]; abel
      _ = 0 := by rw [h0, zero_mul, mul_zero, zero_mul, mul_assoc u z u, hzu]; simp
  · rw [show u * (u * z * p) * p = (u * u) * z * (p * p) by simp only [mul_assoc], hu.eq, hp.eq]
  · rw [show p * (p * a * u) * u = (p * p) * a * (u * u) by simp only [mul_assoc], hu.eq, hp.eq]
  · calc p * a * u * (u * z * p) = p * (a * (u * u)) * z * p := by simp only [mul_assoc]
      _ = p * v * p := by rw [hu.eq, hau, hvdef]; simp only [mul_assoc]
      _ = p := by rw [hpv, hp.eq]
  · calc u * z * p * (p * a * u) = u * z * (p * a) * u := by
          rw [show u * z * p * (p * a * u) = u * z * (p * p) * a * u by simp only [mul_assoc],
            hp.eq]; simp only [mul_assoc]
      _ = u * (z * a) * u - u * (z * u) * a * u := by
          rw [hpa, mul_sub, sub_mul]; simp only [mul_assoc]
      _ = u := by rw [hza, hzu, hu.eq, hu.eq]; simp

/-- `U` contains a `k × k` system of matrix units `E` with `E 0 0 ≠ 0` (`k > 0`). -/
def IsSystem (U : TwoSidedIdeal S) (k : ℕ) : Prop :=
  ∃ (hk : 0 < k) (E : Fin k → Fin k → S),
    (∀ i j k' l, E i j * E k' l = if j = k' then E i l else 0) ∧ (∀ i j, E i j ∈ U) ∧
      E ⟨0, hk⟩ ⟨0, hk⟩ ≠ 0

/-- **Extension lemma.** A `k`-system `E` together with `p ∈ eSe` (`e = E₀₀`), `q` orthogonal to
the system through `p`, and `x, y` with `y x = p`, `x y = q` gives a `(k+1)`-system. -/
theorem isSystem_succ {U : TwoSidedIdeal S} {k : ℕ} (hk : 0 < k) {E : Fin k → Fin k → S}
    (hE : ∀ i j k' l, E i j * E k' l = if j = k' then E i l else 0) (hEU : ∀ i j, E i j ∈ U)
    {p q x y : S} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hp0 : p ≠ 0)
    (hep : E ⟨0, hk⟩ ⟨0, hk⟩ * p = p) (hpe : p * E ⟨0, hk⟩ ⟨0, hk⟩ = p)
    (h1 : ∀ b, p * E ⟨0, hk⟩ b * q = 0) (h2 : ∀ b, q * E b ⟨0, hk⟩ * p = 0)
    (hx : q * x * p = x) (hy : p * y * q = y) (hyx : y * x = p) (hxy : x * y = q) :
    IsSystem U (k + 1) := by
  set o : Fin k := ⟨0, hk⟩ with ho
  clear_value o
  have hxp : x * p = x := by rw [← hx, mul_assoc, hp.eq]
  have hqx : q * x = x := by rw [← hx, ← mul_assoc, ← mul_assoc, hq.eq]
  have hpy : p * y = y := by rw [← hy, ← mul_assoc, ← mul_assoc, hp.eq]
  have hyq : y * q = y := by rw [← hy, mul_assoc, hq.eq]
  have hxe : x * E o o = x := by rw [← hxp, mul_assoc, hpe]
  have hey : E o o * y = y := by rw [← hpy, ← mul_assoc, hep]
  have A : ∀ {a b c : S}, a * b = c → ∀ r, a * (b * r) = c * r := fun h r => by
    rw [← mul_assoc, h]
  have Z : ∀ {a b : S}, a * b = 0 → ∀ r, a * (b * r) = 0 := fun h r => by
    rw [← mul_assoc, h, zero_mul]
  have hE' : ∀ i j k' l r, E i j * (E k' l * r) = if j = k' then E i l * r else 0 := by
    intro i j k' l r; rw [← mul_assoc, hE]; split_ifs <;> simp
  have v1 : ∀ b, p * (E o b * q) = 0 := fun b => by rw [← mul_assoc, h1]
  have v2 : ∀ b, q * (E b o * p) = 0 := fun b => by rw [← mul_assoc, h2]
  have v3 : ∀ b, p * (E o b * x) = 0 := fun b => by
    rw [show p * (E o b * x) = p * (E o b * q) * x by rw [mul_assoc, mul_assoc, hqx], v1, zero_mul]
  have v4 : ∀ b, y * (E b o * p) = 0 := fun b => by rw [← hyq, mul_assoc, v2, mul_zero]
  have v5 : ∀ b, y * (E b o * y) = 0 := fun b => by
    rw [show y * (E b o * y) = y * (E b o * p) * y by rw [mul_assoc, mul_assoc, hpy], v4, zero_mul]
  have v6 : ∀ b, x * (E o b * q) = 0 := fun b => by rw [← hxp, mul_assoc, v1, mul_zero]
  have v7 : ∀ b, x * (E o b * x) = 0 := fun b => by
    rw [show x * (E o b * x) = x * (E o b * q) * x by rw [mul_assoc, mul_assoc, hqx], v6, zero_mul]
  have v8 : ∀ b, q * (E b o * y) = 0 := fun b => by
    rw [show q * (E b o * y) = q * (E b o * p) * y by rw [mul_assoc, mul_assoc, hpy], v2, zero_mul]
  have w1 : ∀ b r, p * (E o b * (q * r)) = 0 := fun b r => by
    rw [← mul_assoc (E _ _), Z (v1 b)]
  have w2 : ∀ b r, q * (E b o * (p * r)) = 0 := fun b r => by
    rw [← mul_assoc (E _ _), Z (v2 b)]
  have w3 : ∀ b r, p * (E o b * (x * r)) = 0 := fun b r => by
    rw [← mul_assoc (E _ _), Z (v3 b)]
  have w4 : ∀ b r, y * (E b o * (p * r)) = 0 := fun b r => by
    rw [← mul_assoc (E _ _), Z (v4 b)]
  have w5 : ∀ b r, y * (E b o * (y * r)) = 0 := fun b r => by
    rw [← mul_assoc (E _ _), Z (v5 b)]
  have w6 : ∀ b r, x * (E o b * (q * r)) = 0 := fun b r => by
    rw [← mul_assoc (E _ _), Z (v6 b)]
  have w7 : ∀ b r, x * (E o b * (x * r)) = 0 := fun b r => by
    rw [← mul_assoc (E _ _), Z (v7 b)]
  have w8 : ∀ b r, q * (E b o * (y * r)) = 0 := fun b r => by
    rw [← mul_assoc (E _ _), Z (v8 b)]
  let F : Fin (k + 1) → Fin (k + 1) → S := fun i j =>
    Fin.lastCases (Fin.lastCases q (fun j => x * E o j) j)
      (fun i => Fin.lastCases (E i o * y) (fun j => E i o * (p * E o j)) j) i
  refine ⟨Nat.succ_pos k, F, ?_, ?_, ?_⟩
  · intro i j k' l
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      induction k' using Fin.lastCases <;> induction l using Fin.lastCases <;>
      simp only [F, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.castSucc_inj,
        Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, ite_true, ite_false, mul_assoc, hE',
        mul_ite, mul_zero, hq.eq, A hp.eq, hpy, hyq, hey, A hxp, A hqx, hxy, A hyx, A hep, v1, v5,
        v6, v8, w2, w3, w4, w7]
  · have hpU : p ∈ U := by rw [← hep]; exact U.mul_mem_right _ _ (hEU o o)
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [F, Fin.lastCases_last, Fin.lastCases_castSucc]
    · rw [← hxy, ← hxp, mul_assoc]; exact U.mul_mem_left _ _ (U.mul_mem_right _ _ hpU)
    · rw [← hxp, mul_assoc]; exact U.mul_mem_left _ _ (U.mul_mem_right _ _ hpU)
    · exact U.mul_mem_right _ _ (hEU _ _)
    · exact U.mul_mem_right _ _ (hEU _ _)
  · have h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = Fin.castSucc o := by rw [ho]; rfl
    rw [h0]
    simp only [F, Fin.lastCases_castSucc, ← mul_assoc, hep, hpe]
    exact hp0

/-- A `j`-system gives a nilpotent element of index `j`, so `j` is at most any uniform bound
`n` on the index of nilpotence. -/
theorem le_of_isSystem {n : ℕ} (hn : ∀ x : S, IsNilpotent x → x ^ n = 0)
    {U : TwoSidedIdeal S} {j : ℕ} (h : IsSystem U j) : j ≤ n := by
  classical
  obtain ⟨hj, E, hE, -, h0⟩ := h
  let G : ℕ → ℕ → S := fun a b => if h : a < j ∧ b < j then E ⟨a, h.1⟩ ⟨b, h.2⟩ else 0
  have hG : ∀ a b c d, G a b * G c d = if b = c ∧ b < j then G a d else 0 := by
    intro a b c d
    simp only [G]
    by_cases hab : a < j ∧ b < j
    · by_cases hcd : c < j ∧ d < j
      · rw [dite_eq_left hab, dite_eq_left hcd, hE]
        by_cases hbc : b = c
        · subst hbc
          simp [hab, hcd]
        · have : (⟨b, hab.2⟩ : Fin j) ≠ ⟨c, hcd.1⟩ := fun h => hbc (Fin.mk.inj h)
          simp [this, hbc]
      · rw [dite_eq_right hcd, mul_zero]
        by_cases hbc : b = c ∧ b < j
        · rw [ite_eq_left hbc, dite_eq_right]; omega
        · rw [ite_eq_right hbc]
    · rw [dite_eq_right hab, zero_mul]
      by_cases hbc : b = c ∧ b < j
      · rw [ite_eq_left hbc, dite_eq_right]; omega
      · rw [ite_eq_right hbc]
  set x : S := ∑ a ∈ range j, G a (a + 1) with hx
  have hpow : ∀ t, x ^ (t + 1) = ∑ a ∈ range j, G a (a + t + 1) := by
    intro t
    induction t with
    | zero => simp [hx]
    | succ t ih =>
      rw [pow_succ, ih, hx, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      simp only [hG]
      by_cases hlt : a + t + 1 < j
      · have : ∀ c ∈ range j, (if a + t + 1 = c ∧ a + t + 1 < j then G a (c + 1) else 0) =
            if a + t + 1 = c then G a (a + (t + 1) + 1) else 0 := by
          intro c _
          by_cases hc : a + t + 1 = c
          · subst hc; simp [hlt]; ring_nf
          · simp [hc]
        rw [sum_congr rfl this, sum_ite_eq]
        simp [hlt]
      · have hz : G a (a + (t + 1) + 1) = 0 := by
          simp only [G]; rw [dite_eq_right]; omega
        rw [hz]
        exact sum_eq_zero fun c _ => by simp [hlt]
  have hGz : ∀ a b, j ≤ b → G a b = 0 := fun a b hb => by simp only [G]; rw [dite_eq_right]; omega
  have hxnil : IsNilpotent x := by
    refine ⟨j, ?_⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [hpow]
    exact sum_eq_zero fun a _ => hGz _ _ (by omega)
  have hxn := hn x hxnil
  by_contra hlt
  push Not at hlt
  have hE0 : E ⟨0, hj⟩ ⟨j - 1, by omega⟩ ≠ 0 := by
    intro h
    apply h0
    have := hE ⟨0, hj⟩ ⟨j - 1, by omega⟩ ⟨j - 1, by omega⟩ ⟨0, hj⟩
    rw [ite_eq_left rfl, h, zero_mul] at this
    exact this.symm
  rcases n with _ | n
  · apply h0
    rw [pow_zero] at hxn
    rw [← one_mul (E _ _), hxn, zero_mul]
  · have : x ^ (j - 2 + 1) = 0 := pow_eq_zero_of_le (by omega) hxn
    rw [hpow, sum_eq_single 0] at this
    · apply hE0
      rw [← this]
      simp only [G]
      rw [dite_eq_left ⟨hj, by omega⟩]
      congr 2
      omega
    · intro b _ hb
      exact hGz _ _ (by omega)
    · intro h; exact absurd (mem_range.mpr hj) h

/-- In a corner `eSe` without nonzero square-zero elements, nilpotent elements vanish. -/
theorem corner_eq_zero_of_isNilpotent {e b : S} (he : IsIdempotentElem e)
    (hno : ∀ z, e * z * e = z → z * z = 0 → z = 0) (hb : e * b * e = b)
    (hnil : IsNilpotent b) : b = 0 := by
  obtain ⟨j, hj⟩ := hnil
  have heb : e * b = b := by rw [← hb, ← mul_assoc, ← mul_assoc, he.eq]
  have hbe : b * e = b := by rw [← hb, mul_assoc, he.eq]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | _ | m
    · rw [← one_mul b, ← pow_zero b, hj, zero_mul]
    · simpa using hj
    · apply ih (m + 1) (by omega)
      apply hno
      · have h1 : b ^ (m + 1) * e = b ^ (m + 1) := by rw [pow_succ, mul_assoc, hbe]
        have h2 : e * b ^ (m + 1) = b ^ (m + 1) := by rw [pow_succ', ← mul_assoc, heb]
        rw [h2, h1]
      · rw [← pow_add]
        exact pow_eq_zero_of_le (by omega) hj

theorem corner_of {e z : S} (h1 : e * z = z) (h2 : z * e = z) : e * z * e = z := by
  rw [h1, h2]

/-- A corner `eSe` of a π-regular ring without nonzero square-zero elements is von Neumann
regular: every `a ∈ eSe` has `y ∈ eSe` with `a y a = a`. -/
theorem corner_regular (h46 : P_46 S) {e a : S} (he : IsIdempotentElem e)
    (hno : ∀ z, e * z * e = z → z * z = 0 → z = 0) (ha : e * a * e = a) :
    ∃ y, e * y * e = y ∧ a * y * a = a := by
  have hea : e * a = a := by rw [← ha, ← mul_assoc, ← mul_assoc, he.eq]
  have hae : a * e = a := by rw [← ha, mul_assoc, he.eq]
  have hred : ∀ b, e * b * e = b → IsNilpotent b → b = 0 := fun b hb hn =>
    corner_eq_zero_of_isNilpotent he hno hb hn
  obtain ⟨t, m, hm, ht⟩ := h46 a
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have heam : e * a ^ (m' + 1) = a ^ (m' + 1) := by rw [pow_succ', ← mul_assoc, hea]
  have hame : a ^ (m' + 1) * e = a ^ (m' + 1) := by rw [pow_succ, mul_assoc, hae]
  set t' := e * t * e with ht'
  clear_value t'
  have hT : a ^ (m' + 1) * t' * a ^ (m' + 1) = a ^ (m' + 1) := by
    rw [ht', show a ^ (m' + 1) * (e * t * e) * a ^ (m' + 1) =
      a ^ (m' + 1) * e * t * (e * a ^ (m' + 1)) by simp only [mul_assoc], hame, heam, ht]
  set f := a ^ (m' + 1) * t' with hf
  clear_value f
  have hff : f * f = f := by
    nth_rewrite 2 [hf]
    rw [← mul_assoc, hT, hf]
  have hfe : f * e = f := by simp only [hf, ht', mul_assoc, he.eq]
  have hef : e * f = f := by rw [hf, ← mul_assoc, heam]
  -- `f` is central in the corner
  have hcen : ∀ b, e * b * e = b → f * b = b * f := by
    intro b hb
    have hbe : b * e = b := by rw [← hb, mul_assoc, he.eq]
    have heb : e * b = b := by rw [← hb, ← mul_assoc, ← mul_assoc, he.eq]
    have hff' : ∀ r, f * (f * r) = f * r := fun r => by rw [← mul_assoc, hff]
    have h1 : f * b = f * b * f := by
      have := hno (f * b - f * b * f) (corner_of
        (by rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, hef])
        (by rw [sub_mul, mul_assoc, hbe, mul_assoc, hfe])) (by
        simp only [mul_sub, sub_mul, mul_assoc, hff']; abel)
      exact sub_eq_zero.mp this
    have h2 : b * f = f * b * f := by
      have := hno (b * f - f * b * f) (corner_of
        (by rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, hef, heb])
        (by rw [sub_mul, mul_assoc, hfe, mul_assoc, hfe]))
        (by
        simp only [mul_sub, sub_mul, mul_assoc, hff']; abel)
      exact sub_eq_zero.mp this
    rw [h1, h2]
  have hfa : f * a = a * f := hcen a ha
  -- `a (e - f)` is a nilpotent element of the corner
  have hcomm : Commute a (e - f) := by
    change a * (e - f) = (e - f) * a
    rw [mul_sub, sub_mul, hae, hea, hfa]
  have hidem : IsIdempotentElem (e - f) := by
    change (e - f) * (e - f) = e - f
    rw [mul_sub, sub_mul, sub_mul, he.eq, hef, hfe, hff]; abel
  have hzero : a * (e - f) = 0 := by
    apply hred
    · exact corner_of (by rw [← mul_assoc, hea]) (by rw [mul_assoc, sub_mul, he.eq, hfe])
    · refine ⟨m' + 1, ?_⟩
      rw [hcomm.mul_pow, hidem.pow_succ_eq, mul_sub, hame]
      have : a ^ (m' + 1) * f = a ^ (m' + 1) := by
        rw [(Commute.pow_left (show Commute a f from hfa.symm) (m' + 1)).eq, hT]
      rw [this, sub_self]
  have haf : a * f = a := by
    have := sub_eq_zero.mp (show a * e - a * f = 0 by rw [← mul_sub, hzero])
    rw [hae] at this; exact this.symm
  refine ⟨e * (a ^ m' * t') * e, by simp only [← mul_assoc, he.eq]; rw [mul_assoc _ e e, he.eq], ?_⟩
  calc a * (e * (a ^ m' * t') * e) * a = a * a ^ m' * t' * a := by
        simp only [← mul_assoc, hae]; rw [mul_assoc _ e a, hea]
    _ = f * a := by rw [hf, ← pow_succ']
    _ = a := by rw [hfa, haf]

end PIRegularMatrix

end DartLean
