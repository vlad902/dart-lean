module

public import DartLean.Slop.RingTheorems.T_101291.Freeness
public import DartLean.Slop.PI.PIMatrixRegev
import Mathlib.Algebra.Ring.Subring.MulOpposite

@[expose] public section

namespace DartLean

/-! # Polynomial identities and semipotence of FI-injective rings

The algebraic step works in any ring. If `t * x² = x`, triangular substitutions in a
monic multilinear identity show that the idempotent defect of `t * x` is nilpotent,
with exponent bounded by the degree of the identity.
-/

namespace FIPolynomialIdentity

open scoped BigOperators

variable {R : Type*} [Ring R]

private theorem triangularProduct (B : ℕ → R) (x z : R)
    (step : ∀ i, B i * x ^ (i + 1) = x ^ i * z)
    (vanish : ∀ i j, i + 1 < j → B i * x ^ j = 0)
    (n : ℕ) (l : List ℕ) (hl : l.length = n) (hn : l.Nodup)
    (hb : ∀ i ∈ l, i < n) :
    (l.map B).prod * x ^ n = if l = List.range n then z ^ n else 0 := by
  induction n generalizing l with
  | zero =>
      have : l = [] := List.length_eq_zero_iff.mp hl
      subst l
      simp
  | succ n ih =>
      rcases l.eq_nil_or_concat' with rfl | ⟨l, i, rfl⟩
      · simp at hl
      have hlen : l.length = n := by simpa using hl
      have hi : i < n + 1 := hb i (by simp)
      obtain ⟨hnl, -, hdisj⟩ := List.nodup_append'.mp hn
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_assoc]
      by_cases h : i = n
      · subst i
        rw [step, ← mul_assoc, ih l hlen hnl]
        · by_cases he : l = List.range n
          · subst l
            simp [List.range_succ, pow_succ]
          · have he' : l ++ [n] ≠ List.range (n + 1) := by
              simpa [List.range_succ] using he
            simp [he, he']
        · intro j hj
          have hj' := hb j (by simp [hj])
          have hne : j ≠ n := fun he => hdisj hj (by simp [he])
          omega
      · have he' : l ++ [i] ≠ List.range (n + 1) := by
          simp [List.range_succ, h]
        rw [vanish i (n + 1) (by omega), mul_zero, ite_eq_right (fun h => (he' h).elim)]

/-- The coefficient of the ordered word in a degree-`n` permutation identity annihilates the
`n`-th power of the idempotent defect of any `t * x` with `t * x² = x`. -/
theorem smul_defect_pow_eq_zero {n : ℕ} {c : Equiv.Perm (Fin n) → ℤ}
    (hid : ∀ V : Fin n → R, ∑ σ, c σ • (List.ofFn fun i => V (σ i)).prod = 0)
    {t x : R} (ht : t * x * x = x) :
    c 1 • (t * x - (t * x) ^ 2) ^ n = 0 := by
  classical
  let y := t * x
  let a := 1 - y
  let z := a * y
  let B (i : ℕ) := x ^ i * a * t ^ (i + 1)
  have hax : a * x = 0 := by
    dsimp [a, y]
    rw [sub_mul, one_mul, ht, sub_self]
  have htxk (k : ℕ) : t * x ^ (k + 2) = x ^ (k + 1) := by
    induction k with
    | zero => simpa [pow_two, mul_assoc] using ht
    | succ k ih =>
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ, ← mul_assoc, ih, ← pow_succ]
  have hpower (i : ℕ) : t ^ i * x ^ (i + 1) = x := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mul_assoc, htxk, ih]
  have hstep (i : ℕ) : B i * x ^ (i + 1) = x ^ i * z := by
    dsimp only [B, z, y]
    rw [pow_succ' t i, mul_assoc, mul_assoc t, hpower, mul_assoc]
  have hvanish (i j : ℕ) (hij : i + 1 < j) : B i * x ^ j = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show i + 2 ≤ j by omega)
    rw [pow_add x (i + 2) k, ← mul_assoc]
    have hkill : B i * x ^ (i + 2) = 0 := by
      dsimp only [B]
      rw [mul_assoc, hpower (i + 1), mul_assoc, hax, mul_zero]
    rw [hkill, zero_mul]
  have heval (σ : Equiv.Perm (Fin n)) :
      (List.ofFn fun i => B (σ i).val).prod * x ^ n = if σ = 1 then z ^ n else 0 := by
    let l := List.ofFn fun i => (σ i).val
    have hl : l = List.range n ↔ σ = 1 := by
      have hrange : List.ofFn (fun i : Fin n => i.val) = List.range n := by
        apply List.ext_getElem (by simp)
        intro j hj hj'
        simp
      rw [← hrange, List.ofFn_inj]
      constructor
      · intro h
        ext i
        exact congrFun h i
      · rintro rfl
        rfl
    rw [show (List.ofFn fun i => B (σ i).val) = l.map B by rw [List.map_ofFn]; rfl,
      triangularProduct B x z hstep hvanish n l (by simp [l])
        (List.nodup_ofFn.mpr (Fin.val_injective.comp σ.injective)) (by simp [l])]
    simp [hl]
  have hz := congrArg (· * x ^ n) (hid fun i => B i.val)
  simp only [Finset.sum_mul, smul_mul_assoc, zero_mul, heval, smul_ite, smul_zero] at hz
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))] at hz
  · have hza : z = y - y ^ 2 := by simp [z, a, sub_mul, pow_two]
    simpa [hza, y] using hz
  · intro σ _ hσ
    simp [hσ]
  · simp

/-- A degree-`n` permutation identity with coefficient `1` at the ordered word gives an
explicit nilpotence bound on the shift defect. -/
theorem defect_pow_eq_zero {n : ℕ} {c : Equiv.Perm (Fin n) → ℤ} (hc : c 1 = 1)
    (hid : ∀ V : Fin n → R, ∑ σ, c σ • (List.ofFn fun i => V (σ i)).prod = 0)
    {t x : R} (ht : t * x * x = x) :
    (t * x - (t * x) ^ 2) ^ n = 0 := by
  simpa only [hc, one_zsmul] using smul_defect_pow_eq_zero hid ht

/-- The PI obstruction is independent of injectivity and semipotence. -/
theorem isNilpotent_defect_of_PI (h : P_51 R) {t x : R} (ht : t * x * x = x) :
    IsNilpotent (t * x - (t * x) ^ 2) := by
  obtain ⟨n, c, hc, hid⟩ := P51.Regev.exists_perm_identity h
  exact ⟨n, defect_pow_eq_zero hc hid ht⟩

/-- Left-handed FI-injectivity suffices on a PI ring. -/
theorem p48_of_left (hFI : P_108.left R) (hPI : P_51 R) : P_48 R := by
  refine FIIZero.p48_of_isNilpotent hFI fun x t _ ht => ?_
  obtain ⟨n, hn⟩ := isNilpotent_defect_of_PI (P_51.symmetric hPI)
    (t := MulOpposite.op t) (x := MulOpposite.op x) (by
      apply MulOpposite.unop_injective
      simpa [mul_assoc] using ht)
  exact ⟨n, by simpa using congrArg MulOpposite.unop hn⟩

/-- Left FI-injectivity also suffices when every pair belongs to a PI subring. -/
theorem p48_of_pairwise_PI_left (hFI : P_108.left R)
    (hPI : ∀ x t : R, ∃ S : Subring R, x ∈ S ∧ t ∈ S ∧ P_51 S) : P_48 R := by
  refine FIIZero.p48_of_isNilpotent hFI fun x t _ hxt => ?_
  obtain ⟨S, hx, ht, hS⟩ := hPI x t
  let x' : S := ⟨x, hx⟩
  let t' : S := ⟨t, ht⟩
  have h' : x' * x' * t' = x' := Subtype.ext hxt
  obtain ⟨n, hn⟩ := isNilpotent_defect_of_PI (P_51.symmetric hS)
    (t := MulOpposite.op t') (x := MulOpposite.op x') (by
      apply MulOpposite.unop_injective
      simpa [mul_assoc] using h')
  have hz : (x' * t' - (x' * t') ^ 2) ^ n = 0 := by simpa using congrArg MulOpposite.unop hn
  refine ⟨n, ?_⟩
  exact congrArg Subtype.val hz

/-- In particular it suffices that each two-generated unital subring satisfies a PI. -/
theorem p48_of_twoGenerated_PI_left (hFI : P_108.left R)
    (hPI : ∀ x t : R, P_51 (Subring.closure ({x, t} : Set R))) : P_48 R := by
  refine p48_of_pairwise_PI_left hFI fun x t => ⟨_, ?_, ?_, hPI x t⟩
  · exact Subring.subset_closure (by simp)
  · exact Subring.subset_closure (by simp)

/-- Right FI-injectivity also suffices when each pair belongs to a PI subring. -/
theorem p48_of_pairwise_PI_right (hFI : P_108.right R)
    (hPI : ∀ x t : R, ∃ S : Subring R, x ∈ S ∧ t ∈ S ∧ P_51 S) : P_48 R := by
  apply (P_48.symmetric_iff R).mpr
  refine p48_of_pairwise_PI_left hFI fun x t => ?_
  obtain ⟨S, hx, ht, hS⟩ := hPI x.unop t.unop
  exact ⟨S.op, hx, ht, P_51.well_defined S.mopRingEquivOp (P_51.symmetric hS)⟩

/-- The right-handed two-generated PI criterion. -/
theorem p48_of_twoGenerated_PI_right (hFI : P_108.right R)
    (hPI : ∀ x t : R, P_51 (Subring.closure ({x, t} : Set R))) : P_48 R := by
  refine p48_of_pairwise_PI_right hFI fun x t => ⟨_, ?_, ?_, hPI x t⟩
  · exact Subring.subset_closure (by simp)
  · exact Subring.subset_closure (by simp)

end FIPolynomialIdentity

variable {R : Type*} [Ring R]

/-- A right FI-injective PI ring is semipotent. -/
@[dart_ring_theorem]
theorem T_101291 : P_108.right R ∧ P_51 R → P_48 R :=
  fun ⟨hFI, hPI⟩ => (P_48.symmetric_iff R).mpr
    (FIPolynomialIdentity.p48_of_left hFI (P_51.symmetric hPI))

/-- A left FI-injective PI ring is semipotent. -/
theorem T_101291_mirror : P_108.left R ∧ P_51 R → P_48 R :=
  fun ⟨hFI, hPI⟩ => FIPolynomialIdentity.p48_of_left hFI hPI

end DartLean
