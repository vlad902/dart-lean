module

public import DartLean.Slop.Products.PiOre
public import DartLean.Slop.Localization.MenalOre
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section

/-!
# `∏ₙ Mₙ(K)` is Ore but its polynomial ring is not (Cedó–Herbera)

F. Cedó and D. Herbera, *The Ore condition for polynomial and power series rings*, Comm. Algebra
**23** (1995), no. 14, 5131–5159, Lemma 2.9: a ring containing `∏ᵢ M_{nᵢ}(Sᵢ)` with `nᵢ` strictly
increasing has a polynomial ring that is neither left nor right Ore.  We formalize the special case
`S K := ∏_{n : ℕ} M_{n+1}(K)`, which is itself Ore (every factor is Artinian, hence classical, and
products of Ore rings are Ore — `PiOre.piOreSet`).

**The argument (left-handed, matching Mathlib's `OreSet`).**  Let `a = (aₙ)` be the nilpotent
shift (`(aₙ)ᵢⱼ = 1` iff `j = i + 1`) and `b = (E₀₀)`.  The element `s := 1 − a X` is a
non-zero-divisor of `S[X]` (`one_sub_C_mul_X_mem_nonZeroDivisors`).  If `S[X]` were Ore, there
would be `p` and a regular `q` with `p (1 − a X) = q b`.  Comparing coefficients in the `n`-th
factor gives `(p_{j+l})_{i,l} = (q_j)_{i,0}` for `l ≤ n`; with `n > deg p` and `l = n` the left
side vanishes, so column `0` of every `(q_j)ₙ` is zero, i.e. `q · (E₀₀ in factor n) = 0` —
contradicting regularity of `q`.  The unbounded nilpotence index of `a` is exactly what makes this
work for every `p`.
-/

open Polynomial

namespace DartLean

namespace R_100081

/-- `1 − a X` is a non-zero-divisor of `R[X]`, for any `a` in any ring `R`. -/
theorem one_sub_C_mul_X_mem_nonZeroDivisors {R : Type*} [Ring R] (a : R) :
    (1 - C a * X : R[X]) ∈ nonZeroDivisors R[X] := by
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · have h0 : f.coeff 0 = 0 := by
      simpa [sub_mul, mul_assoc] using congrArg (·.coeff 0) hf
    have hs : ∀ j, f.coeff (j + 1) = a * f.coeff j := fun j => by
      have := congrArg (·.coeff (j + 1)) hf
      simpa [sub_mul, mul_assoc, coeff_X_mul, coeff_C_mul, sub_eq_zero] using this
    ext j
    induction j with
    | zero => simpa using h0
    | succ j ih => simp [hs, ih]
  · have h0 : f.coeff 0 = 0 := by
      simpa [mul_sub, ← mul_assoc] using congrArg (·.coeff 0) hf
    have hs : ∀ j, f.coeff (j + 1) = f.coeff j * a := fun j => by
      have := congrArg (·.coeff (j + 1)) hf
      simpa [mul_sub, ← mul_assoc, coeff_mul_X, coeff_mul_C, sub_eq_zero] using this
    ext j
    induction j with
    | zero => simpa using h0
    | succ j ih => simp [hs, ih]

variable (K : Type*) [Ring K]

/-- `∏_{n : ℕ} M_{n+1}(K)`. -/
abbrev S := ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) K

/-- The nilpotent shift in every factor: `(aₙ)ᵢⱼ = 1` iff `j = i + 1`. -/
def shift : S K := fun _ i j => if (j : ℕ) = i + 1 then 1 else 0

/-- The matrix unit `E₀₀` in every factor. -/
def e00 : S K := fun _ i j => if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0

variable {K}

theorem mul_shift_zero {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin (n + 1)) :
    (M * shift K n) i 0 = 0 := by
  simp [Matrix.mul_apply, shift]

theorem mul_shift_succ {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin (n + 1))
    {l : ℕ} (hl : l + 1 < n + 1) :
    (M * shift K n) i ⟨l + 1, hl⟩ = M i ⟨l, by omega⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨l, by omega⟩]
  · simp [shift]
  · intro r _ hr
    have : ¬ (l = (r : ℕ)) := fun h => hr (Fin.ext (by simp [h]))
    simp [shift, this]
  · simp

theorem mul_e00_zero {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin (n + 1)) :
    (M * e00 K n) i 0 = M i 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp [e00]
  · intro r _ hr
    have : ¬ ((r : ℕ) = 0) := fun h => hr (Fin.ext h)
    simp [e00, this]
  · simp

theorem mul_e00_succ {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin (n + 1))
    {l : ℕ} (hl : l + 1 < n + 1) :
    (M * e00 K n) i ⟨l + 1, hl⟩ = 0 := by
  simp [Matrix.mul_apply, e00]

/-- The coefficient recursion: from `p (1 − a X) = q b`, in the `n`-th factor,
`(p_{j+l})_{i,l} = (q_j)_{i,0}` for every `l ≤ n`. -/
theorem coeff_entry {p q : (S K)[X]} (h : p * (1 - C (shift K) * X) = q * C (e00 K))
    (n : ℕ) (i : Fin (n + 1)) :
    ∀ (l : ℕ) (hl : l < n + 1) (j : ℕ),
      (p.coeff (j + l)) n i ⟨l, hl⟩ = (q.coeff j) n i 0 := by
  have hc : ∀ j, p.coeff j - (if j = 0 then 0 else p.coeff (j - 1) * shift K) =
      q.coeff j * e00 K := fun j => by
    have := congrArg (·.coeff j) h
    rcases j with _ | j
    · simpa [mul_sub, ← mul_assoc, coeff_mul_C] using this
    · simpa [mul_sub, ← mul_assoc, coeff_mul_X, coeff_mul_C] using this
  intro l
  induction l with
  | zero =>
    intro hl j
    have := congrFun (congrFun (congrFun (hc j) n) i) 0
    rcases j with _ | j
    · simpa [mul_e00_zero] using this
    · simpa [Pi.mul_apply, mul_shift_zero, mul_e00_zero] using this
  | succ l ih =>
    intro hl j
    have := congrFun (congrFun (congrFun (hc (j + l + 1)) n) i) ⟨l + 1, hl⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
      Pi.sub_apply, Pi.mul_apply, Matrix.sub_apply, mul_shift_succ _ _ hl,
      mul_e00_succ _ _ hl, sub_eq_zero] at this
    rw [← add_assoc, this, ih (by omega) j]

variable [Nontrivial K]

/-- **The key computation**: no `p` and regular `q` satisfy `p (1 − a X) = q b` in `S[X]`. -/
theorem no_ore_witness {p q : (S K)[X]} (h : p * (1 - C (shift K) * X) = q * C (e00 K))
    (hq : q ∈ nonZeroDivisors (S K)[X]) : False := by
  classical
  set n := p.natDegree + 1
  have hcol : ∀ j (i : Fin (n + 1)), (q.coeff j) n i 0 = 0 := fun j i => by
    rw [← coeff_entry h n i n (by omega) j,
      coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl
  let c : S K := Pi.single n (e00 K n)
  have hc : c ≠ 0 := by
    intro h0
    have := congrFun (congrFun (congrFun h0 n) 0) 0
    simp [c, e00] at this
  have hqc : q * C c = 0 := by
    ext j m i l
    rw [coeff_mul_C]
    by_cases hm : m = n
    · subst hm
      simp only [Pi.mul_apply, c, Pi.single_eq_same, coeff_zero, Pi.zero_apply,
        Matrix.zero_apply]
      rcases l with ⟨_ | l, hl⟩
      · exact (mul_e00_zero _ i).trans (hcol j i)
      · exact mul_e00_succ _ i hl
    · simp [Pi.mul_apply, c, Pi.single_eq_of_ne hm]
  exact hc (C_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hq).1 _ hqc))

/-- **`(∏ₙ Mₙ(K))[X]` is not (left) Ore** (Cedó–Herbera, Lemma 2.9). -/
theorem not_P_94_left_polynomial : ¬ P_94.left (S K)[X] := by
  rintro ⟨inst⟩
  let s : nonZeroDivisors (S K)[X] :=
    ⟨1 - C (shift K) * X, one_sub_C_mul_X_mem_nonZeroDivisors _⟩
  exact no_ore_witness (inst.ore_eq (C (e00 K)) s).symm (inst.oreDenom (C (e00 K)) s).property

/-- **`∏ₙ Mₙ(K)` is (left) Ore** for a field `K`: each factor is Artinian, hence classical, hence
Ore (`Menal.oreSetOfIsUnit`), and products of Ore rings are Ore (`PiOre.piOreSet`). -/
theorem P_94_left {F : Type} [Field F] : P_94.left (S F) :=
  ⟨PiOre.piOreSet _ fun _ =>
    Menal.oreSetOfIsUnit fun _ hs => IsArtinianRing.isUnit_of_mem_nonZeroDivisors hs⟩

end R_100081

end DartLean
