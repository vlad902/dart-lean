module

public import DartLean.Slop.RingTheorems.T_102287
public import DartLean.Slop.Radicals.MaximalLeftIdeals

/-! # Saturation at maximal left ideals

Saturations of `0` and of the Jacobson radical at a maximal left ideal, finite depth, reverse
prefixes and normalized counterexample sequences for `T_102288`.
-/

@[expose] public section

namespace DartLean.DistributiveTNilpotent

open DistributiveArmendariz DistributiveSemiNoetherian

abbrev MaxLeft (R : Type*) [Ring R] := {M : Ideal R // M.IsMaximal}

variable {R : Type*} [Ring R]

/-- The left saturation of zero at a maximal left ideal. -/
def zeroSat (hd : P_104.left R) (M : MaxLeft R) : Ideal R :=
  saturate (satData hd M.property) ⊥

/-- The left saturation of the Jacobson radical at a maximal left ideal. -/
def radicalSat (hd : P_104.left R) (M : MaxLeft R) : Ideal R :=
  saturate (satData hd M.property) (Ring.jacobson R)

theorem mem_zeroSat {hd : P_104.left R} {M : MaxLeft R} {x : R} :
    x ∈ zeroSat hd M ↔ ∃ s ∉ M.val, s * x = 0 := by
  change (∃ s ∉ M.val, s * x ∈ (⊥ : Ideal R)) ↔ _
  simp only [Submodule.mem_bot]

theorem mem_radicalSat {hd : P_104.left R} {M : MaxLeft R} {x : R} :
    x ∈ radicalSat hd M ↔ ∃ s ∉ M.val, s * x ∈ Ring.jacobson R :=
  Iff.rfl

instance (hd : P_104.left R) (M : MaxLeft R) : (zeroSat hd M).IsTwoSided :=
  DistributiveSemiNoetherian.saturate_isTwoSided _ _

instance (hd : P_104.left R) (M : MaxLeft R) : (radicalSat hd M).IsTwoSided :=
  DistributiveSemiNoetherian.saturate_isTwoSided _ _

/-- A maximal left ideal has finite depth if its zero saturation contains a radical power. -/
def FiniteDepth (hd : P_104.left R) (M : MaxLeft R) : Prop :=
  ∃ d : ℕ, Ring.jacobson R ^ d ≤ zeroSat hd M

/-- The product of the first `n + 1` entries of a sequence in reverse order. -/
def reversePrefix (a : ℕ → R) (n : ℕ) : R :=
  (List.ofFn (fun i : Fin (n + 1) => a i)).reverse.prod

@[simp]
theorem reversePrefix_zero (a : ℕ → R) : reversePrefix a 0 = a 0 := by
  simp [reversePrefix]

theorem reversePrefix_succ (a : ℕ → R) (n : ℕ) :
    reversePrefix a (n + 1) = a (n + 1) * reversePrefix a n := by
  unfold reversePrefix
  rw [List.ofFn_succ_last, List.reverse_append, List.reverse_singleton]
  simp

theorem reversePrefix_mem_pow {a : ℕ → R} (ha : ∀ n, a n ∈ Ring.jacobson R) (n : ℕ) :
    reversePrefix a n ∈ Ring.jacobson R ^ (n + 1) := by
  induction n with
  | zero => simpa only [reversePrefix_zero, Nat.zero_add, Submodule.pow_one] using ha 0
  | succ n ih =>
    rw [reversePrefix_succ, Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul (ha (n + 1)) ih

/-- A reverse-prefix counterexample together with detection furnished by a maximal left ideal. -/
structure NormalizedBadSequence (R : Type*) [Ring R] (hd : P_104.left R) where
  seq : ℕ → R
  mem_radical : ∀ n, seq n ∈ Ring.jacobson R
  prefix_ne_zero : ∀ n, reversePrefix seq n ≠ 0
  detectingMax : MaxLeft R
  prefix_notMem_zeroSat : ∀ n, reversePrefix seq n ∉ zeroSat hd detectingMax
  eq_zero_of_mem_zeroSat :
    ∀ x ∈ Ring.jacobson R, x ∈ zeroSat hd detectingMax → x = 0
  exists_radical_mul_ne_zero :
    ∀ x ∈ Ring.jacobson R, x ≠ 0 →
      ∃ j ∈ Ring.jacobson R, j * x ≠ 0

end DartLean.DistributiveTNilpotent
