module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.Ring.Pi
public import DartLean.Attributes
public import Mathlib.Algebra.Ring.Subring.Defs

@[expose] public section

namespace DartLean

/-! # DART `RING_000221`: periodic sequences over `ℤ`

DART's description: *"`R` is the subring of `∏_{i=1}^∞ ℤ` consisting of elements such that
there exists a positive integer `n` such that `a_{n+i} = a_i` for all nonnegative integers `i`."*

We index from `0` (`ℕ → ℤ`); the shift of index is immaterial.  A sequence is periodic with
period `n > 0` iff `Function.Periodic a n`.

### DART's recorded data

`is_commutative: true`, `krull_dim: (unknown)`; six subsets, all engine-derived (Jacobson radical,
nilpotents, both singular ideals, both socles: all `{0}`).

### Level API

`R_221.level n` is the subring of `n`-periodic sequences; for `0 < n` it is isomorphic to
`Fin n → ℤ` by restriction (`R_221.levelEquiv`).  Every element of `R_221` lies in some level and
`level n ≤ level (k * n)`, so any finitely many elements lie in a common level ≅ `ℤⁿ`.
-/

namespace R_221

/-- The `n`-periodic integer sequences, as a subring of `ℕ → ℤ`. -/
def level (n : ℕ) : Subring (ℕ → ℤ) where
  carrier := {a | Function.Periodic a n}
  mul_mem' ha hb := ha.mul hb
  one_mem' := fun _ ↦ rfl
  add_mem' ha hb := ha.add hb
  zero_mem' := fun _ ↦ rfl
  neg_mem' ha i := congrArg Neg.neg (ha i)

theorem mem_level {n : ℕ} {a : ℕ → ℤ} : a ∈ level n ↔ Function.Periodic a n := Iff.rfl

theorem level_le_mul (n k : ℕ) : level n ≤ level (k * n) := fun _ ha ↦ ha.nat_mul k

theorem level_le_of_dvd {n m : ℕ} (h : n ∣ m) : level n ≤ level m := by
  obtain ⟨k, rfl⟩ := h; rw [mul_comm]; exact level_le_mul n k

/-- The periodic sequences: the union of the levels `n > 0`. -/
def subring : Subring (ℕ → ℤ) where
  carrier := {a | ∃ n, 0 < n ∧ Function.Periodic a n}
  mul_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    exact ⟨m * n, Nat.mul_pos hm hn, (ha.nat_mul m).mul (by rw [mul_comm]; exact hb.nat_mul n)⟩
  one_mem' := ⟨1, one_pos, fun _ ↦ rfl⟩
  add_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    exact ⟨m * n, Nat.mul_pos hm hn, (ha.nat_mul m).add (by rw [mul_comm]; exact hb.nat_mul n)⟩
  zero_mem' := ⟨1, one_pos, fun _ ↦ rfl⟩
  neg_mem' := by
    rintro a ⟨n, hn, ha⟩
    exact ⟨n, hn, fun i ↦ congrArg Neg.neg (ha i)⟩

theorem mem_subring {a : ℕ → ℤ} : a ∈ subring ↔ ∃ n, 0 < n ∧ Function.Periodic a n := Iff.rfl

theorem level_le_subring {n : ℕ} (hn : 0 < n) : level n ≤ subring := fun _ ha ↦ ⟨n, hn, ha⟩

/-- Any two periodic sequences share a positive period. -/
theorem exists_common_level {a b : ℕ → ℤ} (ha : a ∈ subring) (hb : b ∈ subring) :
    ∃ n, 0 < n ∧ a ∈ level n ∧ b ∈ level n := by
  obtain ⟨n, hn, ha⟩ := ha; obtain ⟨m, hm, hb⟩ := hb
  exact ⟨m * n, Nat.mul_pos hm hn, ha.nat_mul m, by rw [mul_comm]; exact hb.nat_mul n⟩

/-- An `n`-periodic sequence is determined by its values on `[0, n)`. -/
theorem level_apply_mod {n : ℕ} {a : ℕ → ℤ} (ha : a ∈ level n) (i : ℕ) : a (i % n) = a i := by
  conv_rhs => rw [← Nat.mod_add_div i n]
  induction i / n with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← add_assoc, ha]; exact ih

/-- For `0 < n`, restriction to `[0, n)` identifies `level n` with `ℤⁿ`. -/
def levelEquiv (n : ℕ) [NeZero n] : level n ≃+* (Fin n → ℤ) where
  toFun a i := (a : ℕ → ℤ) i
  invFun b := ⟨fun i ↦ b ⟨i % n, Nat.mod_lt _ (Nat.pos_of_neZero n)⟩, fun i ↦ by
    simp [Nat.add_mod_right]⟩
  left_inv a := Subtype.ext <| funext fun i ↦ level_apply_mod a.property i
  right_inv b := funext fun i ↦ by simp [Nat.mod_eq_of_lt i.isLt]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem levelEquiv_apply (n : ℕ) [NeZero n] (a : level n) (i : Fin n) :
    levelEquiv n a i = (a : ℕ → ℤ) i := rfl

end R_221

/-- DART `RING_000221`: periodic integer sequences. -/
@[implicit_reducible]
def R_221 := ↥R_221.subring

instance : CommRing R_221 := inferInstanceAs (CommRing ↥R_221.subring)

instance : Nontrivial R_221 := inferInstanceAs (Nontrivial ↥R_221.subring)

theorem R_221_isCommutative : ∀ x y : R_221, x * y = y * x := mul_comm

/-- `R_221` is countable: it is the countable union of the levels `level (n+1) ≅ ℤⁿ⁺¹`. -/
instance : Countable R_221 := by
  have : ∀ n : ℕ, Countable (R_221.level (n + 1)) := fun n ↦
    (R_221.levelEquiv (n + 1)).toEquiv.injective.countable
  have hU : (R_221.subring : Set (ℕ → ℤ)) = ⋃ n : ℕ, (R_221.level (n + 1) : Set (ℕ → ℤ)) := by
    ext a; simp only [SetLike.mem_coe, Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn, ha⟩; exact ⟨n - 1, by rwa [Nat.sub_add_cancel hn]⟩
    · rintro ⟨n, ha⟩; exact ⟨n + 1, n.succ_pos, ha⟩
  have : Countable (⋃ n : ℕ, (R_221.level (n + 1) : Set (ℕ → ℤ))) := Set.countable_iUnion
    (fun n ↦ Set.to_countable _) |>.to_subtype
  change Countable (R_221.subring : Set (ℕ → ℤ))
  rw [hU]; infer_instance

attribute [dart_ring] R_221

end DartLean
