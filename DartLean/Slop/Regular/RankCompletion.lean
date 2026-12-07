module

public import DartLean.Slop.Matrix.BlockDoublingLimit
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.UniformSpace.Real

@[expose] public section

/-!
# The rank-metric completion of `lim→ M_{n_v}(E)`

Generic infrastructure (used by DART's `RING_000161`, `DartLean/Slop/Rings/R_161/Def.lean`) for
von Neumann's construction of the continuous geometries `L^(∞)[𝔇]` and their coordinatizing
rings (J. von Neumann, *Examples of continuous geometries*, PNAS 22 (1936) 101–108, §§4–7).

Fix a division ring `E` and a sequence `k : ℕ → ℕ` of block multiplicities, and put
`n_v = k 0 * ⋯ * k (v-1)` (`nv`).  Then:

* `Idx k v` is an index type with `n_v` elements, built recursively as
  `Idx k 0 = PUnit`, `Idx k (v+1) = Idx k v × Fin (k v)`, so that the block-diagonal embedding
  `step k E v : M_{n_v}(E) →+* M_{n_{v+1}}(E)`, `A ↦ diag(A, …, A)` (`k v` copies), is literally
  `Matrix.blockDiagonalRingHom` (the block index is the second, *major*, coordinate — von Neumann's
  §4 eq. (2), `h = (p-1)m + i`).
* `rk A` is the rank of a matrix over the (noncommutative) division ring `E`, defined as the
  `E`-dimension of its **row space** `{x ᵥ* A}` — a *left* `E`-subspace of `E^n`.  It is
  subadditive, submultiplicative on both sides, `rk (diag(A,…,A)) = c * rk A`, and
  `rk A = 0 ↔ A = 0`.
* `Nlim k E` is the normalized rank `N(A) = rk A / n_v`, which is compatible with `step` and so
  well-defined on the direct limit `Lim k E = lim→ M_{n_v}(E)` (Mathlib's `DirectLimit`, which
  carries a `Ring` for noncommutative systems).  It is an `AddGroupNorm` (given all `k v > 0`), so
  `d(a, b) = N(a - b)` is a metric.  Only the `MetricSpace` is installed — **not** a
  `NormedAddCommGroup` (the ring is not a normed ring: `N(ab) ≤ min (N a) (N b)` but `N 1 = 1`).
* The ring operations are Lipschitz (`N(ab - a'b') ≤ N(a - a') + N(b - b')`), so `Lim k E` is a
  uniform additive group and a topological ring, and `RC k E = UniformSpace.Completion (Lim k E)`
  is a ring (`UniformSpace.Completion.ring`).  `NC k E : RC k E → ℝ` is the continuous extension
  of `N`; `NC 1 = 1` and `dist x y = NC (x - y)`.

The positivity of the `k v` is supplied as a `Fact (∀ v, 0 < k v)` instance.
-/

namespace DartLean
namespace RankCompletion

open Matrix

universe u

/-! ## Rank of a matrix over a division ring -/

section Rank

variable {E : Type u} [DivisionRing E]
variable {m n o : Type*} [Fintype m]

/-- The rank of a matrix over a division ring `E`: the `E`-dimension of its row space
`{x ᵥ* A | x}`, a left `E`-subspace of `n → E`. -/
noncomputable def rk (A : Matrix m n E) : ℕ :=
  Module.finrank E (LinearMap.range A.vecMulLinear)

theorem rk_add_le (A B : Matrix m n E) : rk (A + B) ≤ rk A + rk B := by
  unfold rk
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨x, rfl⟩
  simp only [vecMulLinear_apply, vecMul_add]
  exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩

theorem rk_neg (A : Matrix m n E) : rk (-A) = rk A := by
  unfold rk
  have : LinearMap.range (-A).vecMulLinear = LinearMap.range A.vecMulLinear := by
    ext y
    simp only [LinearMap.mem_range, vecMulLinear_apply, vecMul_neg]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨-x, by simp [neg_vecMul]⟩
    · rintro ⟨x, rfl⟩; exact ⟨-x, by simp [neg_vecMul]⟩
  rw [this]

@[simp] theorem rk_zero : rk (0 : Matrix m n E) = 0 := by
  unfold rk
  have : LinearMap.range (0 : Matrix m n E).vecMulLinear = ⊥ := by
    ext y; simp
  rw [this, finrank_bot]

theorem vecMulLinear_mul [Fintype n] (A : Matrix m n E) (B : Matrix n o E) :
    (A * B).vecMulLinear = B.vecMulLinear ∘ₗ A.vecMulLinear := by
  ext x : 1
  simp [vecMul_vecMul]

/-- `rk (A * B) ≤ rk A`. -/
theorem rk_mul_le_left [Fintype n] (A : Matrix m n E) (B : Matrix n o E) :
    rk (A * B) ≤ rk A := by
  unfold rk
  rw [vecMulLinear_mul, LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

/-- `rk (A * B) ≤ rk B`. -/
theorem rk_mul_le_right [Fintype n] (A : Matrix m n E) (B : Matrix n o E) :
    rk (A * B) ≤ rk B := by
  unfold rk
  rw [vecMulLinear_mul, LinearMap.range_comp]
  exact Submodule.finrank_mono LinearMap.map_le_range

theorem rk_eq_zero_iff (A : Matrix m n E) : rk A = 0 ↔ A = 0 := by
  classical
  constructor
  · intro h
    have h' : LinearMap.range A.vecMulLinear = ⊥ := Submodule.finrank_eq_zero.mp h
    refine ext_of_single_vecMul fun i ↦ ?_
    have : Pi.single i 1 ᵥ* A ∈ LinearMap.range A.vecMulLinear := ⟨_, rfl⟩
    rw [h', Submodule.mem_bot] at this
    rw [this]; simp
  · rintro rfl; exact rk_zero

@[simp] theorem rk_one [DecidableEq m] : rk (1 : Matrix m m E) = Fintype.card m := by
  unfold rk
  have : LinearMap.range (1 : Matrix m m E).vecMulLinear = ⊤ := by
    ext y; simp only [LinearMap.mem_range, vecMulLinear_apply, vecMul_one, exists_eq,
      Submodule.mem_top]
  rw [this, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- Reindexing `m × Fin c → E` as `Fin c → m → E`. -/
def blockEquiv (m : Type*) (c : ℕ) : (m × Fin c → E) ≃ₗ[E] (Fin c → m → E) where
  toFun x j i := x (i, j)
  invFun y p := y p.2 p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Submodule.pi univ (fun _ ↦ p) ≃ₗ (ι → p)`. -/
def piConstEquiv {V : Type*} [AddCommGroup V] [Module E V] (p : Submodule E V) (ι : Type*) :
    Submodule.pi (Set.univ : Set ι) (fun _ ↦ p) ≃ₗ[E] (ι → p) where
  toFun x i := ⟨x.val i, x.property i trivial⟩
  invFun y := ⟨fun i ↦ (y i).val, fun i _ ↦ (y i).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `rk (diag(A, …, A)) = c * rk A` (`c` copies). -/
theorem rk_blockDiagonal_const (A : Matrix m n E) (c : ℕ) :
    rk (blockDiagonal (fun _ : Fin c ↦ A)) = c * rk A := by
  unfold rk
  have hcomp : (blockDiagonal (fun _ : Fin c ↦ A)).vecMulLinear =
      (blockEquiv n c).symm.toLinearMap ∘ₗ (A.vecMulLinear.compLeft (Fin c)) ∘ₗ
        (blockEquiv m c).toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    funext p
    simp only [vecMulLinear_apply, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply]
    change (x ᵥ* blockDiagonal fun _ ↦ A) p = ((fun i ↦ x (i, p.2)) ᵥ* A) p.1
    simp only [vecMul, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single p.2]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [blockDiagonal_apply_eq]
    · intro b _ hb
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [blockDiagonal_apply_ne _ _ _ hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
    (LinearEquiv.range _), LinearEquiv.finrank_map_eq, LinearMap.range_compLeft,
    (piConstEquiv _ _).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Rank

/-! ## The matrix tower -/

section Tower

variable (k : ℕ → ℕ)

/-- Index type of the `v`-th matrix ring: `Idx k 0 = PUnit`, `Idx k (v+1) = Idx k v × Fin (k v)`.
Spelled with `Nat.rec` so that `Idx k (v+1)` reduces to `Idx k v × Fin (k v)` definitionally. -/
@[reducible] def Idx (v : ℕ) : Type :=
  Nat.rec (motive := fun _ ↦ Type) PUnit (fun w J ↦ J × Fin (k w)) v

theorem Idx_zero : Idx k 0 = PUnit := rfl
theorem Idx_succ (v : ℕ) : Idx k (v + 1) = (Idx k v × Fin (k v)) := rfl

instance instDecEqIdx : ∀ v, DecidableEq (Idx k v)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | v + 1 => letI := instDecEqIdx v; inferInstanceAs (DecidableEq (Idx k v × Fin (k v)))

instance instFintypeIdx : ∀ v, Fintype (Idx k v)
  | 0 => inferInstanceAs (Fintype PUnit)
  | v + 1 => letI := instFintypeIdx v; inferInstanceAs (Fintype (Idx k v × Fin (k v)))

/-- `n_v = k 0 * ⋯ * k (v-1)`, von Neumann's `n_v = k_1 ⋯ k_v` (§5, p. 102) with his
`k_{i+1}` our `k i`. -/
def nv (v : ℕ) : ℕ := ∏ i ∈ Finset.range v, k i

theorem nv_succ (v : ℕ) : nv k (v + 1) = nv k v * k v := Finset.prod_range_succ _ _

theorem card_Idx : ∀ v, Fintype.card (Idx k v) = nv k v
  | 0 => rfl
  | v + 1 => by
      have h : Fintype.card (Idx k (v + 1)) = Fintype.card (Idx k v) * Fintype.card (Fin (k v)) :=
        Fintype.card_prod _ _
      rw [h, card_Idx v, Fintype.card_fin, nv_succ]

theorem nv_pos [hk : Fact (∀ v, 0 < k v)] (v : ℕ) : 0 < nv k v :=
  Finset.prod_pos fun i _ ↦ hk.out i

instance instNonemptyIdx [Fact (∀ v, 0 < k v)] (v : ℕ) : Nonempty (Idx k v) :=
  Fintype.card_pos_iff.mp ((card_Idx k v).symm ▸ nv_pos k v)

variable (E : Type u) [DivisionRing E]

/-- `M_{n_v}(E)`. -/
abbrev Mat (v : ℕ) : Type u := Matrix (Idx k v) (Idx k v) E

/-- The block-diagonal embedding `A ↦ diag(A, …, A)` (`k v` copies),
`M_{n_v}(E) →+* M_{n_{v+1}}(E)`: von Neumann's §4 eq. (2) on coefficient matrices. -/
def step (v : ℕ) : Mat k E v →+* Mat k E (v + 1) :=
  (Matrix.blockDiagonalRingHom (Idx k v) (Fin (k v)) E).comp
    (RingHom.pi fun _ ↦ RingHom.id (Mat k E v))

theorem step_eq (v : ℕ) (A : Mat k E v) : step k E v A = blockDiagonal (fun _ ↦ A) := rfl

theorem step_apply (v : ℕ) (A : Mat k E v) (x y : Idx k (v + 1)) :
    step k E v A x y = if x.2 = y.2 then A x.1 y.1 else 0 := rfl

theorem step_injective [hk : Fact (∀ v, 0 < k v)] (v : ℕ) : Function.Injective (step k E v) := by
  intro A B h
  funext i j
  have h2 := congrFun (congrFun h ((i, ⟨0, hk.out v⟩) : Idx k (v + 1)))
    ((j, ⟨0, hk.out v⟩) : Idx k (v + 1))
  rw [step_apply, step_apply] at h2
  simpa using h2

theorem rk_step (v : ℕ) (A : Mat k E v) : rk (step k E v A) = k v * rk A := by
  rw [step_eq, rk_blockDiagonal_const]

/-- The `v → w` structure map of the tower. -/
abbrev trans (v w : ℕ) (h : v ≤ w) : Mat k E v →+* Mat k E w := BlockDoubling.tower (step k E) v w h

instance : DirectedSystem (Mat k E) (fun i j h ↦ trans k E i j h) :=
  BlockDoubling.towerDirectedSystem (step k E)

theorem trans_injective [Fact (∀ v, 0 < k v)] (v w : ℕ) (h : v ≤ w) :
    Function.Injective (trans k E v w h) :=
  BlockDoubling.tower_injective (step k E) (step_injective k E) v w h

/-- `lim→ M_{n_v}(E)` along the block-diagonal embeddings. -/
abbrev Lim : Type u := DirectLimit (Mat k E) (fun i j h ↦ trans k E i j h)

/-- The canonical map `M_{n_v}(E) →+* lim→ M_{n_v}(E)`. -/
def ιL (v : ℕ) : Mat k E v →+* Lim k E where
  toFun x := ⟦⟨v, x⟩⟧
  map_one' := (DirectLimit.one_def v).symm
  map_mul' x y := (DirectLimit.mul_def v x y).symm
  map_zero' := (DirectLimit.zero_def v).symm
  map_add' x y := (DirectLimit.add_def v x y).symm

theorem ιL_apply (v : ℕ) (x : Mat k E v) : ιL k E v x = ⟦⟨v, x⟩⟧ := rfl

theorem ιL_injective [Fact (∀ v, 0 < k v)] (v : ℕ) : Function.Injective (ιL k E v) :=
  DirectLimit.mk_injective _ (trans_injective k E) v

theorem ιL_trans (v w : ℕ) (h : v ≤ w) (x : Mat k E v) : ιL k E w (trans k E v w h x) = ιL k E v x :=
  DirectLimit.mk_apply _ _ _ _

theorem exists_ιL (z : Lim k E) : ∃ v x, z = ιL k E v x := by
  obtain ⟨v, x, hx⟩ := DirectLimit.exists_eq_mk (f := fun i j h ↦ trans k E i j h) z
  exact ⟨v, x, hx⟩

theorem exists_ιL₂ (z w : Lim k E) : ∃ v A B, z = ιL k E v A ∧ w = ιL k E v B := by
  obtain ⟨v, A, B, hA, hB⟩ := DirectLimit.exists_eq_mk₂ (f := fun i j h ↦ trans k E i j h) z w
  exact ⟨v, A, B, hA, hB⟩

instance [Fact (∀ v, 0 < k v)] : Nontrivial (Lim k E) := inferInstance

end Tower

/-! ## The normalized rank on the direct limit -/

section Norm

variable (k : ℕ → ℕ) (E : Type u) [DivisionRing E]

/-- The normalized rank `N(A) = rk A / n_v` on `M_{n_v}(E)`. -/
noncomputable def Nm (v : ℕ) (A : Mat k E v) : ℝ := (rk A : ℝ) / nv k v

theorem Nm_nonneg (v : ℕ) (A : Mat k E v) : 0 ≤ Nm k E v A := by unfold Nm; positivity

theorem Nm_add_le (v : ℕ) (A B : Mat k E v) : Nm k E v (A + B) ≤ Nm k E v A + Nm k E v B := by
  unfold Nm
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast rk_add_le A B) (Nat.cast_nonneg _)

theorem Nm_mul_le_left (v : ℕ) (A B : Mat k E v) : Nm k E v (A * B) ≤ Nm k E v A := by
  unfold Nm; gcongr; exact_mod_cast rk_mul_le_left A B

theorem Nm_mul_le_right (v : ℕ) (A B : Mat k E v) : Nm k E v (A * B) ≤ Nm k E v B := by
  unfold Nm; gcongr; exact_mod_cast rk_mul_le_right A B

variable [Fact (∀ v, 0 < k v)]

theorem Nm_step (v : ℕ) (A : Mat k E v) : Nm k E (v + 1) (step k E v A) = Nm k E v A := by
  have hk : (k v : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : ∀ v, 0 < k v) v |>.ne'
  unfold Nm
  rw [rk_step, nv_succ]
  push_cast
  rw [mul_comm (nv k v : ℝ), mul_div_mul_left _ _ hk]

theorem Nm_trans (v w : ℕ) (h : v ≤ w) (A : Mat k E v) :
    Nm k E v A = Nm k E w (trans k E v w h A) := by
  induction w, h using Nat.le_induction with
  | base => simp
  | succ w hw ih =>
      rw [show trans k E v (w + 1) (hw.trans w.le_succ) = (step k E w).comp (trans k E v w hw)
        from BlockDoubling.tower_succ (step k E) v w hw _, RingHom.comp_apply, Nm_step, ih]

/-- The normalized rank `N` on `lim→ M_{n_v}(E)`. -/
noncomputable def Nlim : Lim k E → ℝ :=
  DirectLimit.lift _ (fun v A ↦ Nm k E v A) (fun v w h A ↦ Nm_trans k E v w h A)

@[simp] theorem Nlim_ιL (v : ℕ) (A : Mat k E v) : Nlim k E (ιL k E v A) = Nm k E v A := rfl

theorem Nm_eq_zero_iff (v : ℕ) (A : Mat k E v) : Nm k E v A = 0 ↔ A = 0 := by
  have hn : (nv k v : ℝ) ≠ 0 := by exact_mod_cast (nv_pos k v).ne'
  unfold Nm
  rw [div_eq_zero_iff, or_iff_left hn, Nat.cast_eq_zero, rk_eq_zero_iff]

theorem Nlim_nonneg (a : Lim k E) : 0 ≤ Nlim k E a := by
  obtain ⟨v, A, rfl⟩ := exists_ιL k E a
  exact Nm_nonneg k E v A

theorem Nlim_add_le (a b : Lim k E) : Nlim k E (a + b) ≤ Nlim k E a + Nlim k E b := by
  obtain ⟨v, A, B, rfl, rfl⟩ := exists_ιL₂ k E a b
  rw [← map_add, Nlim_ιL, Nlim_ιL, Nlim_ιL]
  exact Nm_add_le k E v A B

theorem Nlim_mul_le_left (a b : Lim k E) : Nlim k E (a * b) ≤ Nlim k E a := by
  obtain ⟨v, A, B, rfl, rfl⟩ := exists_ιL₂ k E a b
  rw [← map_mul, Nlim_ιL, Nlim_ιL]
  exact Nm_mul_le_left k E v A B

theorem Nlim_mul_le_right (a b : Lim k E) : Nlim k E (a * b) ≤ Nlim k E b := by
  obtain ⟨v, A, B, rfl, rfl⟩ := exists_ιL₂ k E a b
  rw [← map_mul, Nlim_ιL, Nlim_ιL]
  exact Nm_mul_le_right k E v A B

theorem Nlim_neg (a : Lim k E) : Nlim k E (-a) = Nlim k E a := by
  obtain ⟨v, A, rfl⟩ := exists_ιL k E a
  rw [← map_neg, Nlim_ιL, Nlim_ιL]
  unfold Nm
  rw [rk_neg]

@[simp] theorem Nlim_zero : Nlim k E 0 = 0 := by
  rw [← map_zero (ιL k E 0), Nlim_ιL, (Nm_eq_zero_iff k E 0 0).mpr rfl]

@[simp] theorem Nlim_one : Nlim k E 1 = 1 := by
  rw [← map_one (ιL k E 0), Nlim_ιL]
  unfold Nm
  rw [rk_one, card_Idx]
  have : (nv k 0 : ℝ) ≠ 0 := by exact_mod_cast (nv_pos k 0).ne'
  exact div_self this

theorem Nlim_eq_zero_iff (a : Lim k E) : Nlim k E a = 0 ↔ a = 0 := by
  obtain ⟨v, A, rfl⟩ := exists_ιL k E a
  rw [Nlim_ιL, Nm_eq_zero_iff, ← map_zero (ιL k E v), (ιL_injective k E v).eq_iff]

/-- The normalized rank as an additive group norm on `lim→ M_{n_v}(E)`. -/
noncomputable def rankNorm : AddGroupNorm (Lim k E) where
  toFun := Nlim k E
  map_zero' := Nlim_zero k E
  add_le' := Nlim_add_le k E
  neg' := Nlim_neg k E
  eq_zero_of_map_eq_zero' a := (Nlim_eq_zero_iff k E a).mp

/-- The rank metric `d(a, b) = N(a - b)` on `lim→ M_{n_v}(E)`.  Deliberately only the metric is
installed as an instance, not a `NormedAddCommGroup`. -/
noncomputable instance instMetricSpace : MetricSpace (Lim k E) :=
  (rankNorm k E).toNormedAddCommGroup.toMetricSpace

theorem dist_eq (a b : Lim k E) : dist a b = Nlim k E (a - b) := by
  let := (rankNorm k E).toNormedAddCommGroup
  exact dist_eq_norm a b

theorem dist_mul_le (a b a' b' : Lim k E) :
    dist (a * b) (a' * b') ≤ dist a a' + dist b b' := by
  rw [dist_eq, dist_eq, dist_eq]
  have : a * b - a' * b' = (a - a') * b + a' * (b - b') := by rw [sub_mul, mul_sub]; abel
  rw [this]
  exact (Nlim_add_le k E _ _).trans
    (add_le_add (Nlim_mul_le_left k E _ _) (Nlim_mul_le_right k E _ _))

theorem dist_sub_le (a b a' b' : Lim k E) :
    dist (a - b) (a' - b') ≤ dist a a' + dist b b' := by
  rw [dist_eq, dist_eq, dist_eq]
  have : a - b - (a' - b') = (a - a') + -(b - b') := by abel
  rw [this]
  refine (Nlim_add_le k E _ _).trans ?_
  rw [Nlim_neg]

/-- A binary operation with `d(f p, f q) ≤ d(p₁, q₁) + d(p₂, q₂)` is `2`-Lipschitz. -/
theorem lipschitz_of_dist_le {f : Lim k E × Lim k E → Lim k E}
    (hf : ∀ p q : Lim k E × Lim k E, dist (f p) (f q) ≤ dist p.1 q.1 + dist p.2 q.2) :
    LipschitzWith 2 f := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ (hf p q).trans ?_
  rw [Prod.dist_eq]
  push_cast
  linarith [le_max_left (dist p.1 q.1) (dist p.2 q.2),
    le_max_right (dist p.1 q.1) (dist p.2 q.2)]

instance instIsUniformAddGroup : IsUniformAddGroup (Lim k E) :=
  ⟨(lipschitz_of_dist_le k E (fun p q ↦ dist_sub_le k E p.1 p.2 q.1 q.2)).uniformContinuous⟩

instance instIsTopologicalRing : IsTopologicalRing (Lim k E) where
  continuous_mul :=
    (lipschitz_of_dist_le k E (fun p q ↦ dist_mul_le k E p.1 p.2 q.1 q.2)).continuous

theorem Nlim_lipschitz : LipschitzWith 1 (Nlim k E) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq, abs_sub_le_iff]
  constructor
  · have := Nlim_add_le k E (a - b) b
    rw [sub_add_cancel] at this
    linarith
  · have := Nlim_add_le k E (b - a) a
    rw [sub_add_cancel, ← neg_sub, Nlim_neg] at this
    linarith

/-! ## The completion -/

/-- **The rank-metric completion** of `lim→ M_{n_v}(E)`. -/
abbrev RC : Type u := UniformSpace.Completion (Lim k E)

/-- The canonical map `M_{n_v}(E) →+* RC k E`. -/
noncomputable def ι (v : ℕ) : Mat k E v →+* RC k E :=
  UniformSpace.Completion.coeRingHom.comp (ιL k E v)

theorem ι_apply (v : ℕ) (A : Mat k E v) : ι k E v A = ((ιL k E v A : Lim k E) : RC k E) := rfl

theorem ι_injective (v : ℕ) : Function.Injective (ι k E v) :=
  (UniformSpace.Completion.coe_injective _).comp (ιL_injective k E v)

theorem ι_trans (v w : ℕ) (h : v ≤ w) (x : Mat k E v) :
    ι k E w (trans k E v w h x) = ι k E v x := by
  rw [ι_apply, ι_apply, ιL_trans]

instance : Nontrivial (RC k E) := (UniformSpace.Completion.coe_injective _).nontrivial

/-- The normalized rank on the completion: the continuous extension of `N`. -/
noncomputable def NC : RC k E → ℝ := UniformSpace.Completion.extension (Nlim k E)

theorem continuous_NC : Continuous (NC k E) := UniformSpace.Completion.continuous_extension

@[simp] theorem NC_coe (a : Lim k E) : NC k E a = Nlim k E a :=
  UniformSpace.Completion.extension_coe (Nlim_lipschitz k E).uniformContinuous a

theorem NC_ι (v : ℕ) (A : Mat k E v) : NC k E (ι k E v A) = (rk A : ℝ) / nv k v := by
  rw [ι_apply, NC_coe, Nlim_ιL]; rfl

@[simp] theorem NC_one : NC k E 1 = 1 := by
  rw [← UniformSpace.Completion.coe_one, NC_coe, Nlim_one]

/-- The completed metric is still `d(x, y) = N(x - y)`. -/
theorem dist_eq_NC (x y : RC k E) : dist x y = NC k E (x - y) := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp =>
      exact isClosed_eq continuous_dist
        ((continuous_NC k E).comp (continuous_fst.sub continuous_snd))
  | ih a b =>
      rw [UniformSpace.Completion.dist_eq, ← UniformSpace.Completion.coe_sub, NC_coe, dist_eq]

end Norm

end RankCompletion
end DartLean
