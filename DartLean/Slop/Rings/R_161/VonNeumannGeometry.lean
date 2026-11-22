module

public import DartLean.Slop.Regular.RankCompletion
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

/-!
# Von Neumann's continuous geometry `L^(∞)[𝔇]`

A literal formalization of the construction in J. von Neumann, *Examples of continuous
geometries*, Proc. Nat. Acad. Sci. USA **22** (1936) 101–108, §§2–7.  This is the lattice
`L^(∞)[𝔇]` named in DaRT's description of `RING_000161` (the ring is
`DartLean/Slop/Rings/R_161/Def.lean`; the statement relating the two is in
`DartLean/Slop/Rings/R_161/Lattice.lean`).

Throughout, `D` is a division ring (von Neumann's `𝔇`) and `k : ℕ → ℕ` the sequence of block
multiplicities; von Neumann's `k_{i+1}` is our `k i`, `n_v = k 0 ⋯ k (v-1)` is
`RankCompletion.nv k v`, and `RankCompletion.Idx k v` is an index type with `n_v` elements,
`Idx k (v+1) = Idx k v × Fin (k v)` (the second coordinate is the *block*).

* **§2 (p. 101)** `L_n[𝔇]`: the subspaces of the projective space of left-ratios `[ξ₁ : ⋯ : ξₙ]`
  cut out by equations `Σⱼ ξⱼ αᵢⱼ = 0`.  These solution sets are exactly the **left**
  `𝔇`-subspaces of the row space `𝔇ⁿ` (closed under `ξ ↦ ρξ`), so
  `L k D v := Submodule D (Idx k v → D)` with Mathlib's default (left-multiplication) module
  structure.  Von Neumann's `a + b` / `a · b` are `⊔` / `⊓`; his numerical dimension
  `D(a) = (n − r(a))/n` is `finrank D a / n_v` (`dimL`).
* **§3 (pp. 101–102)** the dimensional distance `δ(a,b) = D(a+b) − D(a·b)`, a metric with the
  Lipschitz conditions (iv) `δ(a+b, c+d) ≤ δ(a,c) + δ(b,d)` and (v) the same for `·`.  We prove
  these once for any lattice carrying a monotone *modular valuation*
  (`f(a⊔b) + f(a⊓b) = f a + f b`, `IsModularValuation`): `vdist_triangle`,
  `vdist_sup_sup_le`, `vdist_inf_inf_le`.
* **§4 (p. 102) eq. (1)** `a ↦ a*`: `a*` is the set of points each of whose `k` blocks lies in
  `a` (`star`); eq. (2): its coefficient matrix is block-diagonal, i.e. the row space of
  `RankCompletion.step A = diag(A,…,A)` is `(row space of A)*` (`rowSpace_step`); `a ↦ a*`
  preserves `≤, +, ·` (`starHom`, a `BoundedLatticeHom`), and `r(a*) = k r(a)`, i.e.
  `finrank (a*) = k · finrank a` (`finrank_star`), so `D(a*) = D(a)` (`dimL_star`).
* **§5 (pp. 102–103)** `L^(ω)[𝔇]`: the union of the `L^(v) = L_{n_v}[𝔇]` along `a ↦ a*`; here
  the direct limit `Lω k D` (Mathlib's `DirectLimit` along `transL`, the composites of `star`),
  with `⊔`, `⊓`, `⊥`, `⊤` and `D` (`dimω`) induced levelwise; `δ` is a metric on it
  (`instMetricSpace`, `dist_eq`) and `⊔`, `⊓` are uniformly continuous.
* **§6 (pp. 103–104)** `L^(∞)[𝔇]`: the metric (Cantor) completion of `L^(ω)`, with `+`, `·`, `D`
  extended by continuity (eq. (7)).  Here `vNGeometry k D := UniformSpace.Completion (Lω k D)`,
  `⊔`, `⊓` are `Completion.map₂`, and `D` is `dimC` (`dist_eq_dimC`).  "The algebraic properties
  of `+, ·` are those which characterize a modular lattice" (p. 104): `vNGeometry k D` is a
  `Lattice` (order `a ≤ b ↔ a ⊔ b = b`, as von Neumann defines it on p. 104), a `BoundedOrder`,
  and an `IsModularLattice`.
* **§7 (pp. 104–105)** (continuous-geometry axioms, Case `∞`) is **not** formalized.

The positivity `∀ v, 0 < k v` (von Neumann has `k_i ≥ 2`) is a `Fact` instance, as in
`RankCompletion`.
-/

namespace DartLean
namespace R_161

open RankCompletion Module
open scoped Matrix

universe u

/-! ## Metric lattices from a modular valuation (von Neumann §3) -/

section Valuation

variable {α : Type*} [Lattice α] (f : α → ℝ)

/-- The dimensional distance `δ(a,b) = f(a ⊔ b) − f(a ⊓ b)` (von Neumann §3, p. 101). -/
noncomputable def vdist (a b : α) : ℝ := f (a ⊔ b) - f (a ⊓ b)

/-- A monotone modular valuation on a lattice: `f` monotone with
`f(a ⊔ b) + f(a ⊓ b) = f a + f b`. -/
structure IsModularValuation : Prop where
  mono : Monotone f
  modular : ∀ a b, f (a ⊔ b) + f (a ⊓ b) = f a + f b

variable {f}

theorem vdist_comm (a b : α) : vdist f a b = vdist f b a := by
  simp only [vdist, sup_comm, inf_comm]

@[simp] theorem vdist_self (a : α) : vdist f a a = 0 := by simp [vdist]

variable (hf : IsModularValuation f)
include hf

theorem vdist_nonneg (a b : α) : 0 ≤ vdist f a b :=
  sub_nonneg.mpr (hf.mono (inf_le_left.trans le_sup_left))

/-- Von Neumann §3 (iii): the triangle inequality. -/
theorem vdist_triangle (a b c : α) : vdist f a c ≤ vdist f a b + vdist f b c := by
  unfold vdist
  have h1 := hf.modular (a ⊔ b) (b ⊔ c)
  have h2 := hf.modular (a ⊓ b) (b ⊓ c)
  have h3 : f (a ⊔ c) ≤ f (a ⊔ b ⊔ (b ⊔ c)) :=
    hf.mono (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : f b ≤ f ((a ⊔ b) ⊓ (b ⊔ c)) := hf.mono (le_inf le_sup_right le_sup_left)
  have h5 : f (a ⊓ b ⊔ b ⊓ c) ≤ f b := hf.mono (sup_le inf_le_right inf_le_left)
  have h6 : f (a ⊓ b ⊓ (b ⊓ c)) ≤ f (a ⊓ c) :=
    hf.mono (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
  linarith

theorem vdist_sup_le (a b c : α) : vdist f (a ⊔ c) (b ⊔ c) ≤ vdist f a b := by
  unfold vdist
  have e1 : a ⊔ c ⊔ (b ⊔ c) = (a ⊔ b) ⊔ c := by
    rw [sup_sup_sup_comm, sup_idem]
  have h1 := hf.modular (a ⊔ b) c
  have h2 := hf.modular a c
  have h3 := hf.modular b c
  have h4 := hf.modular (a ⊔ c) (b ⊔ c)
  have h5 := hf.modular a b
  have h6 : f (a ⊓ c) ≤ f ((a ⊔ b) ⊓ c) := hf.mono (inf_le_inf_right _ le_sup_left)
  have h7 : f (b ⊓ c) ≤ f ((a ⊔ b) ⊓ c) := hf.mono (inf_le_inf_right _ le_sup_right)
  rw [e1] at h4 ⊢
  linarith

theorem vdist_inf_le (a b c : α) : vdist f (a ⊓ c) (b ⊓ c) ≤ vdist f a b := by
  unfold vdist
  have e1 : a ⊓ c ⊓ (b ⊓ c) = (a ⊓ b) ⊓ c := by
    rw [inf_inf_inf_comm, inf_idem]
  have h1 := hf.modular (a ⊓ b) c
  have h2 := hf.modular a c
  have h3 := hf.modular b c
  have h4 := hf.modular (a ⊓ c) (b ⊓ c)
  have h5 := hf.modular a b
  have h6 : f (a ⊓ b ⊔ c) ≤ f (a ⊔ c) := hf.mono (sup_le_sup_right inf_le_left _)
  have h7 : f (a ⊓ b ⊔ c) ≤ f (b ⊔ c) := hf.mono (sup_le_sup_right inf_le_right _)
  rw [e1] at h4 ⊢
  linarith

/-- Von Neumann §3 (iv): `δ(a+b, c+d) ≤ δ(a,c) + δ(b,d)`. -/
theorem vdist_sup_sup_le (a b c d : α) : vdist f (a ⊔ b) (c ⊔ d) ≤ vdist f a c + vdist f b d := by
  have h1 := vdist_sup_le hf a c b
  have h2 := vdist_sup_le hf b d c
  rw [sup_comm b c, sup_comm d c] at h2
  exact (vdist_triangle hf _ (c ⊔ b) _).trans (add_le_add h1 h2)

/-- Von Neumann §3 (v): `δ(a·b, c·d) ≤ δ(a,c) + δ(b,d)`. -/
theorem vdist_inf_inf_le (a b c d : α) : vdist f (a ⊓ b) (c ⊓ d) ≤ vdist f a c + vdist f b d := by
  have h1 := vdist_inf_le hf a c b
  have h2 := vdist_inf_le hf b d c
  rw [inf_comm b c, inf_comm d c] at h2
  exact (vdist_triangle hf _ (c ⊓ b) _).trans (add_le_add h1 h2)

theorem abs_sub_le_vdist (a b : α) : |f a - f b| ≤ vdist f a b := by
  unfold vdist
  have h1 : f a ≤ f (a ⊔ b) := hf.mono le_sup_left
  have h2 : f b ≤ f (a ⊔ b) := hf.mono le_sup_right
  have h3 : f (a ⊓ b) ≤ f a := hf.mono inf_le_left
  have h4 : f (a ⊓ b) ≤ f b := hf.mono inf_le_right
  rw [abs_sub_le_iff]; constructor <;> linarith

omit hf in
theorem eq_of_vdist_eq_zero (hs : StrictMono f) {a b : α} (h : vdist f a b = 0) : a = b := by
  have hle : a ⊓ b ≤ a ⊔ b := inf_le_left.trans le_sup_left
  have heq : a ⊓ b = a ⊔ b := by
    by_contra hne
    have := hs (lt_of_le_of_ne hle hne)
    unfold vdist at h
    linarith
  exact le_antisymm (le_sup_left.trans (heq ▸ inf_le_right))
    (le_sup_right.trans (heq ▸ inf_le_left))

/-- The metric space structure `dist = δ` given by a strictly monotone modular valuation. -/
@[implicit_reducible]
noncomputable def toMetricSpace (hs : StrictMono f) : MetricSpace α where
  dist := vdist f
  dist_self := vdist_self
  dist_comm := vdist_comm
  dist_triangle := vdist_triangle hf
  eq_of_dist_eq_zero := eq_of_vdist_eq_zero hs

end Valuation

/-! ## `L_n[𝔇]` and the embedding `a ↦ a*` (von Neumann §§2, 4) -/

section Level

variable (k : ℕ → ℕ) (D : Type u) [DivisionRing D]

/-- Von Neumann's `L^(v) = L_{n_v}[𝔇]` (§2, p. 101; §5, p. 103): the left `D`-subspaces of the
row space `D^{n_v}`. -/
abbrev L (v : ℕ) : Type u := Submodule D (Idx k v → D)

/-- Von Neumann's normalized dimension `D(a) = (n_v − r(a))/n_v = dim a / n_v` (§2, p. 101). -/
noncomputable def dimL (v : ℕ) (a : L k D v) : ℝ := (finrank D a : ℝ) / nv k v

/-- Von Neumann's `a ↦ a*` (§4 eq. (1), p. 102): the points all of whose `k v` blocks lie in `a`.
Spelled as the preimage of `a × ⋯ × a` under the block reindexing. -/
def star (v : ℕ) (a : L k D v) : L k D (v + 1) :=
  (Submodule.pi Set.univ fun _ : Fin (k v) ↦ a).comap (blockEquiv (E := D) (Idx k v) (k v)).toLinearMap

variable {k D}

theorem mem_star {v : ℕ} {a : L k D v} {x : Idx k (v + 1) → D} :
    x ∈ star k D v a ↔ ∀ j : Fin (k v), (fun i ↦ x (i, j)) ∈ a := by
  simp only [star, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_implies]
  rfl

theorem star_mono {v : ℕ} {a b : L k D v} (h : a ≤ b) : star k D v a ≤ star k D v b :=
  fun _ hx ↦ mem_star.mpr fun j ↦ h (mem_star.mp hx j)

theorem star_inf (v : ℕ) (a b : L k D v) : star k D v (a ⊓ b) = star k D v a ⊓ star k D v b := by
  ext x
  rw [Submodule.mem_inf, mem_star, mem_star, mem_star]
  simp only [Submodule.mem_inf, forall_and]

theorem star_sup (v : ℕ) (a b : L k D v) : star k D v (a ⊔ b) = star k D v a ⊔ star k D v b := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le (star_mono le_sup_left) (star_mono le_sup_right))
  have h := fun j ↦ Submodule.mem_sup.mp (mem_star.mp hx j)
  choose y hy z hz hyz using h
  refine Submodule.mem_sup.mpr ⟨fun p ↦ y p.2 p.1, mem_star.mpr hy, fun p ↦ z p.2 p.1,
    mem_star.mpr hz, ?_⟩
  funext p
  exact congrFun (hyz p.2) p.1

theorem star_bot (v : ℕ) : star k D v ⊥ = ⊥ := by
  ext x
  rw [mem_star, Submodule.mem_bot]
  simp only [Submodule.mem_bot]
  constructor
  · intro h; funext p; exact congrFun (h p.2) p.1
  · rintro rfl j; rfl

theorem star_top (v : ℕ) : star k D v ⊤ = ⊤ := by
  ext x; rw [mem_star]; simp

theorem star_injective [hk : Fact (∀ v, 0 < k v)] (v : ℕ) : Function.Injective (star k D v) := by
  have key : ∀ a b : L k D v, star k D v a ≤ star k D v b → a ≤ b := by
    intro a b h x hx
    have : (fun p : Idx k (v + 1) ↦ x p.1) ∈ star k D v a := mem_star.mpr fun _ ↦ hx
    exact mem_star.mp (h this) ⟨0, hk.out v⟩
  exact fun a b h ↦ le_antisymm (key _ _ h.le) (key _ _ h.ge)

variable (k D) in
/-- `a ↦ a*` as a bounded lattice homomorphism `L^(v) → L^(v+1)` (§4, p. 102: "the
correspondence `a ⇒ a*` leaves the relation `≤` and the operations `+` and `·` invariant"). -/
def starHom (v : ℕ) : BoundedLatticeHom (L k D v) (L k D (v + 1)) where
  toFun := star k D v
  map_sup' := star_sup v
  map_inf' := star_inf v
  map_top' := star_top v
  map_bot' := star_bot v

@[simp] theorem starHom_apply (v : ℕ) (a : L k D v) : starHom k D v a = star k D v a := rfl

/-- §4 (p. 102): `r(a*) = k r(a)`, i.e. `dim a* = k · dim a`. -/
theorem finrank_star (v : ℕ) (a : L k D v) : finrank D (star k D v a) = k v * finrank D a := by
  rw [star, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    (piConstEquiv _ _).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- `(x ᵥ* diag(A,…,A)) (i, j) = (x_j ᵥ* A) i`, where `x_j` is the `j`-th block of `x`. -/
theorem vecMul_blockDiagonal_const {m n : Type*} [Fintype m] {c : ℕ}
    (A : Matrix m n D) (x : m × Fin c → D) (p : n × Fin c) :
    (x ᵥ* Matrix.blockDiagonal fun _ : Fin c ↦ A) p = ((fun i ↦ x (i, p.2)) ᵥ* A) p.1 := by
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single p.2]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.blockDiagonal_apply_eq]
  · intro b _ hb
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.blockDiagonal_apply_ne _ _ _ hb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- §4 eq. (2) (p. 102): the row space of `diag(A, …, A)` is `a*` for `a` the row space of `A`. -/
theorem rowSpace_step (v : ℕ) (A : Mat k D v) :
    LinearMap.range (step k D v A).vecMulLinear =
      star k D v (LinearMap.range A.vecMulLinear) := by
  ext y
  rw [mem_star]
  simp only [LinearMap.mem_range, Matrix.vecMulLinear_apply]
  have hv : ∀ (x : Idx k (v + 1) → D) (p : Idx k (v + 1)),
      (x ᵥ* step k D v A) p = ((fun i ↦ x (i, p.2)) ᵥ* A) p.1 := fun x p ↦
    vecMul_blockDiagonal_const (m := Idx k v) (c := k v) A x p
  constructor
  · rintro ⟨x, rfl⟩ j
    exact ⟨fun i ↦ x (i, j), funext fun i ↦ (hv x (i, j)).symm⟩
  · intro h
    choose x hx using h
    refine ⟨fun p ↦ x p.2 p.1, funext fun p ↦ ?_⟩
    rw [hv]
    exact congrFun (hx p.2) p.1

theorem dimL_star [hk : Fact (∀ v, 0 < k v)] (v : ℕ) (a : L k D v) :
    dimL k D (v + 1) (star k D v a) = dimL k D v a := by
  have h : (k v : ℝ) ≠ 0 := by exact_mod_cast (hk.out v).ne'
  unfold dimL
  rw [finrank_star, nv_succ]
  push_cast
  rw [mul_comm (nv k v : ℝ), mul_div_mul_left _ _ h]

theorem dimL_modular (v : ℕ) (a b : L k D v) :
    dimL k D v (a ⊔ b) + dimL k D v (a ⊓ b) = dimL k D v a + dimL k D v b := by
  unfold dimL
  rw [← add_div, ← add_div]
  exact_mod_cast congrArg (fun n : ℕ ↦ (n : ℝ) / nv k v)
    (Submodule.finrank_sup_add_finrank_inf_eq a b)

theorem dimL_mono (v : ℕ) : Monotone (dimL k D v) := fun _ _ h ↦ by
  unfold dimL; gcongr; exact Submodule.finrank_mono h

theorem dimL_strictMono [Fact (∀ v, 0 < k v)] (v : ℕ) : StrictMono (dimL k D v) := fun _ _ h ↦ by
  have : (0 : ℝ) < nv k v := by exact_mod_cast nv_pos k v
  unfold dimL; gcongr; exact Submodule.finrank_lt_finrank_of_lt h

theorem dimL_bot (v : ℕ) : dimL k D v ⊥ = 0 := by simp [dimL]

theorem dimL_top [Fact (∀ v, 0 < k v)] (v : ℕ) : dimL k D v ⊤ = 1 := by
  have : (nv k v : ℝ) ≠ 0 := by exact_mod_cast (nv_pos k v).ne'
  simp only [dimL, finrank_top, Module.finrank_fintype_fun_eq_card, card_Idx]
  exact div_self this

end Level

/-! ## `L^(ω)[𝔇]` (von Neumann §5) -/

section Omega

variable (k : ℕ → ℕ) (D : Type u) [DivisionRing D]

/-- The `v → w` structure map `L^(v) → L^(w)`, the composite of the `a ↦ a*`. -/
def transL (v w : ℕ) (h : v ≤ w) : BoundedLatticeHom (L k D v) (L k D w) :=
  Nat.leRecOn (motive := fun w ↦ BoundedLatticeHom (L k D v) (L k D w)) h
    (fun {_} φ ↦ (starHom k D _).comp φ) (BoundedLatticeHom.id _)

@[simp] theorem transL_self (v : ℕ) (h : v ≤ v) : transL k D v v h = BoundedLatticeHom.id _ :=
  Nat.leRecOn_self _

theorem transL_succ (v w : ℕ) (h1 : v ≤ w) (h2 : v ≤ w + 1) :
    transL k D v (w + 1) h2 = (starHom k D w).comp (transL k D v w h1) :=
  Nat.leRecOn_succ h1 _

theorem transL_trans (u v w : ℕ) (h1 : u ≤ v) (h2 : v ≤ w) (x : L k D u) :
    transL k D v w h2 (transL k D u v h1 x) = transL k D u w (h1.trans h2) x := by
  induction w, h2 using Nat.le_induction with
  | base => simp
  | succ w hw ih =>
      rw [transL_succ k D v w hw, transL_succ k D u w (h1.trans hw)]
      simp only [BoundedLatticeHom.comp_apply]
      rw [ih]

instance : DirectedSystem (L k D) (fun i j h ↦ transL k D i j h) where
  map_self := by intro i x; rw [transL_self]; rfl
  map_map := by intro w v u huv hvw x; exact transL_trans k D u v w huv hvw x

theorem transL_injective [Fact (∀ v, 0 < k v)] (v w : ℕ) (h : v ≤ w) :
    Function.Injective (transL k D v w h) := by
  induction w, h using Nat.le_induction with
  | base => rw [transL_self]; exact fun _ _ h ↦ h
  | succ w hw ih =>
      rw [transL_succ k D v w hw]
      exact (star_injective w).comp ih

theorem dimL_transL [Fact (∀ v, 0 < k v)] (v w : ℕ) (h : v ≤ w) (a : L k D v) :
    dimL k D v a = dimL k D w (transL k D v w h a) := by
  induction w, h using Nat.le_induction with
  | base => simp
  | succ w hw ih =>
      rw [transL_succ k D v w hw, BoundedLatticeHom.comp_apply, starHom_apply, dimL_star, ih]

/-- **Von Neumann's `L^(ω)[𝔇]`** (§5, p. 103): the union of the `L^(v)` along `a ↦ a*`,
realized as a direct limit. -/
abbrev Lω : Type u := DirectLimit (L k D) (fun i j h ↦ transL k D i j h)

/-- The inclusion `L^(v) → L^(ω)`. -/
def ιω (v : ℕ) (a : L k D v) : Lω k D := ⟦⟨v, a⟩⟧

variable {k D}

theorem ιω_transL (v w : ℕ) (h : v ≤ w) (a : L k D v) : ιω k D w (transL k D v w h a) = ιω k D v a :=
  DirectLimit.mk_apply _ _ _ _

theorem exists_ιω (z : Lω k D) : ∃ v a, z = ιω k D v a :=
  DirectLimit.exists_eq_mk _ z

@[elab_as_elim] theorem induction₂ {C : Lω k D → Lω k D → Prop}
    (ih : ∀ v a b, C (ιω k D v a) (ιω k D v b)) (x y : Lω k D) : C x y :=
  DirectLimit.induction₂ _ ih x y

@[elab_as_elim] theorem induction₃ {C : Lω k D → Lω k D → Lω k D → Prop}
    (ih : ∀ v a b c, C (ιω k D v a) (ιω k D v b) (ιω k D v c)) (x y z : Lω k D) : C x y z :=
  DirectLimit.induction₃ _ ih x y z

theorem ιω_injective [Fact (∀ v, 0 < k v)] (v : ℕ) : Function.Injective (ιω k D v) :=
  DirectLimit.mk_injective _ (transL_injective k D) v

variable (k D) in
/-- `⊔` on `L^(ω)`, induced levelwise (§5, p. 103). -/
noncomputable def supω : Lω k D → Lω k D → Lω k D :=
  DirectLimit.map₂ _ _ _ (fun _ a b ↦ a ⊔ b) (fun _ _ _ _ _ ↦ map_sup _ _ _)

variable (k D) in
/-- `⊓` on `L^(ω)`, induced levelwise (§5, p. 103). -/
noncomputable def infω : Lω k D → Lω k D → Lω k D :=
  DirectLimit.map₂ _ _ _ (fun _ a b ↦ a ⊓ b) (fun _ _ _ _ _ ↦ map_inf _ _ _)

theorem supω_ιω (v : ℕ) (a b : L k D v) : supω k D (ιω k D v a) (ιω k D v b) = ιω k D v (a ⊔ b) :=
  DirectLimit.map₂_def _ _ _ (fun _ a b ↦ a ⊔ b) (fun _ _ _ _ _ ↦ map_sup _ _ _) v a b

theorem infω_ιω (v : ℕ) (a b : L k D v) : infω k D (ιω k D v a) (ιω k D v b) = ιω k D v (a ⊓ b) :=
  DirectLimit.map₂_def _ _ _ (fun _ a b ↦ a ⊓ b) (fun _ _ _ _ _ ↦ map_inf _ _ _) v a b

/-- `L^(ω)` is a lattice: `⊔`, `⊓` obey "all those formal rules which are true in all `L^(v)`"
(§5, p. 103).  The order is `a ≤ b ↔ a ⊔ b = b` (as von Neumann defines it, §6, p. 104). -/
noncomputable instance instLattice : Lattice (Lω k D) :=
  @Lattice.mk' _ ⟨supω k D⟩ ⟨infω k D⟩
    (fun x y ↦ induction₂ (C := fun x y ↦ supω k D x y = supω k D y x)
      (fun v a b ↦ by rw [supω_ιω, supω_ιω, sup_comm]) x y)
    (fun x y z ↦ induction₃
      (C := fun x y z ↦ supω k D (supω k D x y) z = supω k D x (supω k D y z))
      (fun v a b c ↦ by rw [supω_ιω, supω_ιω, supω_ιω, supω_ιω, sup_assoc]) x y z)
    (fun x y ↦ induction₂ (C := fun x y ↦ infω k D x y = infω k D y x)
      (fun v a b ↦ by rw [infω_ιω, infω_ιω, inf_comm]) x y)
    (fun x y z ↦ induction₃
      (C := fun x y z ↦ infω k D (infω k D x y) z = infω k D x (infω k D y z))
      (fun v a b c ↦ by rw [infω_ιω, infω_ιω, infω_ιω, infω_ιω, inf_assoc]) x y z)
    (fun x y ↦ induction₂ (C := fun x y ↦ supω k D x (infω k D x y) = x)
      (fun v a b ↦ by rw [infω_ιω, supω_ιω, sup_inf_self]) x y)
    (fun x y ↦ induction₂ (C := fun x y ↦ infω k D x (supω k D x y) = x)
      (fun v a b ↦ by rw [supω_ιω, infω_ιω, inf_sup_self]) x y)

theorem ιω_sup (v : ℕ) (a b : L k D v) : ιω k D v (a ⊔ b) = ιω k D v a ⊔ ιω k D v b :=
  (supω_ιω v a b).symm

theorem ιω_inf (v : ℕ) (a b : L k D v) : ιω k D v (a ⊓ b) = ιω k D v a ⊓ ιω k D v b :=
  (infω_ιω v a b).symm

variable (k D) in
/-- `L^(v) → L^(ω)` as a lattice homomorphism. -/
noncomputable def ιωHom (v : ℕ) : LatticeHom (L k D v) (Lω k D) where
  toFun := ιω k D v
  map_sup' := ιω_sup v
  map_inf' := ιω_inf v

theorem ιω_mono (v : ℕ) : Monotone (ιω k D v) := OrderHomClass.mono (ιωHom k D v)

theorem ιω_le_iff [Fact (∀ v, 0 < k v)] (v : ℕ) (a b : L k D v) :
    ιω k D v a ≤ ιω k D v b ↔ a ≤ b := by
  rw [← sup_eq_right, ← sup_eq_right, ← ιω_sup, (ιω_injective v).eq_iff]

noncomputable instance : BoundedOrder (Lω k D) where
  bot := ιω k D 0 ⊥
  top := ιω k D 0 ⊤
  bot_le x := by
    obtain ⟨v, a, rfl⟩ := exists_ιω x
    rw [← ιω_transL 0 v (Nat.zero_le v), map_bot]
    exact ιω_mono v bot_le
  le_top x := by
    obtain ⟨v, a, rfl⟩ := exists_ιω x
    rw [← ιω_transL 0 v (Nat.zero_le v), map_top]
    exact ιω_mono v le_top

theorem ιω_bot (v : ℕ) : ιω k D v ⊥ = ⊥ := by
  rw [← map_bot (transL k D 0 v (Nat.zero_le v)), ιω_transL]; rfl

theorem ιω_top (v : ℕ) : ιω k D v ⊤ = ⊤ := by
  rw [← map_top (transL k D 0 v (Nat.zero_le v)), ιω_transL]; rfl

/-- The modular identity `(x ⊓ z ⊔ y) ⊓ z = x ⊓ z ⊔ y ⊓ z`, inherited from the `L^(v)`. -/
theorem modular_identity (x y z : Lω k D) : (x ⊓ z ⊔ y) ⊓ z = x ⊓ z ⊔ y ⊓ z :=
  induction₃ (fun v a b c ↦ by
    rw [← ιω_inf, ← ιω_sup, ← ιω_inf, ← ιω_inf, ← ιω_sup,
      sup_inf_assoc_of_le _ (inf_le_right : a ⊓ c ≤ c)]) x y z

instance : IsModularLattice (Lω k D) :=
  ⟨fun {x} y {z} h ↦ by
    have := modular_identity x y z
    rw [inf_eq_left.mpr h] at this
    rw [this]⟩

instance : ComplementedLattice (Lω k D) :=
  ⟨fun x ↦ by
    obtain ⟨v, a, rfl⟩ := exists_ιω x
    obtain ⟨b, hb⟩ := exists_isCompl a
    refine ⟨ιω k D v b, ⟨?_, ?_⟩⟩
    · rw [disjoint_iff, ← ιω_inf, hb.inf_eq_bot, ιω_bot]
    · rw [codisjoint_iff, ← ιω_sup, hb.sup_eq_top, ιω_top]⟩

variable [Fact (∀ v, 0 < k v)]

variable (k D) in
/-- Von Neumann's numerical dimension `D` on `L^(ω)` (§5, p. 103). -/
noncomputable def dimω : Lω k D → ℝ :=
  DirectLimit.lift _ (fun v a ↦ dimL k D v a) (fun v w h a ↦ dimL_transL k D v w h a)

@[simp] theorem dimω_ιω (v : ℕ) (a : L k D v) : dimω k D (ιω k D v a) = dimL k D v a := rfl

theorem dimω_bot : dimω k D ⊥ = 0 := dimL_bot 0

theorem dimω_top : dimω k D ⊤ = 1 := dimL_top 0

theorem isModularValuation_dimω : IsModularValuation (dimω k D) where
  mono x y h := by
    induction x, y using induction₂ with
    | ih v a b => exact dimL_mono v ((ιω_le_iff v a b).mp h)
  modular x y := by
    induction x, y using induction₂ with
    | ih v a b => rw [← ιω_sup, ← ιω_inf]; exact dimL_modular v a b

theorem dimω_strictMono : StrictMono (dimω k D) := fun x y h ↦ by
  induction x, y using induction₂ with
  | ih v a b =>
    refine dimL_strictMono v (lt_of_le_of_ne ((ιω_le_iff v a b).mp h.le) ?_)
    rintro rfl; exact h.ne rfl

/-- The dimensional distance `δ(a,b) = D(a⊔b) − D(a⊓b)` is a metric on `L^(ω)` (§5, p. 103,
using §3 (i)–(iii)). -/
noncomputable instance instMetricSpace : MetricSpace (Lω k D) :=
  toMetricSpace isModularValuation_dimω dimω_strictMono

theorem dist_eq (a b : Lω k D) : dist a b = dimω k D (a ⊔ b) - dimω k D (a ⊓ b) := rfl

theorem dist_sup_sup_le (a b c d : Lω k D) : dist (a ⊔ b) (c ⊔ d) ≤ dist a c + dist b d :=
  vdist_sup_sup_le isModularValuation_dimω a b c d

theorem dist_inf_inf_le (a b c d : Lω k D) : dist (a ⊓ b) (c ⊓ d) ≤ dist a c + dist b d :=
  vdist_inf_inf_le isModularValuation_dimω a b c d

/-- A binary operation with `d(f p, f q) ≤ d(p₁, q₁) + d(p₂, q₂)` is `2`-Lipschitz. -/
theorem lipschitz_of_dist_le {f : Lω k D × Lω k D → Lω k D}
    (hf : ∀ p q : Lω k D × Lω k D, dist (f p) (f q) ≤ dist p.1 q.1 + dist p.2 q.2) :
    LipschitzWith 2 f := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ (hf p q).trans ?_
  rw [Prod.dist_eq]
  push_cast
  linarith [le_max_left (dist p.1 q.1) (dist p.2 q.2),
    le_max_right (dist p.1 q.1) (dist p.2 q.2)]

theorem uniformContinuous_sup : UniformContinuous₂ (fun a b : Lω k D ↦ a ⊔ b) :=
  (lipschitz_of_dist_le (fun p q ↦ dist_sup_sup_le p.1 p.2 q.1 q.2)).uniformContinuous

theorem uniformContinuous_inf : UniformContinuous₂ (fun a b : Lω k D ↦ a ⊓ b) :=
  (lipschitz_of_dist_le (fun p q ↦ dist_inf_inf_le p.1 p.2 q.1 q.2)).uniformContinuous

theorem dimω_lipschitz : LipschitzWith 1 (dimω k D) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  exact abs_sub_le_vdist isModularValuation_dimω a b

end Omega

/-! ## `L^(∞)[𝔇]` (von Neumann §6) -/

section Completion

variable (k : ℕ → ℕ) (D : Type u) [DivisionRing D] [Fact (∀ v, 0 < k v)]

/-- **Von Neumann's continuous geometry `L^(∞)[𝔇]`** (§6, p. 103): the metric completion of
`L^(ω)[𝔇]` with respect to the dimensional distance `δ`. -/
abbrev vNGeometry : Type u := UniformSpace.Completion (Lω k D)

open UniformSpace

namespace vNGeometry

variable {k D}

variable (k D) in
/-- §6 eq. (7)(i): `a + b = lim (a_p + b_p)`. -/
noncomputable def supC : vNGeometry k D → vNGeometry k D → vNGeometry k D :=
  Completion.map₂ (· ⊔ ·)

variable (k D) in
/-- §6 eq. (7)(ii): `a · b = lim (a_p · b_p)`. -/
noncomputable def infC : vNGeometry k D → vNGeometry k D → vNGeometry k D :=
  Completion.map₂ (· ⊓ ·)

theorem supC_coe (a b : Lω k D) :
    supC k D (a : vNGeometry k D) b = ((a ⊔ b : Lω k D) : vNGeometry k D) :=
  Completion.map₂_coe_coe a b _ uniformContinuous_sup

theorem infC_coe (a b : Lω k D) :
    infC k D (a : vNGeometry k D) b = ((a ⊓ b : Lω k D) : vNGeometry k D) :=
  Completion.map₂_coe_coe a b _ uniformContinuous_inf

theorem continuous_supC {X : Type*} [TopologicalSpace X] {f g : X → vNGeometry k D}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ supC k D (f x) (g x) :=
  Completion.continuous_map₂ hf hg

theorem continuous_infC {X : Type*} [TopologicalSpace X] {f g : X → vNGeometry k D}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ infC k D (f x) (g x) :=
  Completion.continuous_map₂ hf hg

/-- `L^(∞)` is a lattice: `+`, `·` "obey in `L^(∞)` all those formal rules which are true in all
`L^(v)`" (§6, p. 104), by density and continuity.  The order is `a ≤ b ↔ a ⊔ b = b` (p. 104). -/
noncomputable instance instLattice : Lattice (vNGeometry k D) :=
  @Lattice.mk' _ ⟨supC k D⟩ ⟨infC k D⟩
    (fun x y ↦ Completion.induction_on₂ (p := fun x y ↦ supC k D x y = supC k D y x) x y
      (isClosed_eq (continuous_supC continuous_fst continuous_snd)
        (continuous_supC continuous_snd continuous_fst))
      fun a b ↦ by rw [supC_coe, supC_coe, sup_comm])
    (fun x y z ↦ Completion.induction_on₃
      (p := fun x y z ↦ supC k D (supC k D x y) z = supC k D x (supC k D y z)) x y z
      (isClosed_eq
        (continuous_supC (continuous_supC continuous_fst (continuous_fst.comp continuous_snd))
          (continuous_snd.comp continuous_snd))
        (continuous_supC continuous_fst
          (continuous_supC (continuous_fst.comp continuous_snd)
            (continuous_snd.comp continuous_snd))))
      fun a b c ↦ by rw [supC_coe, supC_coe, supC_coe, supC_coe, sup_assoc])
    (fun x y ↦ Completion.induction_on₂ (p := fun x y ↦ infC k D x y = infC k D y x) x y
      (isClosed_eq (continuous_infC continuous_fst continuous_snd)
        (continuous_infC continuous_snd continuous_fst))
      fun a b ↦ by rw [infC_coe, infC_coe, inf_comm])
    (fun x y z ↦ Completion.induction_on₃
      (p := fun x y z ↦ infC k D (infC k D x y) z = infC k D x (infC k D y z)) x y z
      (isClosed_eq
        (continuous_infC (continuous_infC continuous_fst (continuous_fst.comp continuous_snd))
          (continuous_snd.comp continuous_snd))
        (continuous_infC continuous_fst
          (continuous_infC (continuous_fst.comp continuous_snd)
            (continuous_snd.comp continuous_snd))))
      fun a b c ↦ by rw [infC_coe, infC_coe, infC_coe, infC_coe, inf_assoc])
    (fun x y ↦ Completion.induction_on₂ (p := fun x y ↦ supC k D x (infC k D x y) = x) x y
      (isClosed_eq (continuous_supC continuous_fst (continuous_infC continuous_fst continuous_snd))
        continuous_fst)
      fun a b ↦ by rw [infC_coe, supC_coe, sup_inf_self])
    (fun x y ↦ Completion.induction_on₂ (p := fun x y ↦ infC k D x (supC k D x y) = x) x y
      (isClosed_eq (continuous_infC continuous_fst (continuous_supC continuous_fst continuous_snd))
        continuous_fst)
      fun a b ↦ by rw [supC_coe, infC_coe, inf_sup_self])

theorem coe_sup (a b : Lω k D) :
    ((a ⊔ b : Lω k D) : vNGeometry k D) = (a : vNGeometry k D) ⊔ b := (supC_coe a b).symm

theorem coe_inf (a b : Lω k D) :
    ((a ⊓ b : Lω k D) : vNGeometry k D) = (a : vNGeometry k D) ⊓ b := (infC_coe a b).symm

theorem continuous_sup {X : Type*} [TopologicalSpace X] {f g : X → vNGeometry k D}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ f x ⊔ g x :=
  continuous_supC hf hg

theorem continuous_inf {X : Type*} [TopologicalSpace X] {f g : X → vNGeometry k D}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ f x ⊓ g x :=
  continuous_infC hf hg

theorem le_iff_sup_eq (x y : vNGeometry k D) : x ≤ y ↔ x ⊔ y = y := sup_eq_right.symm

/-- The inclusion `L^(ω) → L^(∞)` as a lattice homomorphism. -/
noncomputable def coeHom : LatticeHom (Lω k D) (vNGeometry k D) where
  toFun a := a
  map_sup' := coe_sup
  map_inf' := coe_inf

theorem coe_le_coe (a b : Lω k D) : (a : vNGeometry k D) ≤ b ↔ a ≤ b := by
  rw [le_iff_sup_eq, ← coe_sup, Completion.coe_inj, sup_eq_right]

noncomputable instance : BoundedOrder (vNGeometry k D) where
  bot := ((⊥ : Lω k D) : vNGeometry k D)
  top := ((⊤ : Lω k D) : vNGeometry k D)
  bot_le x := by
    rw [le_iff_sup_eq]
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (continuous_sup continuous_const continuous_id) continuous_id
    | ih a => rw [← coe_sup, bot_sup_eq]
  le_top x := by
    rw [le_iff_sup_eq]
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (continuous_sup continuous_id continuous_const) continuous_const
    | ih a => rw [← coe_sup, sup_top_eq]

theorem coe_bot : ((⊥ : Lω k D) : vNGeometry k D) = ⊥ := rfl

theorem coe_top : ((⊤ : Lω k D) : vNGeometry k D) = ⊤ := rfl

theorem modular_identityC (x y z : vNGeometry k D) : (x ⊓ z ⊔ y) ⊓ z = x ⊓ z ⊔ y ⊓ z := by
  induction x, y, z using Completion.induction_on₃ with
  | hp =>
    exact isClosed_eq
      (continuous_inf (continuous_sup (continuous_inf continuous_fst
        (continuous_snd.comp continuous_snd)) (continuous_fst.comp continuous_snd))
        (continuous_snd.comp continuous_snd))
      (continuous_sup (continuous_inf continuous_fst (continuous_snd.comp continuous_snd))
        (continuous_inf (continuous_fst.comp continuous_snd)
          (continuous_snd.comp continuous_snd)))
  | ih a b c => simp only [← coe_inf, ← coe_sup]; rw [modular_identity]

/-- `L^(∞)` is a modular lattice (§6, p. 104). -/
instance : IsModularLattice (vNGeometry k D) :=
  ⟨fun {x} y {z} h ↦ by
    have key := modular_identityC x y z
    rw [inf_eq_left.mpr h] at key
    rw [key]⟩

variable (k D) in
/-- §6 eq. (7)(iii): von Neumann's numerical dimension `D(a) = lim D(a_p)` on `L^(∞)`. -/
noncomputable def dimC : vNGeometry k D → ℝ := Completion.extension (dimω k D)

theorem continuous_dimC : Continuous (dimC k D) := Completion.continuous_extension

@[simp] theorem dimC_coe (a : Lω k D) : dimC k D a = dimω k D a :=
  Completion.extension_coe dimω_lipschitz.uniformContinuous a

theorem dimC_bot : dimC k D ⊥ = 0 := by rw [← coe_bot, dimC_coe, dimω_bot]

theorem dimC_top : dimC k D ⊤ = 1 := by rw [← coe_top, dimC_coe, dimω_top]

/-- §6 eq. (7)(iv): the completed metric is still `δ(a,b) = D(a⊔b) − D(a⊓b)`. -/
theorem dist_eq_dimC (x y : vNGeometry k D) : dist x y = dimC k D (x ⊔ y) - dimC k D (x ⊓ y) := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq continuous_dist
      ((continuous_dimC.comp (continuous_sup continuous_fst continuous_snd)).sub
        (continuous_dimC.comp (continuous_inf continuous_fst continuous_snd)))
  | ih a b => rw [Completion.dist_eq, ← coe_sup, ← coe_inf, dimC_coe, dimC_coe, dist_eq]

end vNGeometry

end Completion

end R_161
end DartLean
