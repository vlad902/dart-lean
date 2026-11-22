module

public import DartLean.Slop.Regular.RankCompletion
public import Mathlib.Algebra.Field.ULift
public import DartLean.Attributes

@[expose] public section

/-! # DART `RING_000161`: Goodearl's simple self-injective von Neumann regular ring

DaRT (verbatim): *Let $L$ be an irreducible continuous geometry in case $\infty$ (i.e. fails the
DCC) as constructed in von Neumann's Examples of Continuous Geometries.  The ring resulting from
von Neumann's coordinatization theorem is the required ring.*
Citation: K. R. Goodearl, *Simple self-injective rings need not be artinian*, Comm. Algebra
**2** (1974) 83–89, Example 1 (p. 86).

## The construction (J. von Neumann, *Examples of continuous geometries*, PNAS 22 (1936) 101–108)

* §2 (p. 101): `𝔇` an arbitrary division ring; `L_n[𝔇]` the subspaces of the projective space of
  *left-ratios* `[ξ₁ : ⋯ : ξₙ]` (`[ξ] = [η]` iff `ρξᵢ = ηᵢ` for some `ρ ≠ 0`), cut out by
  equations `Σⱼ ξⱼ αᵢⱼ = 0`.
* §4 (p. 102), eq. (1)–(2): `L_n[𝔇] ↪ L_{kn}[𝔇]`, `a ↦ a*` (all `k` blocks of a point lie in
  `a`), whose coefficient matrix is block-diagonal `diag(α, …, α)`; `r(a*) = k·r(a)`.
* §5 (pp. 102–103): an arbitrary sequence `k₁, k₂, … ≥ 2`, `n_v = k₁⋯k_v`, and `L^(ω)[𝔇]` the union
  of the `L_{n_v}[𝔇]` along these embeddings, with the normalized-dimension metric.
* §6–7 (pp. 103–105): `L^(∞)[𝔇]` is the metric completion of `L^(ω)[𝔇]`.

Goodearl (p. 86) then applies von Neumann's coordinatization theorem (*Continuous Geometry*,
Princeton 1960, Part II, Thm 14.1, p. 208): there is a regular ring whose lattice of principal
right ideals is `≅ L`.  (Goodearl p. 86 also recalls *Continuous Geometry* Thm 18.1, p. 237: for a
regular ring `R` the principal-right-ideal lattice is an irreducible continuous geometry iff `R`
is indecomposable and complete in its rank metric.)  The coordinatizing ring is unique up to
isomorphism (*Continuous Geometry*, Part II).

## The decision: the rank-metric completion

We take the **concrete** coordinatizing ring: the rank-metric completion of
`lim→ M_{n_v}(𝔇)` along the block-diagonal embeddings `A ↦ diag(A, …, A)` (`k_{v+1}` copies),
built generically in `DartLean/Slop/Regular/RankCompletion.lean` (`RankCompletion.RC`).  That its
principal-right-ideal lattice is von Neumann's `L^(∞)[𝔇]` — the property by which DaRT
identifies the ring — is the bridge theorem, stated in
`DartLean/Slop/Rings/R_161/Lattice.lean` and proved in `DartLean/Slop/Rings/R_161/Bridge.lean`
(`R_161.bridge`).  This is a divergence from DaRT's wording (DaRT names the ring only through the
coordinatization theorem).

`R_161.Param` is literal to von Neumann: a division ring `D` (his `𝔇`) and a sequence `k` with
all `k i ≥ 2`; his `k_{i+1}` is our `k i` (we index from `0`).

## Left/right: `R_161 prm = (RC D k)ᵐᵒᵖ`

Von Neumann's points are left-ratios and his subspaces are solution sets of `Σⱼ ξⱼ αᵢⱼ = 0`
(§2, p. 101), i.e. `L_n[𝔇]` is the lattice of **left** `𝔇`-subspaces of the row space `𝔇ⁿ`.
In `M_n(𝔇)` these correspond to the principal **left** ideals (`M_n(𝔇)·e ↔` row space of `e`),
so the principal **right** ideals of `M_n(𝔇)ᵐᵒᵖ` (`≅ M_n(𝔇ᵐᵒᵖ)` via `RingEquiv.mopMatrix` /
transpose) are exactly `L_n[𝔇]` for the *same* `𝔇`.  Accordingly `R_161 prm` is the opposite ring
of the completion `RC prm.k prm.D` of `lim→ M_{n_v}(D)`, and the rank used for the metric
(`RankCompletion.rk`, `D`-dimension of the row space) is literally von Neumann's `n − r(a)`
dimension of the corresponding subspace, with no appeal to row rank = column rank.  The block
embedding `diag(A,…,A)` sends the row space `a` of `A` to `a × ⋯ × a = a*` (§4 (1)).

The canonical maps are `R_161.ι v : M_{n_v}(D)ᵐᵒᵖ →+* R_161 prm` and
`R_161.ιT v : M_{n_v}(Dᵐᵒᵖ) →+* R_161 prm`; the normalized rank is `R_161.N`, `N 1 = 1`.
-/

namespace DartLean

universe u

open RankCompletion

/-- DaRT's parameter for `RING_000161`, literal to von Neumann §§2, 5: a division ring `D` and an
arbitrary sequence of block multiplicities `k i ≥ 2`. -/
structure R_161.Param where
  /-- von Neumann's division ring `𝔇`. -/
  D : Type u
  [divisionRing : DivisionRing D]
  /-- The block multiplicities: von Neumann's `k_{i+1}` is `k i`. -/
  k : ℕ → ℕ
  /-- von Neumann §5: each `k_i = 2, 3, …`. -/
  hk : ∀ i, 2 ≤ k i

attribute [instance] R_161.Param.divisionRing

/-- Vacuity guard: `D = ℚ` (lifted), `k ≡ 2` (von Neumann's "special case" of §5). -/
instance R_161.Param.nonempty : Nonempty R_161.Param.{u} :=
  ⟨{ D := ULift.{u} ℚ, k := fun _ ↦ 2, hk := fun _ ↦ le_rfl }⟩

instance R_161.Param.factPos (prm : R_161.Param.{u}) : Fact (∀ v, 0 < prm.k v) :=
  ⟨fun v ↦ lt_of_lt_of_le two_pos (prm.hk v)⟩

/-- **`RING_000161`**: the opposite of the rank-metric completion of `lim→ M_{n_v}(D)` (see the
module docstring for why the opposite). -/
@[implicit_reducible]
def R_161 (prm : R_161.Param.{u}) : Type u := (RC prm.k prm.D)ᵐᵒᵖ

noncomputable instance (prm : R_161.Param.{u}) : Ring (R_161 prm) :=
  inferInstanceAs (Ring (RC prm.k prm.D)ᵐᵒᵖ)

instance (prm : R_161.Param.{u}) : Nontrivial (R_161 prm) :=
  inferInstanceAs (Nontrivial (RC prm.k prm.D)ᵐᵒᵖ)

namespace R_161

variable {prm : R_161.Param.{u}}

/-- The canonical map `M_{n_v}(D)ᵐᵒᵖ →+* R_161 prm`. -/
noncomputable def ι (prm : R_161.Param.{u}) (v : ℕ) : (Mat prm.k prm.D v)ᵐᵒᵖ →+* R_161 prm :=
  RingHom.op (RankCompletion.ι prm.k prm.D v)

theorem ι_injective (v : ℕ) : Function.Injective (ι prm v) := fun _ _ h ↦
  MulOpposite.unop_injective (RankCompletion.ι_injective prm.k prm.D v
    (MulOpposite.op_injective h))

/-- The canonical map `M_{n_v}(Dᵐᵒᵖ) →+* R_161 prm` (through transpose, `RingEquiv.mopMatrix`). -/
noncomputable def ιT (prm : R_161.Param.{u}) (v : ℕ) :
    Matrix (Idx prm.k v) (Idx prm.k v) prm.Dᵐᵒᵖ →+* R_161 prm :=
  (ι prm v).comp RingEquiv.mopMatrix.toRingHom

theorem ιT_injective (v : ℕ) : Function.Injective (ιT prm v) :=
  (ι_injective v).comp RingEquiv.mopMatrix.injective

/-- The normalized rank on `R_161 prm`: the continuous extension of `rk A / n_v`. -/
noncomputable def N (prm : R_161.Param.{u}) (x : R_161 prm) : ℝ :=
  NC prm.k prm.D (MulOpposite.unop x)

theorem N_ι (v : ℕ) (A : Mat prm.k prm.D v) :
    N prm (ι prm v (MulOpposite.op A)) = (rk A : ℝ) / nv prm.k v :=
  NC_ι prm.k prm.D v A

@[simp] theorem N_one : N prm 1 = 1 := NC_one prm.k prm.D

end R_161

attribute [dart_ring] R_161

namespace R_161

variable (prm : R_161.Param.{u})

theorem zero_lt_k (v : ℕ) : 0 < prm.k v := lt_of_lt_of_le two_pos (prm.hk v)

theorem trans_succ (v : ℕ) (A : Mat prm.k prm.D v) :
    trans prm.k prm.D v (v + 1) (Nat.le_succ v) A = step prm.k prm.D v A := by
  rw [show trans prm.k prm.D v (v + 1) (Nat.le_succ v) =
      (step prm.k prm.D v).comp (trans prm.k prm.D v v le_rfl) from
    BlockDoubling.tower_succ (step prm.k prm.D) v v le_rfl _]
  simp

end R_161

end DartLean
