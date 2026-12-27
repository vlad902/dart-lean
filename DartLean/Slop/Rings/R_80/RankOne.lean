module

public import DartLean.Slop.Rings.R_80.Def
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Prod

@[expose] public section

namespace DartLean

/-! # Rank-one operators inside O'Meara's algebra `B`

Everything about `RING_000080` below the level of the four block conditions comes from one
observation: a **rank-one** operator `z ↦ λ z • t` of `Z = X × Y` lies in `B` as soon as the
functional `λ` is one that the `(1,1)`/`(2,1)` finiteness conditions tolerate, and there are two
such families:

* `rX j t : z ↦ z₁ j • t` — reads a single `X`-coordinate.  Its `U`-block row `i` reads only
  column `j` (row-finite), and its `N`-block is the finite matrix `t₂ ⊗ eⱼ` (finitely many
  nonzero entries, because `t₂ ∈ Y` is finitely supported).
* `rY j t : z ↦ z₂ j • t` — reads a single `Y`-coordinate.  It kills every `(u, 0)`, so both
  block conditions hold vacuously; the target `t` is completely unconstrained.  (This is the
  `M`/`V` half of the algebra, the same freedom `liftV` exploits in `Dimension.lean`.)

Together these give **`B` acts transitively on `Z ∖ {0}`** (`exists_mem_sub_apply_eq`): for
`w ≠ 0` and any target `t` there is an element of `B` carrying `w` to `t`, since either some
`X`-coordinate or some `Y`-coordinate of `w` is nonzero and can be inverted.  That single lemma
is what makes `B` prime (`P_9`) and gives it a minimal left ideal (`P_100`).

The matrix units of the `U` block are the special case `E_{ij} = rX j (eᵢ, 0)`.
-/

namespace R_80

variable {prm : R_80.Param.{u}}

/-! ### Rank-one operators reading an `X`-coordinate -/

/-- `rX j t : (x, y) ↦ xⱼ • t`. -/
noncomputable def rX (prm : R_80.Param.{u}) (j : ℕ) (t : Z_80 prm) : E_80 prm :=
  ((LinearMap.proj j).comp
    (LinearMap.fst (F_80 prm) (X_80 prm) (Y_80 prm))).smulRight t

@[simp] theorem rX_apply (j : ℕ) (t z : Z_80 prm) : rX prm j t z = z.1 j • t := rfl

theorem rowFinite_rX (j : ℕ) (t : Z_80 prm) : RowFinite prm (rX prm j t) := by
  classical
  refine fun i => ⟨{j}, fun u hu => ?_⟩
  rw [rX_apply]
  simp [hu j (Finset.mem_singleton_self j)]

theorem finEntries_rX (j : ℕ) (t : Z_80 prm) : FinEntries prm (rX prm j t) := by
  classical
  refine ⟨{j}, t.2.support, fun u hu => ?_, fun u i hi => ?_⟩
  · rw [rX_apply]
    simp [hu j (Finset.mem_singleton_self j)]
  · rw [rX_apply]
    simp [Finsupp.notMem_support_iff.mp hi]

theorem rX_mem (j : ℕ) (t : Z_80 prm) : rX prm j t ∈ sub prm :=
  ⟨rowFinite_rX j t, finEntries_rX j t⟩

/-! ### Rank-one operators reading a `Y`-coordinate -/

/-- `rY j t : (x, y) ↦ yⱼ • t`. -/
noncomputable def rY (prm : R_80.Param.{u}) (j : ℕ) (t : Z_80 prm) : E_80 prm :=
  ((FunLike.evalLinearMap (F_80 prm) (Y_80 prm) j).comp
    (LinearMap.snd (F_80 prm) (X_80 prm) (Y_80 prm))).smulRight t

@[simp] theorem rY_apply (j : ℕ) (t z : Z_80 prm) : rY prm j t z = z.2 j • t := rfl

theorem rY_mem (j : ℕ) (t : Z_80 prm) : rY prm j t ∈ sub prm := by
  classical
  refine ⟨fun i => ⟨∅, fun u _ => ?_⟩, ∅, ∅, fun u _ => ?_, fun u i _ => ?_⟩ <;>
    · rw [rY_apply]
      simp

/-! ### Transitivity -/

/-- **`B` acts transitively on the nonzero vectors of `Z`.** -/
theorem exists_mem_sub_apply_eq {w : Z_80 prm} (hw : w ≠ 0) (t : Z_80 prm) :
    ∃ f : E_80 prm, f ∈ sub prm ∧ f w = t := by
  classical
  by_cases h1 : w.1 = 0
  · have h2 : w.2 ≠ 0 := by
      intro h
      exact hw (Prod.ext h1 h)
    obtain ⟨j, hj⟩ : ∃ j, w.2 j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h2 (Finsupp.ext fun j => by simp [hc j])
    refine ⟨rY prm j ((w.2 j)⁻¹ • t), rY_mem j _, ?_⟩
    rw [rY_apply, smul_smul, mul_inv_cancel₀ hj, one_smul]
  · obtain ⟨j, hj⟩ : ∃ j, w.1 j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h1 (funext fun j => hc j)
    refine ⟨rX prm j ((w.1 j)⁻¹ • t), rX_mem j _, ?_⟩
    rw [rX_apply, smul_smul, mul_inv_cancel₀ hj, one_smul]

/-- A nonzero element of `R_80 prm` is a nonzero operator. -/
theorem exists_apply_ne_zero {a : R_80 prm} (ha : a ≠ 0) :
    ∃ z : Z_80 prm, a.val z ≠ 0 := by
  by_contra hc
  push Not at hc
  exact ha (Subtype.ext (LinearMap.ext fun z => hc z))

/-! ### The matrix units of the `U` block -/

/-- **`E_{ij}` of the `U` block**: `(x, y) ↦ (single i (x j), 0)`, the `(i, j)` matrix unit of the
row-finite upper-left block — the rank-one operator reading the `j`-th `X`-coordinate and
re-emitting it at row `i`. -/
noncomputable def muU (prm : R_80.Param.{u}) (i j : ℕ) : E_80 prm :=
  rX prm j ((Pi.single i 1 : X_80 prm), 0)

theorem muU_apply (i j : ℕ) (z : Z_80 prm) : muU prm i j z = (Pi.single i (z.1 j), 0) := by
  classical
  rw [muU, rX_apply]
  refine Prod.ext ?_ ?_
  · exact funext fun k => by simp [Pi.single_apply, mul_comm]
  · simp

/-- `muU i j ∈ B`. -/
theorem muU_mem (i j : ℕ) : muU prm i j ∈ sub prm := rX_mem j _

/-- **The matrix-unit product law**: `E_{ij} E_{kl} = if j = k then E_{il} else 0`. -/
theorem muU_mul (i j k l : ℕ) :
    muU prm i j * muU prm k l = if j = k then muU prm i l else 0 := by
  classical
  apply LinearMap.ext
  intro z
  rw [mul_apply_eq_comp, muU_apply, muU_apply]
  by_cases h : j = k
  · simp [h, muU_apply]
  · simp [h]

theorem muU_ne_zero (i j : ℕ) : muU prm i j ≠ 0 := by
  classical
  intro h
  have hz : muU prm i j (Pi.single j (1 : F_80 prm), 0) = 0 := by rw [h]; rfl
  rw [muU_apply] at hz
  simp at hz

/-! ### The matrix units as elements of `R_80` -/

/-- The `U`-block matrix units, as an `ω × ω` system of matrix units **inside the ring
`R_80 prm`** itself. -/
noncomputable def mu (prm : R_80.Param.{u}) (i j : ℕ) : R_80 prm := ⟨muU prm i j, muU_mem i j⟩

theorem mu_mul (i j k l : ℕ) : mu prm i j * mu prm k l = if j = k then mu prm i l else 0 := by
  classical
  by_cases h : j = k
  · rw [ite_eq_left h]
    refine Subtype.ext ?_
    change muU prm i j * muU prm k l = muU prm i l
    rw [muU_mul, ite_eq_left h]
  · rw [ite_eq_right h]
    refine Subtype.ext ?_
    change muU prm i j * muU prm k l = 0
    rw [muU_mul, ite_eq_right h]

theorem mu_ne_zero (i j : ℕ) : mu prm i j ≠ 0 := fun h =>
  muU_ne_zero i j (congrArg Subtype.val h)

end R_80

end DartLean
