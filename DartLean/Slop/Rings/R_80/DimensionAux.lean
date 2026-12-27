module

public import DartLean.Slop.Rings.R_80.Def
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.RingTheory.Idempotents
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-! ## `DIM_000002` (composition length): `R_80` has infinite length on both sides

DaRT's four finiteness conditions on `B = [[U, M], [N, V]]` only constrain how an operator acts
on inputs of the form `(u, 0)` (the `(1,1)` and `(2,1)` blocks, `RowFinite`/`FinEntries`); an
operator of the form `(x, y) ↦ (0, v y)`, for **any** `F`-linear `v : Y → Y`, acts as `0` on every
such input and so is unconstrained — it lies in `R_80.sub prm` for every `v` (`liftV_mem_sub`).
This embeds the *full* column-finite matrix ring `End_F(Y)` into `R_80 prm` via `liftV`, and the
diagonal elementary matrix units of `End_F(Y)` (`eY n`, reading off the `n`-th coordinate and
re-emitting it at row `n`) give an infinite family of pairwise orthogonal nonzero idempotents
inside `R_80 prm`, forcing it to be neither left- nor right-Noetherian
(`not_isNoetherianRing_of_orthogonalIdempotents`), hence of infinite composition length on both
sides (`length_self_eq_top_of_not_isNoetherianRing`). -/

namespace R_80

variable {prm : R_80.Param.{u}}

/-- The embedding `End_F(Y) ↪ End_F(Z) = E_80`, `v ↦ (x, y) ↦ (0, v y)`. -/
noncomputable def liftV (prm : R_80.Param.{u}) (v : Module.End (F_80 prm) (Y_80 prm)) :
    E_80 prm :=
  (LinearMap.inr (F_80 prm) (X_80 prm) (Y_80 prm)).comp
    (v.comp (LinearMap.snd (F_80 prm) (X_80 prm) (Y_80 prm)))

theorem liftV_apply (prm : R_80.Param.{u}) (v : Module.End (F_80 prm) (Y_80 prm))
    (x : X_80 prm) (y : Y_80 prm) : liftV prm v (x, y) = (0, v y) := by
  simp [liftV]

theorem liftV_fst_zero (prm : R_80.Param.{u}) (v : Module.End (F_80 prm) (Y_80 prm))
    (u : X_80 prm) : (liftV prm v (u, 0)).1 = 0 := by
  rw [liftV_apply]

theorem liftV_snd_zero (prm : R_80.Param.{u}) (v : Module.End (F_80 prm) (Y_80 prm))
    (u : X_80 prm) : (liftV prm v (u, 0)).2 = 0 := by
  rw [liftV_apply, map_zero]

theorem liftV_mul (prm : R_80.Param.{u}) (v w : Module.End (F_80 prm) (Y_80 prm)) :
    liftV prm (v * w) = liftV prm v * liftV prm w := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  rw [mul_apply_eq_comp, liftV_apply, liftV_apply, liftV_apply]
  rfl

theorem liftV_ne_zero (prm : R_80.Param.{u}) {v : Module.End (F_80 prm) (Y_80 prm)}
    (hv : v ≠ 0) : liftV prm v ≠ 0 := by
  intro h
  refine hv (LinearMap.ext fun y => ?_)
  have h2 := congrArg (fun (f : E_80 prm) => (f (0, y)).2) h
  simpa [liftV_apply] using h2

theorem liftV_zero (prm : R_80.Param.{u}) : liftV prm (0 : Module.End (F_80 prm) (Y_80 prm)) = 0 := by
  simp [liftV]

theorem liftV_mem_sub (prm : R_80.Param.{u}) (v : Module.End (F_80 prm) (Y_80 prm)) :
    liftV prm v ∈ sub prm :=
  ⟨fun _ => ⟨∅, fun u _ => by rw [liftV_fst_zero prm v u]; rfl⟩,
   ∅, ∅, fun u _ => liftV_snd_zero prm v u,
   fun u i _ => by rw [liftV_snd_zero prm v u]; rfl⟩

/-- The `(n, n)` elementary matrix unit of `End_F(Y)`. -/
noncomputable def eY (prm : R_80.Param.{u}) (n : ℕ) : Module.End (F_80 prm) (Y_80 prm) :=
  (Finsupp.lsingle n).comp (FunLike.evalLinearMap (F_80 prm) (Y_80 prm) n)

theorem eY_apply (prm : R_80.Param.{u}) (n : ℕ) (y : Y_80 prm) :
    eY prm n y = Finsupp.single n (y n) := rfl

theorem eY_mul (prm : R_80.Param.{u}) (i j : ℕ) :
    eY prm i * eY prm j = if i = j then eY prm i else 0 := by
  apply LinearMap.ext
  intro y
  simp only [mul_apply_eq_comp, eY_apply, Finsupp.single_apply]
  by_cases h : i = j
  · simp [h, eY_apply]
  · simp [h]

theorem eY_ne_zero (prm : R_80.Param.{u}) (n : ℕ) : eY prm n ≠ 0 := by
  intro h
  have h0 : eY prm n (Finsupp.single n (1 : F_80 prm)) = 0 := by rw [h]; rfl
  rw [eY_apply, Finsupp.single_eq_same] at h0
  have h1 : ((Finsupp.single n (1 : F_80 prm) : Y_80 prm)) n
      = (0 : Y_80 prm) n := congrArg (· n) h0
  simp only [Finsupp.single_eq_same, FunLike.coe_zero, Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- The diagonal family, lifted into `R_80 prm`. -/
noncomputable def eDiag (prm : R_80.Param.{u}) (n : ℕ) : R_80 prm :=
  ⟨liftV prm (eY prm n), liftV_mem_sub prm (eY prm n)⟩

theorem eDiag_orthogonalIdempotents (prm : R_80.Param.{u}) :
    OrthogonalIdempotents (eDiag prm) where
  idem n := Subtype.ext (by
    change liftV prm (eY prm n) * liftV prm (eY prm n) = liftV prm (eY prm n)
    rw [← liftV_mul, eY_mul]
    simp)
  ortho {i j} hij := Subtype.ext (by
    change liftV prm (eY prm i) * liftV prm (eY prm j) = 0
    rw [← liftV_mul, eY_mul]
    simp [hij, liftV_zero])

theorem eDiag_ne_zero (prm : R_80.Param.{u}) (n : ℕ) : eDiag prm n ≠ 0 := fun h =>
  liftV_ne_zero prm (eY_ne_zero prm n) (Subtype.ext_iff.mp h)

end R_80

end DartLean
