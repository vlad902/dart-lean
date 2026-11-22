module

public import DartLean.Slop.EventuallyToeplitz.SterS
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Field.ZMod
public import DartLean.Attributes

@[expose] public section

namespace DartLean

universe u

/-! # DART `RING_000067`: Šter's clean ring with non-clean corner rings

DaRT's description, verbatim:

> Construct `R₇₀` [as Šter describes](expanded-details `RING_000070`) using a field `F` of
> characteristic `2`.  Let `T` be the subrng of `ω × ω` matrices over `R₇₀` which have only
> finitely many nonzero entries.  The ring `R = T + F ⊆ M_ω(R₇₀)` is Šter's ring.

(J. Šter, *Corner rings of a clean ring need not be clean*, Comm. Algebra **40** (2012)
1595–1604 = `CITE_000098`, Example 3.4; `RING_000070` is
his Example 3.1.)

`F` is a free parameter, so `R_67` is an explicit function of `R_67.Param`, the type of fields of
characteristic `2`; every cell below is stated for an arbitrary `prm`.  **The characteristic-2
hypothesis is genuine** (Šter needs `−1 = 1` in his Example 3.4), which is why
this cannot reuse the repo's `RING_000070`, built over `ℚ`: `R_70F` below is the *same
construction over `F`*, namely `SterS.sub F F` (`DartLean/Slop/EventuallyToeplitz/SterS.lean`), Šter's `S(A, F)` at `A = F`
— the paper's own remark that `S(F, F)` is Bergman's ring as in his Example 3.1.

## Reading of the description

* `M_ω(R₇₀)` is the ring of **column-finite** `ω × ω` matrices over `R₇₀` — the only reading
  under which `M_ω` is a ring, and Šter's own convention for `M_ℕ(·)`.  It is
  `Module.End (R₇₀)ᵐᵒᵖ (ℕ →₀ R₇₀)` here (`SterS.E`).
* `T` is the (non-unital) set of matrices with finitely many nonzero entries: `SterS.FinEntries`.
* `F ⊆ M_ω(R₇₀)` is the scalar copy: `λ ↦ λ·1_{R₇₀}·1_{M_ω}`, i.e. `kappa_67` below, the
  composite of the two scalar-matrix embeddings `SterS.diagHom`.  The sum `T + F` is direct
  (a nonzero scalar matrix has infinitely many nonzero entries), though nothing below needs that.
-/

/-- DaRT's free parameter for `RING_000067`: a field `F` of characteristic `2`. -/
structure R_67.Param where
  /-- The base field. -/
  F : Type u
  [field : Field F]
  [char : CharP F 2]

attribute [instance] R_67.Param.field R_67.Param.char

/-- Vacuity guard: an empty `Param` would make every cell about `R_67` vacuously true.  Witness:
`𝔽₂`, lifted into `Type u`. -/
instance R_67.Param.nonempty : Nonempty R_67.Param.{u} := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨{ F := ULift.{u} (ZMod 2) }⟩

/-- The base field `F`, of characteristic `2`. -/
abbrev F_67 (prm : R_67.Param.{u}) : Type u := prm.F

/-- **`RING_000070` over `F`**: Šter's `S(F, F)`, the column-finite `ω × ω` matrices over `F`
with an eventually-Toeplitz tail. -/
noncomputable abbrev R_70F (prm : R_67.Param.{u}) : Type u :=
  ↥(SterS.sub (F_67 prm) (F_67 prm))

namespace R_67

/-- `F ⊆ R₇₀` as the scalar matrices. -/
noncomputable def cF (prm : R_67.Param.{u}) : F_67 prm →+* R_70F prm :=
  (SterS.diagHom).codRestrict (SterS.sub (F_67 prm) (F_67 prm)) fun lam => by
    refine ⟨⟨0, fun i j _ => ?_⟩, ⟨0, fun i j _ => ?_⟩⟩
    · rw [SterS.diagHom_apply, SterS.entry_diag, SterS.entry_diag]
      simp
    · exact ⟨SterS.entry (SterS.diag lam) i j, rfl⟩

/-- `F ⊆ M_ω(R₇₀)`: the composite of the two scalar-matrix embeddings. -/
noncomputable def kappa (prm : R_67.Param.{u}) : F_67 prm →+* SterS.E (R_70F prm) :=
  (SterS.diagHom).comp (cF prm)

theorem kappa_eq {prm : R_67.Param.{u}} (lam : F_67 prm) :
    kappa prm lam = SterS.diag (cF prm lam) := rfl

/-- **DaRT's `RING_000067`** as a subring of `M_ω(R₇₀)`: `R = T + F`. -/
noncomputable def sub (prm : R_67.Param.{u}) : Subring (SterS.E (R_70F prm)) where
  carrier := {x | ∃ (lam : F_67 prm) (N : SterS.E (R_70F prm)), SterS.FinEntries N ∧
    x = kappa prm lam + N}
  one_mem' := ⟨1, 0, SterS.finEntries_zero, by rw [map_one, add_zero]⟩
  zero_mem' := ⟨0, 0, SterS.finEntries_zero, by rw [map_zero, add_zero]⟩
  add_mem' := by
    rintro _ _ ⟨a, M, hM, rfl⟩ ⟨b, N, hN, rfl⟩
    exact ⟨a + b, M + N, hM.add hN, by rw [map_add]; abel⟩
  neg_mem' := by
    rintro _ ⟨a, M, hM, rfl⟩
    exact ⟨-a, -M, hM.neg, by rw [map_neg]; abel⟩
  mul_mem' := by
    rintro _ _ ⟨a, M, hM, rfl⟩ ⟨b, N, hN, rfl⟩
    refine ⟨a * b, kappa prm a * N + M * kappa prm b + M * N, ?_, ?_⟩
    · rw [kappa_eq, kappa_eq]
      exact ((hN.diag_mul _).add (hM.mul_diag _)).add (hM.mul hN)
    · rw [map_mul]
      noncomm_ring

theorem mem_sub {prm : R_67.Param.{u}} {x : SterS.E (R_70F prm)} :
    x ∈ sub prm ↔ ∃ (lam : F_67 prm) (N : SterS.E (R_70F prm)), SterS.FinEntries N ∧
      x = kappa prm lam + N := Iff.rfl

end R_67

/-- **DART `RING_000067`**: Šter's clean ring whose corner rings need not be clean,
`R = T + F ⊆ M_ω(R₇₀)` with `R₇₀` built over a field of characteristic `2`. -/
@[implicit_reducible]
noncomputable def R_67 (prm : R_67.Param.{u}) : Type u := ↥(R_67.sub prm)

noncomputable instance (prm : R_67.Param.{u}) : Ring (R_67 prm) :=
  inferInstanceAs (Ring ↥(R_67.sub prm))

instance (prm : R_67.Param.{u}) : Nontrivial (R_67 prm) :=
  inferInstanceAs (Nontrivial ↥(R_67.sub prm))

attribute [dart_ring] R_67

end DartLean
