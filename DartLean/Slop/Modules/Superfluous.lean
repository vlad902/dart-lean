module

public import TauCeti.Algebra.Module.Submodule.Superfluous
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD

@[expose] public section

namespace DartLean

universe u v w

/-! # Superfluous (small) submodules: relative form and T-nilpotent Nakayama

Superfluous (= *small*) submodules are `TauCeti.IsSuperfluous` (`N ⊔ K = ⊤ → K = ⊤`), with its
lattice calculus (`mono`, `sup`, `map`, `eq_bot_of_isCompl`, `le_coatom`, `le_jacobson`) and
`TauCeti.isSuperfluous_jacobson`.  See Lam, *A First Course in Noncommutative Rings* (2nd ed.,
GTM 131), §24, (24.1)–(24.4).  This file adds:

* `IsSuperfluousIn N D`, superfluity inside a submodule `D`, and `IsSuperfluousIn.isSuperfluous`;
* `isSuperfluous_jacobson_smul_top` (Nakayama, finitely generated / coatomic `M`);
* `TauCeti.IsLeftTNilpotent.isSuperfluous_smul_top` (arbitrary `M`, left T-nilpotent ideal) is
  used directly from Tau Ceti; see `DartLean/Slop/Radicals/TNilpotent.lean`.
-/

section Defs

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- `N` is **superfluous in** `D`, for `N ≤ D ≤ M`, stated without passing to `Submodule R D`
(exactly as `IsEssentialIn` in `DartLean/Slop/Injectivity/Essential.lean` does for essentiality): the
submodules of `D` are the `K ≤ D`, and joins and tops computed in `D` agree with the ones
computed in `M`. -/
def IsSuperfluousIn (N D : Submodule R M) : Prop :=
  N ≤ D ∧ ∀ K : Submodule R M, K ≤ D → N ⊔ K = D → K = D

theorem IsSuperfluousIn.le {N D : Submodule R M} (h : IsSuperfluousIn N D) : N ≤ D := h.1

/-- Superfluity is inherited *upwards*: if `N` is superfluous in a submodule `D` of `M`, then it
is superfluous in `M`.  Lam, *FCNR*, (24.2)(4).

The converse fails: `ℤ` is superfluous in `ℚ` as a `ℤ`-module but is not superfluous in itself. -/
theorem IsSuperfluousIn.isSuperfluous {N D : Submodule R M} (h : IsSuperfluousIn N D) :
    TauCeti.IsSuperfluous N := by
  refine TauCeti.isSuperfluous_iff.mpr fun K hK => ?_
  have hD : K ⊓ D = D := by
    refine h.2 (K ⊓ D) inf_le_right ?_
    rw [← sup_inf_assoc_of_le _ h.le, hK, top_inf_eq]
  have : N ≤ K := h.le.trans (by rw [← hD]; exact inf_le_left)
  rw [← hK, sup_eq_right.mpr this]

end Defs

section Jacobson

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- **Nakayama, superfluous form.**  For a finitely generated (more generally, coatomic) module,
`J(R) · M` is superfluous in `M`.  Lam, *FCNR*, (24.2)(2), finitely generated case. -/
theorem isSuperfluous_jacobson_smul_top [IsCoatomic (Submodule R M)] :
    TauCeti.IsSuperfluous ((Ring.jacobson R) • (⊤ : Submodule R M)) :=
  TauCeti.isSuperfluous_jacobson.mono (Ring.jacobson_smul_top_le R M)

end Jacobson

end DartLean
