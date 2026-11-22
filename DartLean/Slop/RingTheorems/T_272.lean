module

public import DartLean.RingProperties.P_5.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.Injectivity.OsofskySmith
public import DartLean.Slop.RingTheorems.T_274

import Mathlib.RingTheory.SimpleModule.InjectiveProjective

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Forward half of `LOG_000272`: a semisimple ring is hereditary and self-injective.

Over a semisimple ring every module is both projective and injective, so in particular every
(left) ideal is projective (`P_70`) and `R` is injective over itself (`P_80`). -/
theorem T_272_forward : P_5 R → P_70.left R ∧ P_80.left R := by
  dsimp [P_5, P_70, P_80]
  intro h
  exact ⟨fun I => Module.projective_of_isSemisimpleRing R I,
    Module.injective_of_isSemisimpleRing R R⟩

/-- **The backward half of `LOG_000272`, given finite uniform dimension.**

A left hereditary, left self-injective ring *of finite uniform dimension* (`P_85`) is semisimple.
This is everything in Lam, *Lectures on Modules and Rings* (GTM 189), Theorem (7.52)(2) except
the appeal to Osofsky's theorem (6.47); that last input is supplied by
`hasFiniteUniformDimension_of_hereditary_of_selfInjective`
(`DartLean/Slop/Injectivity/OsofskySmith.lean`), which proves Osofsky–Smith, *J. Algebra* **139** (1991),
Theorem 1.  The three elementary steps assembled here are:

* hereditary + self-injective ⟹ every cyclic module is injective (Lam (3.22)) ⟹ `R` is von
  Neumann regular (Lam's remark after (6.47)) — `isVonNeumannRegular_of_hereditary_of_selfInjective`
  in `DartLean/Slop/Injectivity/HereditaryInjective.lean`;
* hereditary + finite uniform dimension ⟹ left noetherian — Sandomierski's theorem, which is
  exactly `T_274_mirror`;
* noetherian + von Neumann regular ⟹ semisimple —
  `isSemisimpleRing_of_isNoetherianRing_of_vonNeumannRegular`.

So the *entire* residue of `T_272` is the finite-uniform-dimension hypothesis, which
`DartLean/Slop/Injectivity/OsofskySmith.lean` discharges. -/
theorem T_272_backward_of_finiteUniformDimension
    (hdim : P_85.left R) (hher : P_70.left R) (hinj : P_80.left R) : P_5 R := by
  have hreg : IsVonNeumannRegular R :=
    isVonNeumannRegular_of_hereditary_of_selfInjective hher hinj
  have hnoeth : IsNoetherianRing R := T_274_mirror ⟨hdim, hher⟩
  exact isSemisimpleRing_of_isNoetherianRing_of_vonNeumannRegular hreg

/-- `LOG_000272`: "ring is semisimple ⟺ ring is hereditary on the right AND ring is
self-injective on the right".

Per this repo's convention the one-sided properties are formalized left-handed (`P_70.left`,
`P_80.left`); DART puts *both* conclusions on the same side (side code `3` on each), so mirroring
is uniform and harmless: `P_5` is symmetric and the statement is for all `R`, so DART's
right-handed sentence is this theorem at `Rᵐᵒᵖ`.

The `←` direction is **Lam (7.52)(2)**, "a one-sided hereditary one-sided self-injective ring is
semisimple".  It is proved via `T_272_backward_of_finiteUniformDimension` together with the
finite-uniform-dimension input `hasFiniteUniformDimension_of_hereditary_of_selfInjective`, i.e.
**Osofsky's theorem** (Lam (6.47)), formalized in `DartLean/Slop/Injectivity/OsofskySmith.lean` following
Osofsky–Smith, *"Cyclic modules whose quotients have all complement submodules direct summands"*,
J. Algebra **139** (1991) 342–354, Theorem 1. -/
@[dart_ring_theorem]
theorem T_272 : P_5 R ↔ P_70.left R ∧ P_80.left R := by
  refine ⟨T_272_forward, fun ⟨hher, hinj⟩ ↦ T_272_backward_of_finiteUniformDimension ?_ hher hinj⟩
  -- ⊢ `P_85.left R`, i.e. `¬ ∃ f : ℕ → Submodule R R, (∀ n, f n ≠ ⊥) ∧ iSupIndep f`:
  -- `R` has finite uniform dimension.  This is Osofsky's theorem (Lam (6.47)), proved from
  -- Osofsky–Smith, *J. Algebra* **139** (1991), Theorem 1, in `DartLean/Slop/Injectivity/OsofskySmith.lean`.
  exact hasFiniteUniformDimension_of_hereditary_of_selfInjective hher hinj

end DartLean
