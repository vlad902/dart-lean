module

public import DartLean.Ring
public import Mathlib.Algebra.GroupWithZero.Idempotent
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

/-!
# Trivial extensions `R ⋉ M` of a *commutative* ring

Mathlib's `TrivSqZeroExt R M` needs `Module Rᵐᵒᵖ M` and `IsCentralScalar R M` on top of
`Module R M`, and derives neither from commutativity of `R`.  `oppositeModuleOfComm` supplies
them (as a `def`, so that it can be turned into an instance only for the concrete modules that
need it — making it a global instance would be intrusive).

Two facts about `R ⋉ M` that need nothing beyond `R` being a domain:

* `idempotents_trivSqZeroExt` — the idempotents of `R ⋉ M` are exactly `{0, 1}`.  No hypothesis
  on `M` at all (in particular no torsion-freeness): `(a, m)² = (a², 2•(a•m))`, so `a ∈ {0,1}`,
  and `a = 1` forces `2 • m = m`, i.e. `m = 0`.
* `not_isReduced_trivSqZeroExt` — `R ⋉ M` is never reduced when `M ≠ 0`, since `inr m` squares
  to zero.
-/

noncomputable section

namespace DartLean

open TrivSqZeroExt

/-- For a commutative ring `R`, an `R`-module is an `Rᵐᵒᵖ`-module through `R ≃+* Rᵐᵒᵖ`.
A `def`, to be promoted to an instance only where needed. -/
@[instance_reducible]
def oppositeModuleOfComm (R : Type*) (M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    Module Rᵐᵒᵖ M :=
  Module.compHom M ((RingEquiv.toOpposite R).symm.toRingHom)

section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsCentralScalar R M]

/-- `inr m` squares to zero, hence is nilpotent. -/
theorem isNilpotent_inr (m : M) : IsNilpotent (inr m : TrivSqZeroExt R M) :=
  ⟨2, by rw [pow_two, inr_mul_inr]⟩

/-- `R ⋉ M` is not reduced as soon as `M ≠ 0`. -/
theorem not_isReduced_trivSqZeroExt {m : M} (hm : m ≠ 0) :
    ¬ IsReduced (TrivSqZeroExt R M) := by
  intro h
  have := h.eq_zero _ (isNilpotent_inr (R := R) m)
  exact hm (by simpa using congrArg TrivSqZeroExt.snd this)

variable [IsDomain R]

/-- **The idempotents of `R ⋉ M` are `{0, 1}`** for any domain `R` and any module `M`. -/
theorem idempotents_trivSqZeroExt : idempotents (TrivSqZeroExt R M) = {0, 1} := by
  ext e
  constructor
  · intro (he : e * e = e)
    have hfst : e.fst * e.fst = e.fst := congrArg TrivSqZeroExt.fst he
    have hsnd : e.fst • e.snd + MulOpposite.op e.fst • e.snd = e.snd :=
      congrArg TrivSqZeroExt.snd he
    rw [op_smul_eq_smul] at hsnd
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp hfst with h0 | h1
    · left
      refine TrivSqZeroExt.ext h0 ?_
      rw [h0] at hsnd
      simpa using hsnd.symm
    · right
      refine TrivSqZeroExt.ext (by simpa using h1) ?_
      rw [h1, one_smul] at hsnd
      have : e.snd = 0 := by
        have h2 : e.snd + e.snd = e.snd + 0 := by rw [hsnd, add_zero]
        exact add_left_cancel h2
      simpa using this
  · rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

end

end DartLean
