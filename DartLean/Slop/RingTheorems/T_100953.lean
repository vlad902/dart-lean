module

public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.RingProperties.P_83.Def

import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

universe u

namespace DartLean

/-! # `T_100953` — Rickart ∧ co-Hopfian (same side) ⟹ `I₀`

**Proof** (left-handed, matching the Lean definitions).  Let `I` be a left ideal with
`I ⊄ J(R)` and pick `a ∈ I ∖ J(R)`.

1. Since `a ∉ J(R)` there is `y` with `b := 1 + y a` not a unit.
2. Left co-Hopfian (contrapositive): the left annihilator `l(b)` is nonzero.
3. Left Rickart: `l(b) ⊕ p = R`.  Write `1 = e + f` with `e ∈ l(b)`, `f ∈ p`.  Then `e` is
   idempotent and `z = z e` for every `z ∈ l(b)`, so `e ≠ 0`.
4. `e b = 0` gives `e = -(e y) a ∈ R a ⊆ I`.

Only "every nonzero `l(b)` contains a nonzero idempotent" is used from Rickart.  This is the
project's own proof; no literature source was found. -/

namespace RickartCoHopfian

variable {R : Type u} [Ring R]

/-- If a left ideal `K` has a complement and contains a nonzero element, it contains a nonzero
idempotent `e` with `z * e = z` for all `z ∈ K`. -/
theorem exists_idempotent_of_isCompl {K p : Submodule R R} (hc : IsCompl K p) {z : R}
    (hz : z ∈ K) (hz0 : z ≠ 0) : ∃ e ∈ K, IsIdempotentElem e ∧ e ≠ 0 := by
  have h1 : (1 : R) ∈ K ⊔ p := hc.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp h1
  -- `x ∈ K` implies `x * f = 0`.
  have hkill : ∀ x ∈ K, x * f = 0 := by
    intro x hx
    have hxf : x * f = x - x * e := by
      have : f = 1 - e := by rw [← hef]; abel
      rw [this, mul_sub, mul_one]
    have hK : x * f ∈ K := hxf ▸ K.sub_mem hx (K.smul_mem x he)
    have hp : x * f ∈ p := p.smul_mem x hf
    have : x * f ∈ K ⊓ p := ⟨hK, hp⟩
    rw [hc.inf_eq_bot] at this
    simpa using this
  have hxe : ∀ x ∈ K, x * e = x := by
    intro x hx
    have : x = x * e + x * f := by rw [← mul_add, hef, mul_one]
    rw [hkill x hx, add_zero] at this
    exact this.symm
  refine ⟨e, he, hxe e he, ?_⟩
  rintro rfl
  exact hz0 (by simpa using (hxe z hz).symm)

/-- **Core of T_100953.** -/
theorem p48 (h72 : P_72.toPred R) (h83 : P_83.toPred R) : P_48.toPred R := by
  intro I hI
  obtain ⟨a, haI, haJ⟩ : ∃ a ∈ I, a ∉ Ring.jacobson R := by
    by_contra hc
    push Not at hc
    exact hI hc
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left] at haJ
  push Not at haJ
  obtain ⟨y, hy⟩ := haJ
  set b := 1 + y * a with hb
  obtain ⟨z, hzb, hz0⟩ : ∃ z : R, z * b = 0 ∧ z ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hy (h83 b hc)
  obtain ⟨p, hp⟩ := h72 b
  obtain ⟨e, he, hee, he0⟩ := exists_idempotent_of_isCompl hp (z := z)
    (by simpa [LinearMap.mem_ker] using hzb) hz0
  have heb : e * b = 0 := by simpa [LinearMap.mem_ker] using he
  refine ⟨e, ?_, hee, he0⟩
  have : e = -(e * y) * a := by
    have : e + e * y * a = 0 := by rw [← heb, hb]; noncomm_ring
    rw [neg_mul, eq_neg_iff_add_eq_zero, this]
  rw [this]
  exact I.smul_mem _ haI

end RickartCoHopfian

variable {R : Type u} [Ring R]

/-- **T_100953** (matching `T_100953/LOG.yaml`, side codes `2:72 ∧ 2:83 ⟹ 0:48`):
*Rickart on the left ∧ co-Hopfian on the left ⟹ `I₀`.* -/
@[dart_ring_theorem]
theorem T_100953 : P_72.left R ∧ P_83.left R → P_48 R :=
  fun ⟨h72, h83⟩ => RickartCoHopfian.p48 h72 h83

/-- **T_100953, mirror** (side codes `3:72 ∧ 3:83 ⟹ 0:48`):
*Rickart on the right ∧ co-Hopfian on the right ⟹ `I₀`.* -/
theorem T_100953_right : P_72.right R ∧ P_83.right R → P_48 R := fun ⟨h72, h83⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_48).mpr (RickartCoHopfian.p48 h72 h83)

end DartLean
