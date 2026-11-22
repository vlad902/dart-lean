module

public import DartLean.Slop.Valuation.DVRRefutations
public import DartLean.Slop.RingProperties.P_22.Def
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

universe u

namespace DartLean

/-! # `T_100493` — a ring with nil Jacobson radical is not a DVR

**Citation:** H. Matsumura, *Commutative Ring Theory*, §11, Theorem 11.1 and its proof
(`T_100493/CITE.yaml`): a DVR is a principal ideal domain whose maximal ideal is `tR` for a
uniformising element `t` (nonzero, not a unit).

Proof: a uniformizer `ϖ` lies in the maximal ideal `= J(R)`, is nonzero, and in a domain a
nonzero element is not nilpotent.

**What the proof uses:** only "commutative domain with a nonzero element of `J(R)`"; the same
argument refutes `P_161` (complete DVR), which DaRT already gets from `P_161 ⟹ P_160`. -/

variable {R : Type u} [Ring R]

/-- **T_100493** (DaRT side codes `0 ⟹ ¬0`): a ring whose Jacobson radical is nil is not a DVR. -/
@[dart_ring_theorem]
theorem T_100493 : P_22 R → ¬ P_160 R := by
  intro h22 h160
  obtain ⟨-, hdom, ϖ, hϖ0, -, hJ⟩ := DVRRef.of_P_160 h160
  have hmem : ϖ ∈ Ring.jacobson R :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr hJ
  obtain ⟨n, hn⟩ := h22 ϖ hmem
  induction n with
  | zero => exact hϖ0 (by simpa using congrArg (ϖ * ·) hn)
  | succ n ih =>
    rw [pow_succ] at hn
    rcases hdom _ _ hn with h | h
    · exact ih h
    · exact hϖ0 h

end DartLean
