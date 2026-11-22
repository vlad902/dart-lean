module

public import DartLean.Slop.PI.PITNilpotent

@[expose] public section

universe u

namespace DartLean

/-! # `T_100210` — PI ring: the radical is right T-nilpotent iff left T-nilpotent

**Citation** (`T_100210/CITE.yaml`): V. T. Markov, *On B-rings with a polynomial identity*, Trudy
Sem. Petrovsk. **7** (1981) 232–238; Engl. transl. J. Soviet Math. **31** (1985) 3238–3242,
Proposition 1.7 (proof in §3): a ring without identity satisfying a polynomial identity is right
T-nilpotent iff it is left T-nilpotent; applied to the Jacobson radical, which inherits the
identity.

**Generalization.**  None in the statement (it is exactly the entry).  The core lemma
`PITNil.revNil_of_idxNil` is more general than Markov's: it needs only a multilinear identity with
the coefficient of `x₁⋯x_d` equal to `1` (Markov assumes all coefficients `±1`), holding on any
two-sided ideal `J` taken modulo any two-sided ideal `K`. -/

variable {R : Type u} [Ring R]

/-- In a PI ring (`PROP_000051`) the Jacobson radical is right T-nilpotent iff it is left
T-nilpotent (`PROP_000097` right ⟺ left). -/
theorem T_100210_iff :
    P_51 R ∧ P_97.right R ↔ P_51 R ∧ P_97.left R :=
  and_congr_right_iff.mpr fun hPI => P_97_right_iff_left_of_P_51 hPI

/-- **T_100210**: in a PI ring (`PROP_000051`) whose Jacobson radical is right T-nilpotent, it is
left T-nilpotent (`PROP_000097`); the converse is its mirror, see `T_100210_iff`. -/
@[dart_ring_theorem]
theorem T_100210 : P_51 R ∧ P_97.right R → P_97.left R := fun h =>
  (T_100210_iff.mp h).2

end DartLean
