module

public import DartLean.Slop.Distributive.McCoyRules

@[expose] public section

universe u

namespace DartLean

/-! # `T_100405` — an exchange ring that is left or right McCoy is quasi-duo

**Proof** (`ExchangeMcCoy.P_96_of_P_47_of_P_156` in `DartLean/Slop/Distributive/McCoyRules.lean`).  If `x ≠ 0` and
`x² = 0` in `R ⧸ J(R)`, Nicholson's exchange argument (W. K. Nicholson, *Lifting idempotents and
exchange rings*, Trans. Amer. Math. Soc. 229 (1977) 269–278: idempotents lift modulo `J`, and a
left ideal not inside `J` contains a nonzero idempotent) gives `ε = s x ≠ 0` idempotent with
`s = ε s`.  Then `u = s (1 - ε) ∈ ε R̄ (1 - ε)` has `u x = ε`, and with `h = x s ≠ 0`,
`(1 - h) s ∈ (1 - h) R̄ h` has `x (1 - h) s = h`.  Lifted to `R`, these violate left resp. right
McCoy by Camillo–Nielsen's Peirce trick (V. Camillo and P. P. Nielsen, *McCoy rings and
zero-divisors*, J. Pure Appl. Algebra 212 (2008) 599–615, Prop. 10.2).  So `R ⧸ J(R)` is reduced,
hence Abelian exchange and quasi-duo (`T_100161`), and quasi-duo lifts from `R ⧸ J(R)`.

The statement is exactly the entry.  The proof is simpler than the entry's sketch: it needs no
orthogonal pair of idempotents (one lifted idempotent per side suffices). -/

variable {R : Type u} [Ring R]

/-- **T_100405**: an exchange ring which is left or right McCoy is quasi-duo on both sides. -/
@[dart_ring_theorem]
theorem T_100405 :
    P_47 R ∧ (P_156.left R ∨ P_156.right R) → P_96.left R ∧ P_96.right R :=
  fun ⟨hex, hmc⟩ => ExchangeMcCoy.P_96_of_P_47_of_P_156 hex hmc

end DartLean
