module

public import DartLean.Slop.Injectivity.FIInjectiveSemilocal

@[expose] public section

universe u

namespace DartLean

/-! # `T_100627` — a semilocal ring that is FI-injective on both sides is semiperfect

**No citation.**  The argument is original to this project; a web search and a search of
Nicholson–Yousif, *Quasi-Frobenius Rings* (CUP 2003) found no prior statement.  The formalization
(`FISemilocal.p25`, left-handed) proves that `R` is **semipotent** and then uses Nicholson's
criterion (semipotent ∧ `R ⧸ J` Artinian ⟹ idempotents lift,
`idempotentsLiftModJacobson_of_isSemipotentRing`):

* `J = Z_l = Z_r` (FI ⟹ P-injective, Nicholson–Yousif Thm 5.14).
* **Shift** (`exists_shift_of_not_mem`): for `a ∉ J`, left FI applied to `K ⊕ R b → R b`
  (`R b ∩ l(a) = 0`, `K ⊇ l(a)` maximal) gives `c ∈ a R` with `c̄` a nonzero idempotent,
  `l(c) = l(c²)` and `R c²` essential in `R c`.  The mirror (right FI) applied to `c` gives
  `d ∈ R c` with `d̄` a nonzero idempotent and `r(d) = r(d²)`.
* **Minimality**: choosing `ā` a primitive idempotent of the semisimple ring `R̄` inside `R̄ x̄`
  forces `c̄ d̄ = c̄`.
* **Lemma B** (`exists_idem`, a `Z_l`-perturbation argument): then also `l(d) = l(d²)`, so
  `d = u d² = d² v` and `g = u d` is an idempotent with `ḡ = d̄`.
* **Corner lift** (`exists_idem_of_corner`): `c g` and `g d a` relate `c̄ ā ≠ 0` to `ḡ`, giving a
  nonzero idempotent in `R a ⊆ R x`.

Neither hypothesis can be dropped from one side by this proof: the shift uses left FI and the
mirror shift right FI. -/

variable {R : Type u} [Ring R]

/-- **T_100627** (side codes `0:24 ∧ 1:108 ⟹ 0:25`): *semilocal ∧ FI-injective (left and right) ⟹
semiperfect*. -/
@[dart_ring_theorem]
theorem T_100627 : P_24 R ∧ P_108.left R ∧ P_108.right R → P_25 R := fun ⟨h24, hL, hR⟩ =>
  FISemilocal.p25 h24 hL hR

end DartLean
