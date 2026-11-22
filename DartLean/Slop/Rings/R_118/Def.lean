module

public import DartLean.Slop.Rings.R_118.ParamNonempty

@[expose] public section

namespace DartLean

/-! # `RING_000118`: a simple, left principal, right non-Noetherian domain

DaRT's description (`CITE_000710` = P. M. Cohn, *A construction of simple principal right ideal
domains*, Proc. Amer. Math. Soc. **66** (1977) 217–222, §5 p. 221): let `A = ℚ⟨x_{i,j} : i, j ∈ ℕ⟩` be the free algebra,
`α(x_{ij}) = x_{i+1,j}`, `δ(x_{ij}) = x_{i,j+1}`, and `D` the division ring of fractions of `A`
(the free field).  `α` and `δ` extend to `D`, `αδ = δα`, `α` is not onto and `δ` is not inner,
and the ring is the **opposite** of `D[t; α, δ]` with `c t := t α(c) + δ(c)`.

## The identification with `R_118`

Passing to the opposite turns DaRT's right-convention ring over `D` into a left-convention one
over `Dᵒᵖ`: in `D[t; α, δ]ᵒᵖ` one has `t ∗ c = α(c) ∗ t + δ(c)`, the coefficients multiply as in
`Dᵒᵖ`, and DaRT's `δ`, which satisfies `δ(ab) = δ(a)α(b) + aδ(b)` on `D`, is a left
`α`-derivation of `Dᵒᵖ`.  So DaRT's ring is the left-convention Ore extension `Dᵒᵖ[t; α, δ]`,
the repo's `R_118.Gen` (`t a = α(a) t + δ(a)`) at the witness `R_118.Param.cohnOp`:

* `K = Dᵒᵖ`, the opposite of the free field `D = 𝔉(ℚ⟨x_{ij}⟩)` (`FreeField.fullLoc`), which is a
  universal field of fractions of `ℚ⟨x_{ij}⟩` via `r ↦ op (ι (reverse r))`
  (`isUniversalFieldOfFractions_cohnOp`, from `FreeField.IsUniversalFieldOfFractions.op`); since
  word reversal fixes every `x_{ij}`, the generators go to `op x_{ij}` (`cohnOpEmbedding_x`);
* `α`, `δ` the extensions to `Dᵒᵖ` of `α(x_{ij}) = x_{i+1,j}` and `δ(x_{ij}) = x_{i,j+1}`
  (`Witness.alphaK_ι_x`, `Witness.deltaK_ι_x`).  A ring endomorphism, resp. an `α`-derivation,
  of a universal field of fractions is determined by its values on the generators, so these are
  DaRT's `α` and `δ`.
-/

/-- **`RING_000118`**: Cohn's simple, left principal, right non-Noetherian domain, DaRT's
`D[t; α, δ]ᵒᵖ` over the free field `D = 𝔉(ℚ⟨x_{ij}⟩)`, written as the left-convention Ore
extension `Dᵒᵖ[t; α, δ]` (`t a = α(a) t + δ(a)`), with `α(x_{ij}) = x_{i+1,j}`,
`δ(x_{ij}) = x_{i,j+1}`. -/
@[implicit_reducible]
def R_118 : Type := R_118.Gen R_118.Param.cohnOp

noncomputable instance : Ring R_118 := inferInstanceAs (Ring (R_118.Gen R_118.Param.cohnOp))

instance : Nontrivial R_118 := inferInstanceAs (Nontrivial (R_118.Gen R_118.Param.cohnOp))

instance : IsDomain R_118 := inferInstanceAs (IsDomain (R_118.Gen R_118.Param.cohnOp))

attribute [dart_ring] R_118

end DartLean
