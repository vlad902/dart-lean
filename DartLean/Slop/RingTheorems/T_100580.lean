module

public import DartLean.Slop.Valuation.ValuationHelpers
public import DartLean.Slop.RingProperties.P_172.Def
public import DartLean.Slop.RingProperties.P_131.Def
public import DartLean.Slop.RingProperties.P_145.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100580` — valuation domain ∧ catenary ⟹ Goldman domain

**Proof.**  Let `V` be a valuation domain whose spectrum is catenary (`P_131`: between any two
comparable primes there is a saturated chain, and all such chains have equal length).  If `V`
has no nonzero prime it is a field, hence Goldman.  Otherwise pick a nonzero prime `P`; the
existence clause of `P_131` gives a saturated chain `(0) = s₀ ⋖ s₁ ⋖ ⋯ ⋖ sₙ = P` with `n ≥ 1`.
Since the primes of `V` are totally ordered, a nonzero prime `Q ⊉ s₁` would satisfy
`(0) < Q < s₁`, contradicting `(0) ⋖ s₁`; so `s₁` is the smallest nonzero prime and any
`u ∈ s₁ ∖ 0` lies in every nonzero prime, which makes `V[u⁻¹]` the fraction field
(`ValuationHelpers.P_145_of_isCatenaryOrder`).

Only the *existence* clause of `P_131`, and only for the pair `(0) ⊆ P`, is used.  The converse
fails: a valuation domain whose primes are `0 ⊂ P₁ ⊂ P₂ ⊂ ⋯ ⊂ ⋃ Pᵢ = 𝔪` is Goldman (`P₁` is the
smallest nonzero prime) but has no saturated chain from `(0)` to `𝔪`.  Folklore (cf.
I. Kaplansky, *Commutative Rings*, revised ed., University of Chicago Press, 1974, §1-3: a
valuation domain is a G-domain iff its nonzero primes have a smallest member); no published source
stating this rule is known, so `citation: []`.
-/

variable {R : Type u} [Ring R]

/-- **T_100580** (`0:172 ∧ 0:131 ⟹ 0:145`): *a catenary valuation domain is a Goldman domain.* -/
@[dart_ring_theorem]
theorem T_100580 : P_172 R ∧ P_131 R → P_145 R := by
  rintro ⟨⟨hc, ⟨_, hpre⟩, hdom⟩, ⟨_, hcat⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : ValuationRing R := { toPreValuationRing := hpre }
  exact ValuationHelpers.P_145_of_isCatenaryOrder hcat

end DartLean
