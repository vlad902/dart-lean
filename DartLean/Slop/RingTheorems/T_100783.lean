module

public import DartLean.Slop.RingProperties.P_16.Def
public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.RingProperties.P_76.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100783` — fully semiprime ∧ uniserial ring (L) ⟹ fully prime

**Source.**  W. D. Blair, H. Tsutsui, *Fully prime rings*, Comm. Algebra 22 (1994) 5389–5400,
Theorem 1.2: a ring is fully prime iff it is fully idempotent (every ideal `I` has `I² = I`) and
its ideals are totally ordered.  Fully idempotent = fully semiprime is R. C. Courter, *Rings all of
whose factor rings are semi-prime*, Canad. Math. Bull. 12 (1969) 417–426; a uniserial ring (L)
has its left ideals, hence its two-sided ideals, totally ordered.

**Proof formalized (elementwise, no idempotence needed).**  Let `P` be a proper ideal and
`a R b ⊆ P`.  `R/P` is semiprime, so first `b R a ⊆ P`: for `x = b r a`,
`x t x = (b r)(a t b)(r a) ∈ P`.  Uniserial (L) makes the principal left ideals `R a`, `R b`
comparable.  If `a = s b` then `a r a = a (r s) b ∈ P` for all `r`, so `a ∈ P`; if `b = s a` then
`b r b = b (r s) a ∈ P`, so `b ∈ P`.

**Strengthening.**  `fullyPrime_of_chain` only needs that for all `a b`, `a ∈ R b` or `b ∈ R a`
(principal left ideals form a chain); no `Nontrivial` hypothesis is used.
-/

namespace FullyPrimeChain

variable {R : Type u} [Ring R]

/-- **Core of T_100783.**  A fully semiprime ring whose principal left ideals form a chain is fully
prime. -/
theorem fullyPrime_of_chain (hsp : P_16 R)
    (hch : ∀ a b : R, (∃ s, s * b = a) ∨ (∃ s, s * a = b)) : P_17 R := by
  intro I hI
  rw [prime_quotient_iff]
  have hs := (semiprime_quotient_iff I).mp (hsp I hI)
  intro a b hab
  have hba : ∀ r, b * r * a ∈ I := fun r ↦ hs _ fun t ↦ by
    have := I.mul_mem_right _ (r * a) (I.mul_mem_left (b * r) _ (hab t))
    convert this using 1
    simp only [mul_assoc]
  rcases hch a b with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · left
    refine hs _ fun r ↦ ?_
    convert hab (r * s) using 1
    simp only [mul_assoc]
  · right
    refine hs _ fun r ↦ ?_
    convert hba (r * s) using 1
    simp only [mul_assoc]

/-- Uniserial (L) makes principal left ideals comparable. -/
theorem chain_of_P_76 (h : P_76.toPred R) (a b : R) : (∃ s, s * b = a) ∨ (∃ s, s * a = b) := by
  rcases h (Ideal.span {a}) (Ideal.span {b}) with hle | hle
  · exact Or.inl (Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self a)))
  · exact Or.inr (Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self b)))

end FullyPrimeChain

open FullyPrimeChain

variable {R : Type u} [Ring R]

/-- **T_100783** (matching `T_100783/LOG.yaml`, side codes `0:16 ∧ 2:76 ⟹ 0:17`): *fully semiprime ∧
uniserial ring on the left ⟹ fully prime.* -/
@[dart_ring_theorem]
theorem T_100783 : P_16 R ∧ P_76.left R → P_17 R :=
  fun ⟨hsp, h⟩ ↦ fullyPrime_of_chain hsp (chain_of_P_76 h)

/-- **T_100783, mirror** (side codes `0:16 ∧ 3:76 ⟹ 0:17`). -/
theorem T_100783_right : P_16 R ∧ P_76.right R → P_17 R := fun ⟨hsp, h⟩ ↦
  (SymmetricRingProperty.symmetric_iff' R P_17).mpr
    (fullyPrime_of_chain ((SymmetricRingProperty.symmetric_iff' R P_16).mp hsp)
      (chain_of_P_76 h))

end DartLean
