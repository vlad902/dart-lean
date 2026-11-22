module

public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.Annihilators.PIRNilDomain
public import DartLean.Slop.RingProperties.P_156.Meta

@[expose] public section

universe u

namespace DartLean

/-! # `T_100733` — NI ∧ principal ideal ring (left) ⟹ McCoy (left)

**Proof.**  Elementary, no literature source (DaRT's publications were searched).
1. *Decomposition* (`PIRNIDecomposition.exists_decomposition`).  `R ≃+* ∏ R ⧸ I i` with each
   factor a left principal ideal ring carrying a nilpotent completely prime ideal `Q`.  A finite
   product of left McCoy rings is left McCoy (`MP_5_P_156`).
2. *Local case* (`PIRNilDomain.P_156_left`).  Right multiplication by `a ∉ Q` is injective on
   `Qᵏ / Qᵏ⁺¹` (`PIRNilDomain.mem_of_mul_mem`).  If `f g = 0` with `g ∉ Q[x]`, the top coefficient
   of `f` outside `Qᵏ⁺¹` (`k` the level of `f`) times the top coefficient of `g` outside `Q`
   survives in `Qᵏ / Qᵏ⁺¹`, so `f g ≠ 0`.  Hence `g ∈ Q[x]`, and any `r ≠ 0` in the last nonzero
   power of `Q` has `r g = 0`.

Both halves of "left principal ideal ring" are needed: with left Noetherian or left Bezout in its
place the row clashes with DaRT's ring table, as does the
right McCoy conclusion.
-/

/-- **T_100733**: an NI left principal ideal ring is left McCoy. -/
@[dart_ring_theorem]
theorem T_100733 {R : Type u} [Ring R] :
    P_33 R ∧ P_66.left R → P_156.left R :=
  fun ⟨h33, h66⟩ => by
  have : IsPrincipalIdealRing R := h66
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro f g hf _ _
    exact absurd (Subsingleton.elim f 0) hf
  obtain ⟨k, I, hI2, hk, ⟨E⟩, hfac⟩ := PIRNIDecomposition.exists_decomposition h33
  refine PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_156 _ E fun i => ?_
  obtain ⟨-, Q, hQ2, ⟨t, ht⟩, hdom⟩ := hfac i
  have : IsPrincipalIdealRing (R ⧸ I i) := IsPrincipalIdealRing.of_surjective _ Ideal.Quotient.mk_surjective
  exact PIRNilDomain.P_156_left Q hdom ht

end DartLean
