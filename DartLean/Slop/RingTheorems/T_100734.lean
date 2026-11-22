module

public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.RingTheorems.T_147
public import DartLean.Slop.RingTheorems.T_179
public import DartLean.Slop.Annihilators.PIRNilDomain
public import DartLean.Slop.RingProperties.P_106.Meta

@[expose] public section

universe u

namespace DartLean

/-! # `T_100734` — reversible ∧ principal ideal ring (left) ⟹ Ikeda–Nakayama (left)

**Proof.**  Elementary, no literature source (DaRT's publications were searched).
1. *Decomposition.*  Reversible ⟹ semicommutative ⟹ 2-primal ⟹ NI (`T_179`, `T_195`, `T_147`),
   so `R ≃+* ∏ R ⧸ I i` with each factor a reversible left principal ideal ring carrying a
   nilpotent completely prime ideal `Q` (`PIRNIDecomposition.exists_decomposition`).  A finite
   product of left IN rings is left IN (`MP_5_P_106`).
2. *Local case* (`PIRNilDomain.P_106_left`), `Qᵐ⁺¹ = 0 ≠ Qᵐ`.  Reversibility makes left
   multiplication by `a ∉ Q` level-preserving, so levels add under products and the right
   annihilator of an element of level `k` is `Qᵐ⁺¹⁻ᵏ`.  A left ideal `T y` of level `k` contains
   `Qᵏ⁺¹` (via `Q = Q a` for `a ∉ Q`), and two left ideals of the same level meet outside `Qᵏ⁺¹`
   (left Ore condition modulo `Q`).  So for left ideals `B`, `C` of levels `k ≤ l`: if `k < l` then
   `C ⊆ B`; if `k = l` then `r(B ∩ C) = Qᵐ⁺¹⁻ᵏ = r(B)`.  Either way `r(B ∩ C) = r(B) + r(C)`.

Semicommutative in place of reversible clashes with DaRT's ring table, as does the right IN
conclusion.
-/

/-- **T_100734**: a reversible left principal ideal ring is left Ikeda–Nakayama. -/
@[dart_ring_theorem]
theorem T_100734 {R : Type u} [Ring R] :
    P_35 R ∧ P_66.left R → P_106.left R :=
  fun ⟨h35, h66⟩ => by
  have : IsPrincipalIdealRing R := h66
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro B C a
    refine ⟨fun _ => ⟨a, 0, fun x _ => by simp [Subsingleton.elim x 0], fun x _ => mul_zero x,
      (add_zero a).symm⟩, fun _ x _ => Subsingleton.elim _ _⟩
  obtain ⟨k, I, hI2, hk, ⟨E⟩, hfac⟩ :=
    PIRNIDecomposition.exists_decomposition (T_147 (T_195 (T_179 h35)))
  have hrevP : P_35 (∀ i, R ⧸ I i) := P_35.well_defined E h35
  refine PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_106 _ E fun i => ?_
  obtain ⟨hnt, Q, hQ2, ⟨t, ht⟩, hdom⟩ := hfac i
  have : IsPrincipalIdealRing (R ⧸ I i) :=
    IsPrincipalIdealRing.of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨m, htop, hne⟩ := PIRNIDecomposition.exists_top_pow ht
  exact PIRNilDomain.P_106_left Q hdom (PIRNIDecomposition.reversible_factor hrevP i) htop hne

end DartLean
