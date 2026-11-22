module

public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.RingProperties.P_139.Def
public import DartLean.Slop.Excellence.ExcellenceRulesBasic

@[expose] public section

universe u

namespace DartLean

open ExcellenceRulesBasic

/-- **T_100383** (not a DaRT `LOG` id; the proposed row is `T_100383/LOG.yaml`): *"ring is
commutative AND ring is π-regular `===>` ring is universally catenary AND ring is universally
Japanese."*

No published source (`citation: []`).  A commutative π-regular ring is zero-dimensional
(`krullDimLE_zero_of_piRegular`, cf. `LOG_000548`).  Universal catenarity: every chain of primes
of a finitely generated `R`-algebra `A` lies over one maximal ideal `𝔪`, i.e. inside
`Spec (A ⧸ 𝔪A)`, a finitely generated algebra over the field `R ⧸ 𝔪`, which is catenary
(H. Matsumura, *Commutative Ring Theory*, Theorem 17.9).  Universal Japaneseness: a finitely
generated `R`-domain is a finitely generated domain over the field `R ⧸ ker`, hence N-2
(Nagata; A. Grothendieck, EGA IV₂ (7.7.2)).

**Generalization.** The helper lemmas `isUniversallyCatenaryRing_of_krullDimLE_zero` and
`isJapanese_of_krullDimLE_zero` assume only `Ring.KrullDimLE 0 R` (any commutative ring of Krull
dimension `≤ 0`, the zero ring included); for commutative rings this is equivalent to
π-regularity, so the DaRT row is unchanged. -/
@[dart_ring_theorem]
theorem T_100383 {R : Type u} [Ring R] (h : P_1 R ∧ P_46 R) : P_132 R ∧ P_139 R := by
  obtain ⟨hc, hpi⟩ := h
  have hc' : IsMulCommutative R := hc
  let _ : CommRing R := IsMulCommutative.instCommRing
  have := krullDimLE_zero_of_piRegular (R := R) hpi
  exact ⟨⟨hc', isUniversallyCatenaryRing_of_krullDimLE_zero R⟩,
    ⟨hc', fun A _ _ hft _ => isJapanese_of_krullDimLE_zero R A hft⟩⟩

end DartLean
