module

public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.RingProperties.P_132.Def
public import DartLean.Slop.RingProperties.P_175.Def
public import DartLean.Slop.Dimension.JacobsonUCHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100944` — Jacobson ∧ ?-ring ⟹ universally catenary

**Proof.**  Let `R` be a Jacobson ?-ring (`P_175`): arithmetical, with a prime `P` contained in
every prime, `R ⧸ P` an `h`-local domain.
1. *Every prime is minimal or maximal.*  `P` is the minimal prime.  A prime `I ≠ P` contains `P`
   strictly; `I ⧸ P` is a nonzero prime of the `h`-local domain `R ⧸ P`, so it lies in a unique
   maximal ideal, and since `R ⧸ P` is Jacobson it equals that maximal ideal; hence `I` is maximal
   (`JacobsonUC.isMaximal_of_quotient`).  So `dim R ≤ 1`.
2. *Universal catenarity.*  `R` is arithmetical, hence locally a chain ring, and finite-dimensional,
   so `UCPrufer.isUniversallyCatenaryRing_of_locallyChain` applies
   (`JacobsonUC.isUniversallyCatenaryRing_of_distrib_of_minimal_or_maximal`).

Only these clauses of `P_175` are used: arithmetical, a prime below every prime, and condition 2
of `h`-locality of `R ⧸ P`.  Neither `P ≠ 0`, the uniseriality of `P`, the finiteness clause of
`h`-locality nor "not local" is needed.  `R` need not be reduced, and the proof does not pass to
`R ⧸ P`'s universal catenarity.

**Literature.**  No published source states the rule (`citation: []`): we searched DaRT's
publications and A. Bouvier, D. E. Dobbs, M. Fontana, *Universally catenarian integral domains*,
Adv. Math. 72 (1988) 211–238, whose theorems concern domains only.
-/

namespace T100944

open JacobsonUC

variable {R : Type u} [CommRing R]

/-- **Jacobson + arithmetical + a least prime `P` with `R ⧸ P` satisfying `h`-local condition 2
⟹ universally catenary.** -/
theorem isUniversallyCatenaryRing [IsJacobsonRing R]
    (hdist : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K) {P : Ideal R} (hPp : P.IsPrime)
    (hPmin : ∀ Q : Ideal R, Q.IsPrime → P ≤ Q)
    (hhl : ∀ P' : Ideal (R ⧸ P), P'.IsPrime → P' ≠ ⊥ → ∃! m, m.IsMaximal ∧ P' ≤ m) :
    IsUniversallyCatenaryRing R := by
  refine isUniversallyCatenaryRing_of_distrib_of_minimal_or_maximal hdist fun I hI => ?_
  by_cases hIP : P = I
  · subst hIP
    exact Or.inl ⟨⟨hPp, bot_le⟩, fun J hJ _ => hPmin J hJ.1⟩
  · exact Or.inr (isMaximal_of_quotient hI (hPmin I hI) hIP hhl)

end T100944

/-- **T_100944** (not a DaRT `LOG` id; the proposed row is `T_100944/LOG.yaml`): *"ring is
commutative AND ring is Jacobson AND ring is ?-ring `===>` ring is universally catenary."*  See the
module docstring for the proof (no citation: no published source found). -/
@[dart_ring_theorem]
theorem T_100944 {R : Type u} [Ring R] (h : P_1 R ∧ P_125 R ∧ P_175 R) : P_132 R := by
  obtain ⟨-, ⟨hc, hjac⟩, ⟨_, ⟨_, hdist⟩, ⟨P, _, hPp, hPmin, _, _, hhl⟩, _⟩⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsJacobsonRing R := hjac
  exact ⟨hc, T100944.isUniversallyCatenaryRing hdist hPp hPmin hhl.2⟩

end DartLean
