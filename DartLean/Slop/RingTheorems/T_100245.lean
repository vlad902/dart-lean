module

public import DartLean.Slop.CSContinuous.CSOrthogonallyFinite
public import DartLean.Slop.CSContinuous.SemiperfectContinuous
public import DartLean.Slop.CSContinuous.QuasiContinuousSemiperfect
public import DartLean.Slop.RingTheorems.T_138
public import DartLean.Slop.RingTheorems.T_151
public import DartLean.Slop.RingProperties.P_25.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100245` — orthogonally finite continuous rings

**Citation** (`T_100245/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), 4.23 (2), p. 85: an orthogonally finite right π-injective ring is a finite direct
sum of uniform right ideals.  Corollary 4.22 (3) is the continuous case: an orthogonally finite
right continuous ring is semiperfect and a finite direct sum of uniform right ideals.

**Statement vs citation.**  `T_100245_continuous` is Corollary 4.22 (3).  **Generalization**
(the tagged `T_100245`, `T_100245/LOG.yaml`): the uniform-dimension half needs only right CS
(`P_110`) — an indecomposable summand of a CS ring is uniform
(`CSOrthFinite.inf_ne_bot_of_le_span`); 4.23 (2)'s proof uses only that.  With DaRT's other rules
it gives `T_100245_continuous`.

Proof (left-handed).  Semiperfect (Nicholson–Yousif, *Quasi-Frobenius Rings*, Theorem 4.27):
continuous ⟹ quasi-continuous (`T_138`) ⟹ annihilator splitting (`isAnnSplitRing_of_p109`);
orthogonally finite ⟹ Dedekind-finite (`T_151`), and C2 + Dedekind-finite ⟹ co-Hopfian
(`p83_left_of_isC2Ring`); these give semiperfect
(`QuasiContinuousSemiperfect.isSemiperfectRing_and_jacobson_le_singular`).  Uniform dimension: `1` splits into finitely many orthogonal primitive
idempotents and each `R eᵢ` is uniform (`CSOrthFinite.P_85_left_of_isCSRing`). -/

variable {R : Type u} [Ring R]

/-- Left-handed `T_100245_continuous`. -/
theorem T_100245_left : P_39 R ∧ P_92.left R → P_25 R ∧ P_85.left R := by
  rintro ⟨h39, hc⟩
  obtain ⟨hsp, -, -⟩ := QuasiContinuousSemiperfect.isSemiperfectRing_and_jacobson_le_singular
    (isAnnSplitRing_of_p109 (T_138 hc)) h39 (p83_left_of_isC2Ring hc.2 (T_151 h39))
  have hsp' := isSemiperfectRing_iff_isArtinianRing.mp hsp
  refine ⟨⟨hsp'.1, idempotentsLiftModJacobson_iff.mp hsp'.2⟩, ?_⟩
  exact CSOrthFinite.P_85_left_of_isCSRing h39 hc.1

/-- Tuganbaev's Corollary 4.22 (3): `P_39 ∧ P_92.right ⟹ P_25 ∧ P_85.right`. -/
theorem T_100245_continuous : P_39 R ∧ P_92.right R → P_25 R ∧ P_85.right R := by
  rintro ⟨h39, hc⟩
  have h := T_100245_left (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_39).mp h39, hc⟩
  exact ⟨(SymmetricRingProperty.symmetric_iff' R P_25).mpr h.1, h.2⟩

/-- **T_100245, generalized** (`T_100245/LOG.yaml`): `P_39 ∧ P_110.right ⟹ P_85.right`. -/
@[dart_ring_theorem]
theorem T_100245 : P_39 R ∧ P_110.right R → P_85.right R := fun ⟨h39, hcs⟩ =>
  CSOrthFinite.P_85_left_of_P_110_left (R := Rᵐᵒᵖ)
    ((SymmetricRingProperty.symmetric_iff' R P_39).mp h39) hcs

end DartLean
