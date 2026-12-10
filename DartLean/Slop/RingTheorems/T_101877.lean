module

public import DartLean.Slop.QuasiFrobenius.CSKaschMininjective
public import DartLean.Slop.Socle.LoewyLength

@[expose] public section

universe u

namespace DartLean

/-! # `T_101877` — semiperfect, left continuous, essential left socle, right CS ⟹ mininjective

**Citation** (`T_101877/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Mininjective rings*,
J. Algebra 187 (1997), Theorem 4.18, p. 576: a semiperfect, left continuous ring with
`S_l ⊆ess _R R` that is also right min-CS is (right and left) min-PF, in particular right and left
mininjective.

Proof: semiperfect + left continuous + essential left socle gives left and right Kasch
(`ContKasch.P_81_left_of_isEssential_socle`, N–Y Lemma 4.16).  Then left CS (part of continuity),
right CS, Kasch and `R ⧸ J` semisimple already give mininjectivity on both sides
(`CSKaschMinInj.P_179_right_of_cs_kasch`, `P_179_left_of_cs_kasch`): a minimal left ideal `Rk` has
`k J = 0` (`S_l ⊆ S_r`, from left CS and right Kasch), and dually; then for `kR` minimal,
`lr(k)` lies in the socle and contains `Rk ⊆ess Re`, so `lr(k) = Rk`.  This avoids the local
idempotent bookkeeping of Lemma 4.13 / Corollary 4.14.

Strengthening: the continuity hypothesis is used only to get two-sided Kasch and left CS; the
C2 condition is not needed once the Kasch conditions are known. -/

variable {R : Type u} [Ring R]

/-- **T_101877** (`0:25 ∧ 2:92 ∧ 2:101 ∧ 3:110 ⟹ 1:179`): semiperfect, left continuous, essential
left socle and right CS imply mininjective on both sides. -/
@[dart_ring_theorem]
theorem T_101877 : P_25 R ∧ P_92.left R ∧ P_101.left R ∧ P_110.right R →
    P_179.left R ∧ P_179.right R := by
  rintro ⟨h25, h92, h101, h110⟩
  have hR := ContKasch.isSemiperfectRing_of_P_25 h25
  have hKl : P_81.left R := ContKasch.P_81_left_of_isEssential_socle h92.1 h92.2 hR h101
  have hKr : P_81.right R := ContKasch.P_81_right_of_isEssential_socle h92.1 h92.2 hR h101
  have hss := isSemisimpleRing_quotient_jacobson_of_P_24 h25.1
  have hss' := isSemisimpleRing_quotient_jacobson_of_P_24
    ((SymmetricRingProperty.symmetric_iff R P_25).mp h25).1
  exact ⟨CSKaschMinInj.P_179_left_of_cs_kasch hss' (fun I _ => h92.1 I) h110 hKr,
    CSKaschMinInj.P_179_right_of_cs_kasch hss (fun I _ => h92.1 I) h110 hKl⟩

end DartLean
