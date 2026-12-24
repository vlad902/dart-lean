module

public import DartLean.Slop.ChainConditions.SemiNoetherianRadical
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.RingProperties.P_176.Meta
public import DartLean.Slop.RingProperties.P_88.Meta
public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.TauCetiBridge.Semiperfect

@[expose] public section

universe u

namespace DartLean

/-! # `T_102525` — Abelian semiperfect left semi-Noetherian ⟹ left ACC principal

**Statement.** *"ring is Abelian AND ring is semiperfect AND ring is semi-Noetherian on the
left ===> ring is ACC principal on the left"* (`T_102525/LOG.yaml`).  No published source is
known; the proof is this project's own.

**Proof.**  By semiperfectness (`DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25`)
write `1 = e₁ + ⋯ + eₙ` with orthogonal local idempotents `eᵢ`.  Abelianness makes each `eᵢ`
central, so `R ≃ ∏ eᵢReᵢ` (`CompleteOrthogonalIdempotents.ringEquivOfIsMulCentral`).  Each local
corner inherits left semi-Noetherianity (`MP_7_P_176`), hence has left ACC principal by
`SemiNoetherianRadical.wellFoundedGT_principal_of_isLocalRing`.  The conclusion passes to finite products (`MP_5_P_88`).  The zero ring is
handled separately (all principal-ideal chains are trivial).
-/

namespace AbelianSemiperfectSN

open MulOpposite

variable {R : Type u} [Ring R]

theorem main (h40 : P_40 R) (h25 : P_25 R) (h176 : P_176.left R) : P_88.left R := by
  classical
  obtain ⟨n, ε, hco, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : (1 : R) = 0 := by rw [← hco.complete]; simp
    have : Subsingleton R := subsingleton_of_zero_eq_one h1.symm
    have : Finite {I : Ideal R // I.IsPrincipal} := Finite.of_subsingleton
    exact Finite.to_wellFoundedGT
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hcen : ∀ i, IsMulCentral (ε i) := fun i =>
      Semigroup.mem_center_iff.mpr fun r => (h40 (ε i) (hco.idem i) r).symm
    let Φ := hco.ringEquivOfIsMulCentral hcen
    have hfac : ∀ i, P_88.left ((hco.idem i).Corner) := by
      intro i
      obtain ⟨_, hlocC⟩ := isLocalIdempotent_iff.mp (hloc i)
      have h176C : P_176.left (hco.idem i).Corner := MP_7_P_176 (hco.idem i) h176
      exact SemiNoetherianRadical.wellFoundedGT_principal_of_isLocalRing h176C
    exact PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_88
      (fun i => (hco.idem i).Corner) Φ hfac

end AbelianSemiperfectSN

variable {R : Type u} [Ring R]

/-- **T_102525** (side codes `0:40 ∧ 0:25 ∧ 2:176 ⟹ 2:88`): *Abelian ∧ semiperfect ∧ left
semi-Noetherian ⟹ left ACC principal*. -/
@[dart_ring_theorem]
theorem T_102525 : P_40 R ∧ P_25 R ∧ P_176.left R → P_88.left R :=
  fun ⟨h40, h25, h176⟩ => AbelianSemiperfectSN.main h40 h25 h176

/-- Mirror of **T_102525** (side codes `0:40 ∧ 0:25 ∧ 3:176 ⟹ 3:88`). -/
theorem T_102525_right : P_40 R ∧ P_25 R ∧ P_176.right R → P_88.right R :=
  fun ⟨h40, h25, h176⟩ =>
    AbelianSemiperfectSN.main (R := Rᵐᵒᵖ) (P_40.symmetric h40) (P_25.symmetric h25) h176

end DartLean
