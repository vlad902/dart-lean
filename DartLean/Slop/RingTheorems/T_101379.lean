module

public import DartLean.Slop.RingTheorems.T_100713
public import DartLean.Slop.RingTheorems.T_100363
public import DartLean.Slop.Distributive.ChainACCP
public import DartLean.Slop.RingProperties.P_104.Meta
public import DartLean.Slop.RingProperties.P_176.Meta
public import DartLean.Slop.RingProperties.P_66.Meta
public import DartLean.Slop.RingProperties.P_88.Meta
public import DartLean.Slop.TauCetiBridge.Semiperfect
public import DartLean.Slop.FPF.StronglyRegularFPF
public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.Injectivity.LocalSimpleInjectiveSocle
public import DartLean.Slop.ChainConditions.BezoutACCPSemiNoetherian

@[expose] public section

universe u

namespace DartLean

/-! # `T_101379` — left distributive ∧ semiperfect ∧ right semi-Noetherian ⟹ left principal

*Left distributive ∧ semiperfect ∧ right semi-Noetherian ⟹ right ACC on principal ideals ∧ left
principal ideal ring.*  This strengthens the conclusion *left semi-Noetherian*
(`T_101379_P_176`): a left Noetherian ring is left semi-Noetherian.

**Proof.**
1. Idempotents of a left distributive ring are central (`DistributiveHelpers.idem_comm`), so a
   complete orthogonal family of local idempotents `eᵢ` (semiperfect) splits `R ≅ ∏ eᵢ R eᵢ`.
2. Each corner `C = eᵢ R eᵢ` is local, left distributive (`MP_7_P_104`) and right semi-Noetherian
   (`MP_7_P_176` on `Rᵐᵒᵖ`).  A local left distributive ring is left uniserial (Stephenson's
   criterion, `DistributiveSerial.chain_of_isLocalIdempotent` at `e = 1`).
3. Local ∧ right semi-Noetherian ⟹ right ACC on principal ideals (`T_100363`); left uniserial ∧
   right ACCP ⟹ left principal ideal ring (the chain ACCP criterion).
4. Both conclusions pass to finite products (`MP_5_P_66`, `MP_5_P_88`).

**Citation.**  No published source is known.
-/

namespace DistribSemiperfectSN

open MulOpposite DistributiveSerial

variable {R : Type u} [Ring R]

theorem main (h104 : P_104.left R) (h25 : P_25 R) (h176 : P_176.right R) :
    P_88.right R ∧ P_66.left R := by
  classical
  obtain ⟨n, ε, hco, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : (1 : R) = 0 := by rw [← hco.complete]; simp
    have : Subsingleton R := subsingleton_of_zero_eq_one h1.symm
    have : Subsingleton Rᵐᵒᵖ := MulOpposite.unop_injective.subsingleton
    refine ⟨?_, ⟨fun I => ⟨0, Subsingleton.elim _ _⟩⟩⟩
    have : Finite {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} := Finite.of_subsingleton
    exact Finite.to_wellFoundedGT
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcen : ∀ i, IsMulCentral (ε i) := fun i => Set.mem_center_iff.mp
    (Semigroup.mem_center_iff.mpr fun g =>
      (DistributiveHelpers.idem_comm h104 (hco.idem i) g).symm)
  let Φ := hco.ringEquivOfIsMulCentral hcen
  let E : Rᵐᵒᵖ ≃+* ∀ i, ((hco.idem i).Corner)ᵐᵒᵖ :=
    (RingEquiv.op Φ).trans (RingEquiv.piMulOpposite _)
  have hfac : ∀ i, P_88.right (hco.idem i).Corner ∧ P_66.left (hco.idem i).Corner := by
    intro i
    have he := hco.idem i
    obtain ⟨_, hlocC⟩ := isLocalIdempotent_iff.mp (hloc i)
    have h104C : P_104.left (hco.idem i).Corner := MP_7_P_104 (hco.idem i) h104
    have h76 : P_76.left (hco.idem i).Corner := fun I J =>
      chain_of_isLocalIdempotent h104C LocalSimpleInjectiveSocle.isLocalIdempotent_one I J
        (by rw [Ideal.span_singleton_one]; exact le_top)
        (by rw [Ideal.span_singleton_one]; exact le_top)
    have h176C : P_176.right (hco.idem i).Corner :=
      P_176.well_defined (opCornerEquiv' he (RingRelationMeta.idemOp he)).symm
        (MP_7_P_176 (RingRelationMeta.idemOp he) h176)
    have h88 : P_88.right (hco.idem i).Corner := T_100363 ⟨hlocC, h176C⟩
    exact ⟨h88, ChainACCP.P_66_left h76 h88⟩
  exact ⟨PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_88 _ E fun i => (hfac i).1,
    PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_66 _ Φ fun i => (hfac i).2⟩

end DistribSemiperfectSN

variable {R : Type u} [Ring R]

/-- **T_101379** (matching `T_101379/LOG.yaml`, side codes `2:104 ∧ 0:25 ∧ 3:176 ⟹ 3:88 ∧ 2:66`):
*left distributive ∧ semiperfect ∧ right semi-Noetherian ⟹ right ACC on principal ideals ∧ left
principal ideal ring.* -/
@[dart_ring_theorem]
theorem T_101379 : P_104.left R ∧ P_25 R ∧ P_176.right R → P_88.right R ∧ P_66.left R :=
  fun ⟨h104, h25, h176⟩ => DistribSemiperfectSN.main h104 h25 h176

/-- **T_101379, mirror** (`3:104 ∧ 0:25 ∧ 2:176 ⟹ 2:88 ∧ 3:66`), through `Rᵐᵒᵖ`. -/
theorem T_101379_right : P_104.right R ∧ P_25 R ∧ P_176.left R → P_88.left R ∧ P_66.right R :=
  fun ⟨h104, h25, h176⟩ => by
    obtain ⟨h1, h2⟩ := T_101379 (R := Rᵐᵒᵖ)
      ⟨h104, P_25.symmetric h25, (RingProperty.left_iff_right_op R).mp h176⟩
    exact ⟨(RingProperty.left_iff_right_op R).mpr h1, h2⟩

/-- The weaker conclusion *left semi-Noetherian*. -/
theorem T_101379_P_176 : P_104.left R ∧ P_25 R ∧ P_176.right R → P_176.left R := fun h => by
  have : IsPrincipalIdealRing R := (T_101379 h).2
  exact BezoutACCP.P_176_left_of_forall_covBy fun N hN => by
    obtain ⟨C, hC, hmax⟩ := (wellFounded_gt (α := Ideal R)).has_min {C | C < N}
      ⟨⊥, bot_lt_iff_ne_bot.mpr hN⟩
    exact ⟨C, hC, fun D hCD hDN => hmax D hDN hCD⟩

end DartLean
