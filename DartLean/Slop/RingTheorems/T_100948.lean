module

public import DartLean.Slop.Valuation.FGCHelpers
public import DartLean.Slop.Completion.LinearCompactNoetherianComplete
public import DartLean.Slop.Excellence.FieldExcellentP136
public import DartLean.Slop.RingProperties.P_136.Meta
public import DartLean.Slop.RingTheorems.T_359

@[expose] public section

universe u

namespace DartLean

/-! # `T_100948` — a Noetherian maximal ring is excellent

**Proof.**  Let `R` be commutative, linearly compact and Noetherian.
1. Linear compactness makes `R` semiperfect (`p25_of_isLinearlyCompact`; Zelinsky), so `R` splits
   along a complete family of orthogonal local idempotents `εᵢ` as `R ≅ ∏ᵢ R ⧸ (1 - εᵢ)`
   (`exists_completeOrthogonalIdempotents_of_P_25`), each factor a local ring.
2. Each factor is local, Noetherian and linearly compact, hence complete
   (`isAdicComplete_of_isLinearlyCompact`: LC solves the Cauchy systems, Krull separates), hence
   excellent by `T_359` (Stacks 07QW: complete Noetherian local rings are excellent).
3. A finite product of excellent rings is excellent (`MP_5_P_136`).  The zero ring is excellent
   (a finite-type algebra over a field).

This is the semilocal form of Matsumura, *Commutative Ring Theory*, Thm 8.15 (a complete
semilocal Noetherian ring is a finite product of complete local rings) plus Thm 32.6 /
Stacks 07QW.  **Citation**: none recorded (the rule combines standard facts; no source states
it; searched DaRT's publications for Zelinsky, Matsumura). -/

open IsLocalRing

/-- The zero ring is excellent: it is a finite-type algebra over a field. -/
theorem P_136_of_subsingleton (A : Type u) [CommRing A] [Subsingleton A] : P_136 A := by
  let K := ULift.{u} (ZMod 2)
  let f : K →+* A :=
    { toFun := fun _ => 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ => Subsingleton.elim _ _ }
  let : Algebra K A := f.toAlgebra
  have : Module.Finite K A := Module.Finite.of_finite
  exact P_136_of_finiteType_field (K := K) A inferInstance

variable {R : Type u} [Ring R]

/-- **T_100948**: *maximal ring ∧ Noetherian ⟹ excellent*. -/
@[dart_ring_theorem]
theorem T_100948 : P_171 R ∧ P_64.left R → P_136 R := by
  rintro ⟨⟨hcomm, hlc⟩, hN⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have hlc : IsLinearlyCompact R R := hlc
  have : IsNoetherianRing R := hN
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact P_136_of_subsingleton R
  obtain ⟨n, ε, hc, hloc⟩ :=
    DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 (p25_of_isLinearlyCompact hlc)
  have hc' : CompleteOrthogonalIdempotents (ε ∘ (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)) :=
    (CompleteOrthogonalIdempotents.equiv _).mpr hc
  have hn : Nonempty (ULift.{u} (Fin n)) := by
    rcases n with _ | n
    · exfalso
      have := hc.complete
      simp at this
    · exact ⟨⟨0⟩⟩
  have hfac : ∀ i : ULift.{u} (Fin n), P_136.left (R ⧸ Ideal.span {1 - ε i.down}) := by
    intro i
    have := FGCHelpers.isLocalRing_quotient_of_isLocalIdempotent (hloc i.down)
    have hq := hlc.quotient (Ideal.span {1 - ε i.down})
    have := isAdicComplete_of_isLinearlyCompact hq
    exact T_359 ⟨⟨(inferInstance : IsNoetherianRing _),
      isNoetherianRing_of_ringEquiv _ (RingEquiv.toOpposite _)⟩, P_143_of_isAdicComplete _⟩
  have hpi := MP_5_P_136 (fun i : ULift.{u} (Fin n) => R ⧸ Ideal.span {1 - ε i.down}) hfac
  exact P_136.well_defined (RingEquiv.ofBijective _ hc'.bijective_pi).symm hpi

/-- **T_100948, right-handed hypothesis** (the DaRT mirror). -/
theorem T_100948_right : P_171 R ∧ P_64.right R → P_136 R := by
  rintro ⟨h171, hN⟩
  refine T_100948 ⟨h171, ?_⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ h171.1
  have : IsNoetherianRing Rᵐᵒᵖ := hN
  exact isNoetherianRing_of_ringEquiv _ (RingEquiv.toOpposite R).symm

end DartLean
