module

public import DartLean.Slop.Annihilators.MatrixIntBaer
public import DartLean.Slop.Rings.R_100190.AdicSquareZeroWitness
public import DartLean.Slop.Rings.R_103.Properties
public import DartLean.Slop.Localization.LocalizationULift
public import DartLean.Slop.Matrix.CornerZero
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! # Metaproperty refutations for `P_72`

Hand-written `not_MP_<k>_P_72` refutations (moved out of `Meta.lean`). -/

namespace DartLean

/-! ## `MP_2` (matrix rings) and `MP_1` (Morita) — **REFUTED** -/

/-! ## `MP_12` (polynomial rings) and `MP_14` (power series) — **REFUTED**

DART-unrecorded.  Witness `M₂(ℤ)` (`DartLean/Slop/Annihilators/MatrixIntBaer.lean`), the same one that refutes
`MP_12`/`MP_14` for `P_7`: `M₂(ℤ)` is left Rickart (Small: `ℤ` is semihereditary,
`isLeftRickartRing_matrix`), while in `M₂(ℤ)[X] ≅ M₂(ℤ[X])` and `M₂(ℤ)⟦X⟧ ≅ M₂(ℤ⟦X⟧)` the left
annihilator `ker (· * A)` of `A = !![X, 0; -2, 0]` is not a direct summand (`2, X` coprime but not
comaximal, `MatrixAnnihilator.not_exists_isCompl`).  Lam, *Lectures on Modules and Rings*, GTM
**189**, (7.55)/(7.63). -/

/-- `M₂(ℤ)` is left Rickart. -/
theorem P_72_left_matrix_intU.{u} :
    P_72.left (Matrix (Fin 2) (Fin 2) MatrixIntBaer.IntU.{u}) :=
  T_100045Aux.p_72_left_iff_isLeftRickartRing.mpr
    (isLeftRickartRing_matrix MatrixIntBaer.isLeftSemihereditaryRing_intU 2)

@[dart_metaproperty]
theorem not_MP_14_P_72.{u} : ¬ MP_14.{u} P_72 := fun h => by
  have h2 : P_72.left (Matrix (Fin 2) (Fin 2) (PowerSeries MatrixIntBaer.IntU.{u})) :=
    P_72.well_defined (matrixPowerSeriesRingEquiv (Fin 2) MatrixIntBaer.IntU.{u}).symm
      (h P_72_left_matrix_intU)
  obtain ⟨p, hp⟩ := h2 (MatrixAnnihilator.A (PowerSeries.C (2 : MatrixIntBaer.IntU.{u}))
    PowerSeries.X)
  rw [MatrixAnnihilator.ker_mulRight_A] at hp
  exact MatrixAnnihilator.not_exists_isCompl _ _
    (MatrixIntBaer.hcop_C_X MatrixIntBaer.two_ne_zero_intU)
    (fun h0 => MatrixIntBaer.two_ne_zero_intU.{u} (by simpa using congrArg PowerSeries.constantCoeff h0))
    (MatrixIntBaer.hone_C_X MatrixIntBaer.not_isUnit_two_intU) ⟨p, hp⟩

/-- **`MP_13` fails for `P_72`** (Rickart).  DART-unrecorded.  Witness: the domain
`R = ℤ + ℤX + X²ℚ[X]` completed at `(2)` (`DartLean/Slop/Rings/R_100190/AdicSquareZeroWitness.lean`): `X² ∈ 2ⁿR`
for every `n` while `X ∉ 2R`, so the image of `X` is a nonzero square-zero element of `R̂`, which a
commutative Rickart ring cannot have.  (A cheap non-Noetherian substitute for Nagata's
analytically ramified local domain.) -/
@[dart_metaproperty]
theorem not_MP_13_P_72.{u} : ¬ MP_13.{u} P_72 :=
  R_100190.not_MP_13_of_domain_sq_zero
    (fun A _ _ => MatrixAnnihilator.P_72_left_of_isDomain A)
    (fun B _ hB z hz => by
      obtain ⟨p, hp⟩ := hB z
      obtain ⟨k, hk, q, hq, h1⟩ := Submodule.mem_sup.mp (hp.sup_eq_top ▸ Submodule.mem_top :
        (1 : B) ∈ LinearMap.ker (LinearMap.mulRight B z) ⊔ p)
      have hk' : k * z = 0 := hk
      have hzq : z * q ∈ LinearMap.ker (LinearMap.mulRight B z) := by
        change z * q * z = 0
        rw [mul_comm z q, mul_assoc, hz, mul_zero]
      have hzq' : z * q ∈ p := p.smul_mem z hq
      have h0 : z * q = 0 := by
        have := hp.inf_eq_bot ▸ Submodule.mem_inf.mpr ⟨hzq, hzq'⟩
        exact (Submodule.mem_bot B).mp this
      calc z = z * (k + q) := by rw [h1, mul_one]
        _ = 0 := by rw [mul_add, mul_comm z k, hk', h0, zero_add])

/-! ## `MP_11` (local property) — **REFUTED** -/

/-- **`MP_11` fails for `PROP_000072` (Rickart).** DART-unrecorded. Witness: `RING_000103`
(Hochster's connected, locally-domain non-domain). Every localization at a prime is a domain,
hence Rickart (`P_72_left_localization_R_103`), but `R_103` is not Rickart
(`not_P_72_left_R_103`: connected + Rickart ⇒ domain, `T_462`). -/
@[dart_metaproperty]
theorem not_MP_11_P_72.{u} : ¬ MP_11.{u} P_72 := fun h =>
  not_P_72_left_R_103 <| P_72.ulift_iff.{0, u}.mp <| h (R := ULift.{u} R_103) fun 𝔭 _ =>
    P_72.transfer (locULiftEquiv 𝔭).symm (P_72_left_localization_R_103 _)

end DartLean
