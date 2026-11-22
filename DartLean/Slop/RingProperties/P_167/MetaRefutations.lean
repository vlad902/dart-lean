module

public import DartLean.Slop.RingProperties.P_167.Meta
public import DartLean.Slop.Rings.R_147.Properties
public import DartLean.Slop.Valuation.SquareZeroArithmetical
public import DartLean.Slop.RingProperties.P_167.Def
public import DartLean.Slop.Rings.R_144.Coprime
public import DartLean.Slop.Completion.AdicCompletionEngines

@[expose] public section

/-! # Hand-written refutations for `P_167` -/

namespace DartLean

/-- `(∀ i : PairIndex, ULift R_145) ≃+* ULift R_147` (`R_147 = R_145 × R_145`). -/
private def piPairULiftEquiv147_167.{u} :
    (∀ _ : PairIndex.{u}, ULift.{u} (R_145 .default)) ≃+* ULift.{u} (R_147 .default) where
  toFun f := ULift.up ((f ⟨0⟩).down, (f ⟨1⟩).down)
  invFun p i := ULift.up (![(p.down : R_145 .default × (R_145 .default)).1, (p.down : R_145 .default
      × (R_145 .default)).2] i.down)
  left_inv f := by
    funext i; rcases i with ⟨i⟩; fin_cases i <;> rfl
  right_inv p := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- DaRT: `PROP_000167` does not satisfy `METAPROP_000005` (finite products), witnessed by
`RING_000147 = R_145 × R_145`: `R_145` has `P_167` (`P_167_R_145`) but its square does not
(`not_P_167_R_147`). -/
@[dart_metaproperty]
theorem not_MP_5_P_167.{u} : ¬ MP_5.{u} P_167 := by
  intro hMP
  have hP := hMP (ι := PairIndex.{u}) (fun _ => ULift.{u} (R_145 .default))
    (fun _ => P_167.ulift_iff.mpr (P_167_R_145 .default))
  exact (not_P_167_R_147 .default) (P_167.ulift_iff.mp (P_167.well_defined piPairULiftEquiv147_167
      hP))

/-- `ULift R_145` has a nonzero square-zero element `inr m` (`m ≠ 0` in `Q/S_ℳ`,
`Mod145_nontrivial`). -/
private theorem ulift_R_145_exists_sq_zero_167.{u} :
    ∃ c : ULift.{u} (R_145 .default), c ≠ 0 ∧ c * c = 0 := by
  have := Mod145_nontrivial (prm := .default)
  obtain ⟨m, hm⟩ := exists_ne (0 : Mod145 .default)
  refine ⟨ULift.up (TrivSqZeroExt.inr m : TrivSqZeroExt (R_144 .default) (Mod145 .default)), ?_, ?_⟩
  · intro h
    exact hm (congrArg TrivSqZeroExt.snd (congrArg ULift.down h) : _)
  · exact congrArg ULift.up (TrivSqZeroExt.inr_mul_inr (R := R_144 .default) m m)

/-- `PROP_000167` (torch) does not satisfy `METAPROP_000012` (polynomial rings), witnessed by
`RING_000145`: a torch (`P_167_R_145`) with a nonzero square-zero element. If `R_145[X]` were a
torch it would be a ?-ring (`T_539`), hence arithmetical (`P_159`); but a polynomial ring over a
ring with a nonzero `c`, `c² = 0`, is never arithmetical (`not_arithCriterion_polynomial`). Same
argument as `not_MP_12_P_175`. -/
@[dart_metaproperty]
theorem not_MP_12_P_167.{u} : ¬ MP_12.{u} P_167 := by
  intro h
  obtain ⟨c, hc0, hc2⟩ := ulift_R_145_exists_sq_zero_167.{u}
  obtain ⟨hcomm, h159, hP, hnl⟩ := T_539 (h (P_167.ulift_iff.{0, u}.mpr (P_167_R_145 .default)))
  exact not_arithCriterion_polynomial (R := ULift.{u} (R_145 .default)) hc0 hc2
    ((P_159_iff_arithCriterion _).mp h159)

/-- `PROP_000167` (torch) does not satisfy `METAPROP_000014` (power series rings), witnessed by
`RING_000145`; power-series analogue of `not_MP_12_P_167` (`not_arithCriterion_powerSeries`). -/
@[dart_metaproperty]
theorem not_MP_14_P_167.{u} : ¬ MP_14.{u} P_167 := by
  intro h
  obtain ⟨c, hc0, hc2⟩ := ulift_R_145_exists_sq_zero_167.{u}
  obtain ⟨hcomm, h159, hP, hnl⟩ := T_539 (h (P_167.ulift_iff.{0, u}.mpr (P_167_R_145 .default)))
  exact not_arithCriterion_powerSeries (R := ULift.{u} (R_145 .default)) hc0 hc2
    ((P_159_iff_arithCriterion _).mp h159)

/-- DaRT-unrecorded: `PROP_000167` (torch) does not satisfy `METAPROP_000009` (localization).
The first clause of a torch ring is "`R` is not local", while localizing the torch ring
`RING_000145` (`P_167_R_145`) at the complement of a maximal ideal gives a local ring. -/
@[dart_metaproperty]
theorem not_MP_9_P_167.{u} : ¬ MP_9.{u} P_167 := by
  intro h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (ULift.{u} (R_145 .default))
  have := hm.isPrime
  have : Nontrivial (Localization (Ideal.primeCompl m)) :=
    inferInstanceAs (Nontrivial (Localization.AtPrime m))
  obtain ⟨_, hnl, -⟩ := h (Ideal.primeCompl m) (P_167.ulift_iff.mpr (P_167_R_145 .default))
  exact hnl (Localization.AtPrime.isLocalRing m)

/-- **`MP_13` (adic completion) is FALSE for `P_167` (torch).** DaRT-unrecorded. The torch
`R_145 = R_144 ⋉ M` has coprime non-units `x`, `1 - x` (lifted from Osofsky's ring `R_144`); its
`(x(1 - x))`-adic completion has a nontrivial idempotent (`not_MP_13_of_isCoprime`), whereas a torch
has a prime below every prime and so no nontrivial idempotent (`eq_zero_or_one_of_prime_le_all`). -/
@[dart_metaproperty]
theorem not_MP_13_P_167.{u} : ¬ MP_13.{u} P_167 :=
  not_MP_13_of_isCoprime (P_167.ulift_iff.mpr (P_167_R_145 .default)) (a := inlR145
      (x_R144 .default))
    (b := 1 - inlR145 (x_R144 .default)) ⟨1, 1, by ring⟩
    (fun h => R_144_x_not_isUnit (by simpa using h.map (fst145 .default)))
    (fun h => R_144_not_isUnit_one_sub_x (by simpa using h.map (fst145 .default)))
    fun S _ x hx h0 h1 hP => by
      obtain ⟨_, _, ⟨P, hPp, hPmin, _⟩, _⟩ := hP
      rcases eq_zero_or_one_of_prime_le_all hPp hPmin hx with h | h
      exacts [h0 h, h1 h]

/-- **Matrix rings (`MP_2`) — REFUTED** at `n = 2`, witness the torch `ULift R_145`; see
`not_MP_2_P_167_of_witness`. -/
@[dart_metaproperty]
theorem not_MP_2_P_167.{u} : ¬ MP_2.{u} P_167 :=
  not_MP_2_P_167_of_witness (R := ULift.{u} (R_145 .default)) (P_167.ulift_iff.mpr
      (P_167_R_145 .default))

/-- **Corners (`MP_7`) — REFUTED** via the degenerate idempotent `e = 0` (zero corner, not a
torch), witness the torch `ULift R_145`; see `not_MP_7_P_167_of_witness`. -/
@[dart_metaproperty]
theorem not_MP_7_P_167.{u} : ¬ MP_7.{u} P_167 :=
  not_MP_7_P_167_of_witness (R := ULift.{u} (R_145 .default)) (P_167.ulift_iff.mpr
      (P_167_R_145 .default))

end DartLean
