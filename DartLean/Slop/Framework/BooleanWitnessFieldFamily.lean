module

public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.RingTheorems.T_519
public import DartLean.Slop.RingTheorems.T_520
public import DartLean.Slop.RingTheorems.T_522
public import DartLean.Slop.RingTheorems.T_524
public import DartLean.Slop.RingTheorems.T_529
public import DartLean.Slop.RingTheorems.T_531
public import DartLean.Slop.RingTheorems.T_506
public import DartLean.Slop.RingTheorems.T_100009
public import DartLean.Slop.RingTheorems.T_407
public import DartLean.Slop.RingTheorems.T_383
public import DartLean.Slop.RingProperties.P_85.Meta
public import DartLean.Slop.RingProperties.P_153.Def
public import DartLean.Slop.RingProperties.P_165.Def
public import DartLean.Slop.RingProperties.P_166.Def
public import DartLean.Slop.RingProperties.P_169.Def
public import DartLean.Slop.RingProperties.P_172.Def
public import DartLean.Slop.RingProperties.P_177.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.Rings.R_57.Properties
public import DartLean.Slop.RingProperties.P_154.Def

@[expose] public section

universe u

namespace DartLean

/-! # `MP_11` toolkit for the valuation / domain / socle family (`P_147`–`P_178`)

* **Fields** have every property in the family (`P_<n>_of_isField`), mostly by chaining DART's
  own rules from "Artinian" and "valuation ring".
* **`BooleanWitness = ∏_ℕ 𝔽₂` fails** them (`not_P_<n>_booleanWitness`): it is not a domain, not
  a valuation ring, not of finite uniform dimension (hence not linearly compact, `T_520`), not
  semisimple (hence not PCI, `T_407`), not semi-Artinian (`not_P_177_left_R_57`) and has orthogonal
  idempotents (hence is not subdirectly irreducible).  Feeding both into
  `not_MP_11_of_boolean_witness` refutes `MP_11`.
* `BooleanWitness₂ = 𝔽₂ × ∏_ℕ 𝔽₂` is still Boolean and has `BooleanWitness` as a quotient by a
  nonzero ideal, which is what kills "almost maximal" (`P_174`). -/

section Field

variable {K : Type u} [CommRing K]

theorem P_1_of_comm (K : Type u) [CommRing K] : P_1 K := ⟨⟨fun a b => mul_comm a b⟩⟩

theorem P_170_left_of_isField (hK : IsField K) : P_170.left K := by
  let _ : Field K := hK.toField
  exact T_519 (show IsArtinianRing K from inferInstance)

theorem P_171_of_isField (hK : IsField K) : P_171 K :=
  T_522.mp ⟨Or.inl (P_170_left_of_isField hK), P_1_of_comm K⟩

theorem P_173_of_isField (hK : IsField K) : P_173 K := by
  let _ : Field K := hK.toField
  exact ⟨inferInstance, inferInstance⟩

theorem P_164_of_isField (hK : IsField K) : P_164 K :=
  T_531.mp ⟨P_171_of_isField hK, P_173_of_isField hK⟩

theorem P_174_of_isField (hK : IsField K) : P_174 K := T_529 (P_171_of_isField hK)

theorem P_165_of_isField (hK : IsField K) : P_165 K :=
  T_532.mp ⟨P_174_of_isField hK, P_173_of_isField hK⟩

theorem P_8_of_isField (hK : IsField K) : P_8 K := by
  let _ : Field K := hK.toField
  exact show IsDomain K from inferInstance

theorem P_169_of_isField (hK : IsField K) : P_169 K :=
  T_100009.mp ⟨P_174_of_isField hK, P_8_of_isField hK⟩

theorem P_172_of_isField (hK : IsField K) : P_172 K :=
  T_524.mp ⟨P_173_of_isField hK, P_8_of_isField hK⟩

theorem P_166_of_isField (hK : IsField K) : P_166 K := by
  let _ : Field K := hK.toField
  exact T_506 ⟨P_1_of_comm K, P_8_of_isField hK, show IsLocalRing K from inferInstance⟩

theorem P_153_of_isField (hK : IsField K) : P_153 K := by
  let _ : Field K := hK.toField
  exact ⟨P_1_of_comm K, inferInstance, Or.inl hK⟩

theorem P_154_of_isField (hK : IsField K) : P_154.left K := by
  let _ : Field K := hK.toField
  refine ⟨inferInstance, fun I J => ?_⟩
  rcases I.eq_bot_or_top with rfl | rfl
  · exact Or.inl bot_le
  · exact Or.inr le_top

theorem P_147_of_isField (hK : IsField K) : P_147.left K := by
  let _ : Field K := hK.toField
  exact (T_383 (show IsSemisimpleRing K from inferInstance)).1

theorem P_177_of_isField (hK : IsField K) : P_177.left K := by
  let _ : Field K := hK.toField
  intro N hN
  have hN0 : N = ⊥ := (N.eq_bot_or_top).resolve_right hN
  subst hN0
  refine ⟨⊤, bot_le, bot_ne_top.symm, fun M' _ _ => M'.eq_bot_or_top⟩

theorem P_178_of_isField (hK : IsField K) : P_178 K := by
  let _ : Field K := hK.toField
  refine ⟨⊤, top_ne_bot, fun J hJ => ?_⟩
  rw [(IsSimpleOrder.eq_bot_or_eq_top J).resolve_left hJ]

end Field

/-! ### Failures on `BooleanWitness = ∏_ℕ 𝔽₂` -/

theorem not_P_170_left_booleanWitness : ¬ P_170.left BooleanWitness.{u} := fun h =>
  not_P_85_booleanWitness (T_520 h)

theorem not_P_171_booleanWitness : ¬ P_171 BooleanWitness.{u} := fun h => by
  obtain ⟨hl | hr, _⟩ := T_522.mpr h
  · exact not_P_170_left_booleanWitness hl
  · exact not_P_170_left_booleanWitness
      ((RingProperty.left_iff_right_of_isMulCommutative (P := P_170) (P_1_of_comm _)).mpr hr)

theorem not_P_147_left_booleanWitness : ¬ P_147.left BooleanWitness.{u} := fun h => by
  have : IsSemisimpleRing BooleanWitness.{u} := T_407_of_left h
  exact not_isArtinianRing_booleanWitness inferInstance

theorem not_P_177_left_booleanWitness : ¬ P_177.left BooleanWitness.{u} := fun h =>
  not_P_177_left_R_57 (P_177.ulift_iff.mp h)

theorem not_P_178_booleanWitness : ¬ P_178 BooleanWitness.{u} := fun ⟨I, hI, hmin⟩ => by
  rcases eq_zero_or_one_of_subdirectlyIrreducible hI hmin
    (booleanWitnessIdem_isIdempotentElem 0) with h | h
  exacts [booleanWitnessIdem_ne_zero 0 h, booleanWitnessIdem_ne_one 0 h]

/-- `𝔽₂ × ∏_ℕ 𝔽₂`: still Boolean, and its quotient by the first factor is `BooleanWitness`. -/
abbrev BooleanWitness₂ : Type u := ULift.{u} (ZMod 2) × BooleanWitness.{u}

theorem BooleanWitness₂.boolean (a : BooleanWitness₂.{u}) : a * a = a := by
  refine Prod.ext (ULift.ext ?_) (BooleanWitness.boolean a.2)
  change a.1.down * a.1.down = a.1.down
  generalize a.1.down = z
  revert z; decide

theorem not_P_174_booleanWitness₂ : ¬ P_174 BooleanWitness₂.{u} := fun ⟨_, h⟩ => by
  let f : BooleanWitness₂.{u} →+* BooleanWitness.{u} := RingHom.snd _ _
  have hf : Function.Surjective f := fun b => ⟨(0, b), rfl⟩
  have hne : RingHom.ker f ≠ ⊥ := fun hbot => by
    have : ((1, 0) : BooleanWitness₂.{u}) ∈ RingHom.ker f := by
      simp [f, RingHom.mem_ker]
    rw [hbot, Ideal.mem_bot] at this
    exact one_ne_zero (congrArg (fun p : BooleanWitness₂.{u} => p.1) this)
  exact not_P_171_booleanWitness
    (P_171.well_defined (RingHom.quotientKerEquivOfSurjective hf) (h _ hne))

end DartLean
