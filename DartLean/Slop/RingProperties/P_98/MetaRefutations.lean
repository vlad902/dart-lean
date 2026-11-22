module

public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.Rings.R_100015.Def
public import DartLean.Slop.Products.PiCentralIdempotent
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.Products.PiSocle
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Hand-written refutations for `P_98` -/

namespace DartLean

/-- `PROP_000098` is not inherited by centres (`METAPROP_000010`): `𝔽₂[Q₈] = R_25` has it,
but its centre (local, `𝔪² = 0`, with the two independent minimal ideals spanned by the class
sums `a + a³` and `x + xa²`) does not.  See `DartLean/Slop/Rings/R_100015/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_98.{u} : ¬ MP_10.{u} P_98 :=
  R_100015.not_MP_10_of_R_25 (P_98.ulift_iff.mpr P_98_left_R_25)
    (fun h => R_100015.not_P_98_C (P_98.ulift_iff.mp h))

section

universe u

/-! # Metaproperties of `P_98` ("simple socle": `soc(R)` is a simple left module)

DART records no positive metaproperty for `PROP_000098` that this file needs to carry; the
results below are DART-unrecorded findings.
-/

theorem P_98_qWitness : P_98.left QWitness.{u} := by
  dsimp [P_98, RingProperty.left]
  rw [QWitness.socle_eq_top]
  exact IsSimpleModule.congr (Submodule.topEquiv (R := QWitness.{u}) (M := QWitness.{u}))

/-! ## Products (`MP_5` / `MP_6`): false already at `n = 2`

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000098`).

`P_98` is not a chain condition that survives finite products and breaks for infinite ones: it
dies **immediately at `|ι| = 2`**, for the same reason as the indecomposability family.  The socle of a finite product is the product of the socles
(`PiSocle.socle_pi`), so a product of two *simple-socle* rings has a socle that is a direct sum of
two nonzero modules, and such a sum is never simple — the two summands are proper nonzero
submodules.  Concretely, `soc(ℚ × ℚ) = ℚ × ℚ`, which has `ℚ × 0` strictly between `⊥` and `⊤`. -/

/-- `⊤` is not a minimal left ideal of a ring carrying an idempotent other than `0` and `1`: the
left ideal `Ae` lies strictly between `⊥` and `⊤` (if `re = 1` then multiplying on the right by
`e` gives `e = 1`).  Centrality is not used. -/
theorem not_isAtom_top_of_idempotent {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)
    (h0 : e ≠ 0) (h1 : e ≠ 1) : ¬ IsAtom (⊤ : Ideal A) := by
  intro hatom
  have hne : Ideal.span ({e} : Set A) ≠ ⊥ := by
    intro h
    exact h0 (by simpa using (Submodule.span_singleton_eq_bot).mp h)
  have hlt : Ideal.span ({e} : Set A) < ⊤ := by
    refine lt_of_le_of_ne le_top fun h => h1 ?_
    have h1mem : (1 : A) ∈ Ideal.span ({e} : Set A) := h ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h1mem
    have hq : r * e * e = r * e := by rw [mul_assoc, he.eq]
    rw [hr, one_mul] at hq
    exact hq
  exact hne (hatom.2 _ hlt)

/-- **`ℚ × ℚ` does not have a simple socle.**  Its socle is everything (`PiSocle.socle_pi` plus
`QWitness.socle_eq_top`), and `⊤` is not an atom because `pairIdem = (1,0)` is a nontrivial
idempotent. -/
theorem not_P_98_piPairWitness : ¬ P_98.left PiPairWitness.{u} := by
  dsimp [P_98, RingProperty.left]
  rw [isSimpleModule_iff_isAtom,
    PiSocle.socle_eq_top_of_pi (R := fun _ : PairIndex.{u} => QWitness.{u})
      (fun _ => QWitness.socle_eq_top)]
  exact not_isAtom_top_of_idempotent pairIdem_isIdempotentElem pairIdem_ne_zero pairIdem_ne_one

/-- **`MP_5` is FALSE for `P_98`.**  `QWitness = ULift ℚ` has a simple socle, `QWitness × QWitness`
does not. -/
@[dart_metaproperty]
theorem not_MP_5_P_98 : ¬ MP_5.{u} P_98 :=
  not_MP_5_of_qWitness_pair P_98_qWitness not_P_98_piPairWitness

/-! ### Power series rings (`MP_14`) — **REFUTED** -/

end

section

universe u

/-- **`MP_11` ("is local") is FALSE for `P_98`.**  DART-unrecorded.  `𝔽₂ × 𝔽₂` is Boolean, so every
stalk is a field, whose socle is simple; but the socle of `𝔽₂ × 𝔽₂` is everything, and `⊤` is not
an atom because of the idempotent `(1, 0)` (`not_isAtom_top_of_idempotent`). -/
@[dart_metaproperty]
theorem not_MP_11_P_98 : ¬ MP_11.{u} P_98 := by
  have h2 : ∀ z : ZMod 2, z * z = z := by decide
  refine not_MP_11_of_boolean_witness (B := ∀ _ : PairIndex.{u}, F2Witness.{u})
    (fun a => funext fun i => ULift.ext (h2 (a i).down)) ?_ ?_
  · intro K _ hK
    let := hK.toField
    change IsSimpleModule K (Ring.socle K)
    rw [(socle_eq_top_iff_isSemisimpleRing K).2 inferInstance]
    exact IsSimpleModule.congr (Submodule.topEquiv (R := K) (M := K))
  · change ¬ IsSimpleModule _ (Ring.socle _)
    rw [isSimpleModule_iff_isAtom,
      PiSocle.socle_eq_top_of_pi (R := fun _ : PairIndex.{u} => F2Witness.{u})
        (fun _ => (socle_eq_top_iff_isSemisimpleRing _).2 inferInstance)]
    exact not_isAtom_top_of_idempotent (isIdempotentElem_piSingle_one (ULift.up 0))
      (piSingle_one_ne_zero _) (piSingle_one_ne_one (i := ULift.up 0) (j := ULift.up 1) (by simp))

end

end DartLean
