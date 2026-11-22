module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_49.Def
public import DartLean.Slop.Excellence.ArtinianNotJ0
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_49.Dimension
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.Distributive.PreValuationDistributive

@[expose] public section

/-! # `R_49`: ring-property facts

Proofs of `P_m` facts about `R_49` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_49 : P_1 R_49 := by
  dsimp [P_1, R_49]
  infer_instance

end

section

@[dart_ring_property]
theorem P_23_R_49 : P_23 R_49 := by
  dsimp [P_23, R_49]
  infer_instance

end

section

/-! ### `RING_000049 = ℝ[x]/(x²)` is not nonsingular (`PROP_000073`, **lacks**, both sides)

DART's reason: `ann((x)) = (x)`, which is essential in `R`.  Indeed the ideal lattice of
`ℝ[ε]` is the three-element chain `⊥ ⊂ (ε) ⊂ ⊤` (`DualNumber.ideal_trichotomy`), so `(ε)` meets
every nonzero ideal, and `ε · ε = 0` puts `(ε)` inside the left annihilator of `ε`.  Hence
`l(ε)` is essential while `ε ≠ 0`, so the left singular ideal is nonzero. -/

/-- `(ε)` is an essential ideal of `ℝ[ε]`: it is the unique minimal nonzero ideal. -/
theorem isEssential_span_eps_49 : IsEssential (Ideal.span {eps_49}) := by
  intro K hK
  rcases R_49_ideal_trichotomy K with rfl | rfl | rfl
  · exact absurd rfl hK
  · rw [inf_idem]; exact span_eps_49_ne_bot
  · rw [inf_top_eq]; exact span_eps_49_ne_bot

/-- The left annihilator of `ε` is essential, so `ε` lies in the (left) singular ideal. -/
theorem isEssential_leftAnnihilator_eps_49 : IsEssential (leftAnnihilator {eps_49}) :=
  IsEssential.mono
    ((Ideal.span_singleton_le_iff_mem _).mpr
      (mem_leftAnnihilator_singleton.mpr eps_49_mul_eps_49))
    isEssential_span_eps_49

theorem not_isLeftNonsingular_R_49 : ¬ IsLeftNonsingular R_49 := fun h ↦
  eps_49_ne_zero (h eps_49 isEssential_leftAnnihilator_eps_49)

/-! **`RING_000049` lacks `PROP_000073` on both sides.** -/

/-- `PROP_000073` for `RING_000049`, **left** — see the note above. -/
@[dart_ring_property]
theorem not_P_73_left_R_49 : ¬ P_73.left R_49 := not_isLeftNonsingular_R_49

/-- `PROP_000073` for `RING_000049`, **right** — see the note above. -/
@[dart_ring_property]
theorem not_P_73_right_R_49 : ¬ P_73.right R_49 :=
  fun h ↦ not_isLeftNonsingular_R_49
  ((RingProperty.left_iff_right_of_isMulCommutative
  (P := P_73) CommMagma.to_isCommutative).mpr h)

end

section

/-! ### `RING_000049 = ℝ[x]/(x²)` is uniserial (`PROP_000076`)

DART records `PROP_000076` true on both sides, "has exactly three ideals".

`R_49 = DualNumber ℝ = ℝ ⋉ ℝ`: an element `(a, b)` is a unit as soon as `a ≠ 0`, and the elements
with `a = 0` are pairwise comparable for divisibility because `ℝ` is a field.  So the ideals are
`0 ⊂ (ε) ⊂ R`, a chain (`preValuationRing_dualNumber`). -/

theorem preValuationRing_R_49 : PreValuationRing R_49 := preValuationRing_dualNumber ℝ

/-- **`PROP_000076` ("uniserial") holds for `RING_000049` on the left.** -/
@[dart_ring_property]
theorem P_76_left_R_49 : P_76.left R_49 :=
  have := preValuationRing_R_49
  P_76_left_of_preValuationRing R_49

/-- **`PROP_000076` ("uniserial") holds for `RING_000049` on the right.** -/
@[dart_ring_property]
theorem P_76_right_R_49 : P_76.right R_49 :=
  RingProperty.right_of_isMulCommutative CommMagma.to_isCommutative P_76_left_R_49

end

section

/-! ### `RING_000049 = ℝ[x]/(x²)` is not J-0 (`PROP_000142`, **lacks**, both sides)

DART's reason reads *"Artinian and nonreduced means its regular locus is empty"*.  **As stated
that is false** — `k × k[t]/(t²)` is Artinian and nonreduced but *is* J-0, since the localization
at the prime cutting out the first factor is `k`, a regular local ring.  What is true, and what
this ring satisfies, is the **local** statement (`not_P_142_of_isLocalRing`, from
`DartLean/Slop/Excellence/ArtinianNotJ0.lean`): a Noetherian *local* ring of Krull dimension `0` which is
not a field has empty regular locus.

`R_49` is local (`P_23_R_49`), Artinian, of dimension `0`, and is not a field (it is not
reduced: `ε² = 0 ≠ ε`). -/

/-- **`RING_000049` lacks `PROP_000142`.**  `P_142` is symmetric, so this covers both recorded
sides. -/
@[dart_ring_property]
theorem not_P_142_R_49 : ¬ P_142 R_49 :=
  haveI : IsLocalRing R_49 := P_23_R_49
  haveI : IsNoetherianRing R_49 := IsNoetherianRing.of_finite ℝ R_49
  not_P_142_of_isLocalRing R_49 R_49_not_isField

end

section

@[dart_ring_property]
theorem not_P_149_R_49 : ¬ P_149 R_49 := by
  dsimp [P_149]
  intro h
  have hle : Cardinal.mk R_49 ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr h
  rw [R_49_card_eq] at hle
  exact absurd hle (not_le.mpr (lt_of_le_of_ne Cardinal.aleph0_le_continuum
    (Cardinal.aleph0_lt_continuum.ne)))

end

end DartLean
