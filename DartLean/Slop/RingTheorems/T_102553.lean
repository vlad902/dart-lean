module

public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.CountableIBNHelpers
public import DartLean.Slop.Socle.Socle

@[expose] public section

universe u

namespace DartLean

/-! # `T_102553` — subdirectly irreducible ∧ simple-injective (L) ∧ countable ⟹ f.g. socle (L)

**Statement** (`T_102553/LOG.yaml`, side codes `0:178 ∧ 2:107 ∧ 0:149 ⟹ 2:99`): *in a
subdirectly irreducible, left simple-injective, countable ring the left socle is finitely
generated*.

**Proof.**  The proof is direct, using the countable simple-injective helper
`CountableIBN.finite_of_countable`.

The left socle is the supremum of the `R`-isotypic components of `_R R`
(`socle_eq_sSup_isotypicComponents`).  Each isotypic component is a two-sided ideal; distinct
components are disjoint.  Subdirect irreducibility (`P_178`) supplies a nonzero monolith contained
in every nonzero two-sided ideal, so there can be at most one isotypic component
(`subsingleton_isotypicComponents`).  If there is none the socle is `⊥`; otherwise the socle is
the unique component `C`, which is isotypic of some simple type `W`, so as a left module
`C ≃ₗ ⊕_ι W`.  Since `R` is countable and left simple-injective, `CountableIBN.finite_of_countable`
forces `ι` to be finite.  Hence `length C = |ι| · length W = |ι| < ⊤`, so `C` is Noetherian
and finitely generated, i.e. `P_99.left R`.

No published source is known; the proof is this project's own.
-/

namespace SICountableSocle

variable {R : Type u} [Ring R]

/-- The left socle is the supremum of the isotypic components of the regular left module. -/
theorem socle_eq_sSup_isotypicComponents :
    Ring.socle R = sSup (isotypicComponents R R) := by
  apply le_antisymm
  · rw [Ring.socle_def]
    refine sSup_le fun p hp => ?_
    exact le_trans (Submodule.le_isotypicComponent p) (le_sSup ⟨p, hp, rfl⟩)
  · rw [Ring.socle_def]
    refine sSup_le fun p hp => ?_
    obtain ⟨S, hS, rfl⟩ := hp
    simpa [Ring.socle_def] using
      (le_socle_of_isSemisimpleModule (isotypicComponent R R S))

/-- Under subdirect irreducibility, the regular left module has at most one isotypic component. -/
theorem subsingleton_isotypicComponents (h178 : P_178 R) :
    Subsingleton (isotypicComponents R R) := by
  obtain ⟨H, hHne, hHmin⟩ := h178
  have hHas : H.asIdeal ≠ ⊥ := by
    intro h
    apply hHne
    apply TwoSidedIdeal.ext
    intro x
    have hx := congrArg (fun I : Ideal R => x ∈ I) h
    simpa [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_bot] using hx
  have hmem : ∀ c : isotypicComponents R R, (H.asIdeal : Set R) ⊆ (c.val : Set R) := by
    intro c
    let I : Ideal R := c.val
    have hc_two : I.IsTwoSided :=
      isFullyInvariant_iff_isTwoSided.mp
        (Submodule.IsFullyInvariant.of_mem_isotypicComponents c.property)
    have : I.IsTwoSided := hc_two
    have hc_ne : I ≠ ⊥ := (bot_lt_isotypicComponents c.property).ne'
    have hc_to_ne : I.toTwoSided ≠ ⊥ := by
      intro h
      apply hc_ne
      have := congrArg TwoSidedIdeal.asIdeal h
      simpa using this
    intro x hx
    have hxH : x ∈ H := by simpa [TwoSidedIdeal.mem_asIdeal] using hx
    have hxc : x ∈ I.toTwoSided := hHmin I.toTwoSided hc_to_ne hxH
    exact Ideal.mem_toTwoSided.mp hxc
  refine ⟨fun c d => ?_⟩
  by_contra hne
  have hdisj : Disjoint c.val d.val :=
    ((sSupIndep_iff _).mp (sSupIndep_isotypicComponents R R)).pairwiseDisjoint hne
  have hinf : c.val ⊓ d.val = ⊥ := disjoint_iff.mp hdisj
  obtain ⟨x, hxH, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hHas
  have hxcd : x ∈ c.val ⊓ d.val := ⟨hmem c hxH, hmem d hxH⟩
  rw [hinf, Submodule.mem_bot] at hxcd
  exact hx0 hxcd

/-- **Core of `T_102553`**: subdirectly irreducible ∧ left simple-injective ∧ countable ⟹
finitely generated left socle. -/
theorem fg_socle (h178 : P_178 R) (h107 : P_107.left R) (h149 : P_149 R) :
    (Ring.socle R).FG := by
  classical
  have : Countable R := h149
  have hsub := subsingleton_isotypicComponents (R := R) h178
  have hsoc := socle_eq_sSup_isotypicComponents (R := R)
  rcases isEmpty_or_nonempty (isotypicComponents R R) with hE | hne
  · have hbot : Ring.socle R = ⊥ := by
      rw [hsoc]
      have hempty : isotypicComponents R R = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx => hE.false ⟨x, hx⟩
      rw [hempty, sSup_empty]
    rw [hbot]
    exact Submodule.fg_bot
  · obtain ⟨c⟩ := hne
    have hsup : sSup (isotypicComponents R R) = c.val := by
      apply le_antisymm
      · refine sSup_le fun d hd => ?_
        have hcd : (⟨d, hd⟩ : isotypicComponents R R) = c := Subsingleton.elim _ _
        exact le_of_eq (congrArg Subtype.val hcd)
      · exact le_sSup c.property
    have hsoc_eq : Ring.socle R = c.val := by rw [hsoc, hsup]
    obtain ⟨W, hW, hcW⟩ := c.property
    have hI : IsIsotypicOfType R c.val W := by
      rw [hcW]
      exact IsIsotypicOfType.isotypicComponent R R W
    obtain ⟨ι, ⟨e⟩⟩ := hI.linearEquiv_finsupp
    have : Finite ι := CountableIBN.finite_of_countable h107 W c.val e
    have hlen : Module.length R c.val ≠ ⊤ := by
      rw [e.length_eq, Module.length_finsupp, Module.length_eq_one_iff.mpr hW, mul_one]
      exact ENat.card_lt_top_of_finite.ne
    have : IsFiniteLength R c.val := Module.length_ne_top_iff.mp hlen
    have : IsNoetherian R c.val := (isFiniteLength_iff_isNoetherian_isArtinian.mp this).1
    have hfg : c.val.FG := Module.Finite.iff_fg.mp inferInstance
    rw [hsoc_eq]
    exact hfg

end SICountableSocle

variable {R : Type u} [Ring R]

/-- **T_102553** (matching `T_102553/LOG.yaml`, side codes `0:178 ∧ 2:107 ∧ 0:149 ⟹ 2:99`):
*subdirectly irreducible ∧ left simple-injective ∧ countable ⟹ finitely generated left socle.* -/
@[dart_ring_theorem]
theorem T_102553 : P_178 R ∧ P_107.left R ∧ P_149 R → P_99.left R :=
  fun ⟨h178, h107, h149⟩ => SICountableSocle.fg_socle h178 h107 h149

end DartLean
