module

public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.Injectivity.SimpleInjectiveRules
public import DartLean.Slop.FPF.FPFSemiArtinianHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100136` — semiprime + essential socle ⟹ nonsingular (and essential socle) on both sides

**Citation** (`T_100136/CITE.yaml`): K. R. Goodearl, *Ring Theory: Nonsingular Rings and Modules*,
Dekker (1976), Exercise 1.10, p. 36: a semiprime ring with essential right socle is right and left
nonsingular.

**Strengthening.**  The conclusion is strengthened by `P_101` on both sides: the essential socle
transfers to the other side (`P_101_right_of_P_101_left`).  The entry is the first conjunct.

Proof (left-handed core, `T_100136Aux.core`), with `S = soc(_R R)`:
* every minimal left ideal is `R e` (Brauer), and `R e ∩ l(e) = 0`, so `Z_l ∩ S` contains no
  minimal left ideal; as it lies in the semisimple `S` it is `0`, and `S` essential forces
  `Z_l = 0`;
* for `R e` minimal, `e R` is a minimal right ideal (semiprime corner argument,
  `DartLean.FPFSemiArtinian.isAtom_span_singleton_op_of_semiprime`), so each `r e R` is zero or minimal: `S ⊆ soc(R_R)`;
* `l(S) ∩ S = 0` by semiprimeness, so `l(S) = 0`: every `x ≠ 0` has `0 ≠ x s ∈ x R ∩ S`, hence
  `soc(R_R) ⊇ S` is right essential; the right-hand nonsingularity is the left one in `Rᵐᵒᵖ`. -/

namespace T_100136Aux

open MulOpposite

variable {R : Type u} [Ring R]

/-- **Semiprime + essential left socle ⟹ left nonsingular.** -/
theorem P_73_left (hsemi : P_11 R) (hess : P_101.left R) : P_73.left R := by
  intro x hx
  by_contra hx0
  set Z : Ideal R := singularSubmodule R R with hZ
  have hZ0 : Z ≠ ⊥ := fun h => hx0 (by
    have : x ∈ Z := mem_singularSubmodule_self.mpr hx
    rwa [h, Submodule.mem_bot] at this)
  have hN : Ring.socle R ⊓ Z ≠ ⊥ := hess Z hZ0
  have : IsSemisimpleModule R ↥(Ring.socle R ⊓ Z) :=
    have : IsSemisimpleModule R (Submodule.comap (Ring.socle R).subtype (Ring.socle R ⊓ Z)) :=
      inferInstance
    IsSemisimpleModule.congr (Submodule.comapSubtypeEquivOfLe inf_le_left).symm
  obtain h | ⟨A, hAN, hA⟩ := IsSemisimpleModule.eq_bot_or_exists_simple_le (Ring.socle R ⊓ Z)
  · exact hN h
  · obtain ⟨e, he, he0, hAe⟩ :=
      exists_isIdempotentElem_of_isAtom hsemi ((isSimpleModule_iff_isAtom).mp hA)
    have heZ : e ∈ Z := (hAN (hAe ▸ Ideal.mem_span_singleton_self e)).2
    refine mem_singularSubmodule_self.mp heZ (Ideal.span {e}) (span_singleton_ne_bot he0)
      (le_bot_iff.mp fun z hz => ?_)
    obtain ⟨hz1, hz2⟩ := hz
    obtain ⟨w, rfl⟩ := mem_span_singleton_iff.mp hz2
    rw [SetLike.mem_coe, mem_leftAnnihilator_singleton, mul_assoc, he.eq] at hz1
    rw [Submodule.mem_bot, hz1]

/-- **Semiprime + essential left socle ⟹ essential right socle.** -/
theorem P_101_right_of_P_101_left (hsemi : P_11 R) (hess : P_101.left R) : P_101.right R := by
  intro K hK
  obtain ⟨x', hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  set x : R := unop x' with hx
  -- `l(S) = 0`
  have hlS : leftAnnihilator (Ring.socle R : Set R) = ⊥ := by
    by_contra hne
    refine hess _ hne (le_bot_iff.mp fun a ha => ?_)
    obtain ⟨ha1, ha2⟩ := ha
    rw [Submodule.mem_bot]
    refine hsemi a fun r => ?_
    rw [mul_assoc]
    exact ha2 _ ((Ring.socle R).smul_mem r ha1)
  have hex : ∃ s ∈ Ring.socle R, x * s ≠ 0 := by
    by_contra hc
    push Not at hc
    have : x ∈ leftAnnihilator (Ring.socle R : Set R) := fun s hs => hc s hs
    rw [hlS, Submodule.mem_bot, hx] at this
    exact hx0 (unop_injective this)
  obtain ⟨s, hs, hxs⟩ := hex
  refine (Submodule.ne_bot_iff _).mpr ⟨op (x * s), ⟨DartLean.SimpleInjectiveRules.op_mem_socle_op hsemi ((Ring.socle R).smul_mem x hs),
    ?_⟩, fun h => hxs (by simpa using congrArg unop h)⟩
  rw [op_mul, hx, op_unop]
  exact K.smul_mem _ hxK

/-- The left-handed core: semiprime + essential left socle ⟹ nonsingular on both sides and
essential right socle. -/
theorem core (hsemi : P_11 R) (hess : P_101.left R) :
    P_73.left R ∧ P_73.right R ∧ P_101.right R := by
  have hr := P_101_right_of_P_101_left hsemi hess
  exact ⟨P_73_left hsemi hess,
    P_73_left (R := Rᵐᵒᵖ) ((SymmetricRingProperty.symmetric_iff' R P_11).mp hsemi) hr, hr⟩

end T_100136Aux

variable {R : Type u} [Ring R]

/-- **T_100136, strengthened** (not a DaRT `LOG` id; rule in `T_100136/LOG.yaml`): Goodearl,
*Ring Theory: Nonsingular Rings and Modules*, Exercise 1.10 — a semiprime ring with essential
right socle is nonsingular on both sides; moreover its left socle is essential too. -/
@[dart_ring_theorem]
theorem T_100136 : P_11 R ∧ P_101.right R →
    (P_73.left R ∧ P_73.right R) ∧ (P_101.left R ∧ P_101.right R) := by
  rintro ⟨hsemi, hess⟩
  have hsemi' : P_11 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_11).mp hsemi
  obtain ⟨h73r, -, h101⟩ := T_100136Aux.core (R := Rᵐᵒᵖ) hsemi' hess
  have h101l : P_101.left R := P_101.well_defined (RingEquiv.opOp R).symm h101
  exact ⟨⟨T_100136Aux.P_73_left hsemi h101l, h73r⟩, h101l, hess⟩

end DartLean
