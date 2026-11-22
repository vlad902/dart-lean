module

public import DartLean.RingProperties.P_4.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.Socle.ModuleSocle

@[expose] public section

universe u

namespace DartLean

/-! # `T_100866` — semiprime ∧ top simple ∧ nonzero left socle ⟺ simple Artinian

The informal rule was the implication `⟹`; the converse is elementary, so the theorem is stated as
an iff.

**Proof** (`⟹`).  Elementary; no published source is known, so this is the project's own
proof.  Let `S = soc(_R R) ≠ 0`, a two-sided ideal with `J S = 0` (`J = J(R)`).
1. *`S ∩ J = 0`.*  For `x ∈ S ∩ J` and any `r`, `x r x = x (r x) ∈ J S = 0`; semiprime gives `x = 0`.
2. *`S` contains a unit.*  Pick `0 ≠ s₀ ∈ S`; by 1 its image in the simple ring `R/J` is nonzero,
   and the image of `S` is a two-sided ideal of `R/J`, so it contains `1`: some `s ∈ S` has
   `1 - s ∈ J`, hence `s` is a unit.
3. So `S = R`: `R` is semisimple, `J = 0`, and `R ≅ R/J` is simple; i.e. `R` is simple Artinian.

(`⟸`).  A simple Artinian ring is semisimple: `J = 0` (so `R/J ≅ R` is simple), `soc = R ≠ 0`,
and it is semiprime (`R a = R e` with `e = c a` idempotent; `a R a = 0` gives `e = c a c a = 0`,
so `a = a e = 0`). -/

namespace SemiprimeTopSimpleSocle

variable {R : Type u} [Ring R]

/-- A semisimple ring is semiprime. -/
theorem semiprime_of_isSemisimpleRing [IsSemisimpleRing R] : P_11 R := by
  intro a ha
  obtain ⟨p, hp⟩ := exists_isCompl (Ideal.span ({a} : Set R))
  obtain ⟨e, he, e', he', hee⟩ :=
    Submodule.mem_sup.mp (hp.sup_eq_top ▸ Submodule.mem_top (x := (1 : R)))
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp he
  have hae : a = a * (c * a) := by
    have hdis : a * e' ∈ Ideal.span ({a} : Set R) ⊓ p := by
      refine ⟨?_, p.smul_mem a he'⟩
      have : a * e' = a - a * (c * a) := by
        rw [eq_sub_iff_add_eq, add_comm, ← mul_add, hee, mul_one]
      rw [this]
      exact Ideal.sub_mem _ (Ideal.mem_span_singleton_self a)
        (Ideal.mul_mem_left _ a he)
    rw [hp.inf_eq_bot, Submodule.mem_bot] at hdis
    calc a = a * (c * a + e') := by rw [hee, mul_one]
      _ = a * (c * a) := by rw [mul_add, hdis, add_zero]
  calc a = a * (c * a) := hae
    _ = 0 := by rw [← mul_assoc, ha c]

/-- The `⟹` direction. -/
theorem P_4_of (h11 : P_11 R) (h29 : P_29 R) (h100 : P_100.left R) : P_4 R := by
  set S := Ring.socle R
  set J := Ring.jacobson R
  have hSJ : ∀ x ∈ S, x ∈ J → x = 0 := fun x hxS hxJ =>
    h11 x fun r => by
      rw [mul_assoc]
      exact jacobson_mul_socle_eq_zero hxJ (S.smul_mem r hxS)
  obtain ⟨s₀, hs₀S, hs₀⟩ := (Submodule.ne_bot_iff _).mp h100
  have : IsSimpleRing (R ⧸ J) := h29
  -- the image of `S` in `R ⧸ J`, as a two-sided ideal
  let I : TwoSidedIdeal (R ⧸ J) := TwoSidedIdeal.mk' {q | ∃ s ∈ S, Ideal.Quotient.mk J s = q}
    ⟨0, S.zero_mem, map_zero _⟩
    (by rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩; exact ⟨s + t, S.add_mem hs ht, map_add _ _ _⟩)
    (by rintro _ ⟨s, hs, rfl⟩; exact ⟨-s, S.neg_mem hs, map_neg _ _⟩)
    (by
      rintro x _ ⟨s, hs, rfl⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨r * s, S.smul_mem r hs, map_mul _ _ _⟩)
    (by
      rintro _ y ⟨s, hs, rfl⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨s * r, Ideal.mul_mem_right _ _ hs, map_mul _ _ _⟩)
  have h1 : (1 : R ⧸ J) ∈ I := by
    refine IsSimpleRing.one_mem_of_ne_zero_mem I (x := Ideal.Quotient.mk J s₀) ?_
      ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr ⟨s₀, hs₀S, rfl⟩)
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact fun h => hs₀ (hSJ s₀ hs₀S h)
  obtain ⟨s, hsS, hs1⟩ : ∃ s ∈ S, Ideal.Quotient.mk J s = 1 := by
    exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp h1
  have hj : s - 1 ∈ J := by
    rw [← Ideal.Quotient.eq, hs1, map_one]
  have hsu : IsUnit s := by
    have := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hj 1
    simpa using this
  have hStop : S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨u, rfl⟩ := hsu
    have : x = (x * ↑u⁻¹) * u := by rw [mul_assoc, Units.inv_mul, mul_one]
    rw [this]
    exact S.smul_mem _ hsS
  have : IsSemisimpleRing R := (socle_eq_top_iff_isSemisimpleRing R).mp hStop
  refine ⟨?_, inferInstance⟩
  exact IsSimpleRing.of_ringEquiv
    ((Ideal.quotEquivOfEq (IsSemisimpleRing.jacobson_eq_bot R)).trans (RingEquiv.quotientBot R)) h29

/-- The `⟸` direction. -/
theorem of_P_4 (h4 : P_4 R) : P_11 R ∧ P_29 R ∧ P_100.left R := by
  obtain ⟨hs, ha⟩ := h4
  have : IsSemisimpleRing R := IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr ha
  refine ⟨semiprime_of_isSemisimpleRing, ?_, ?_⟩
  · exact IsSimpleRing.of_ringEquiv
      ((Ideal.quotEquivOfEq (IsSemisimpleRing.jacobson_eq_bot R)).trans
        (RingEquiv.quotientBot R)).symm hs
  · change Ring.socle R ≠ ⊥
    rw [(socle_eq_top_iff_isSemisimpleRing R).mpr this]
    exact top_ne_bot

end SemiprimeTopSimpleSocle

variable {R : Type u} [Ring R]

/-- **`T_100866`** (DaRT row `0:11 ∧ 0:29 ∧ 2:100 ⟺ 0:4`): a ring is semiprime, top simple and has
nonzero left socle iff it is simple Artinian. -/
@[dart_ring_theorem]
theorem T_100866 : P_11 R ∧ P_29 R ∧ P_100.left R ↔ P_4 R :=
  ⟨fun ⟨h11, h29, h100⟩ => SemiprimeTopSimpleSocle.P_4_of h11 h29 h100,
    SemiprimeTopSimpleSocle.of_P_4⟩

/-- The mirror (`0:11 ∧ 0:29 ∧ 3:100 ⟺ 0:4`), applied by the engine since the row is
`symmetric: false`. -/
theorem T_100866_right : P_11 R ∧ P_29 R ∧ P_100.right R ↔ P_4 R := by
  rw [SymmetricRingProperty.symmetric_iff' R P_11, SymmetricRingProperty.symmetric_iff' R P_29,
    SymmetricRingProperty.symmetric_iff' R P_4]
  exact T_100866 (R := Rᵐᵒᵖ)

end DartLean
