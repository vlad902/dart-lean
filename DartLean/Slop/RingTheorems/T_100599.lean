module

public import DartLean.Slop.RingTheorems.T_100517
public import DartLean.Slop.RingProperties.P_73.Def


@[expose] public section

universe u

namespace DartLean

/-! # `T_100599` — strongly connected ∧ left nonsingular ∧ nonzero left socle ⟺ division ring

**Citation:** K. R. Goodearl, *Ring Theory: Nonsingular Rings and Modules* (DaRT `PUB_000086`),
Proposition 1.24, pp. 34–35 (`T_100599/CITE.yaml`; stated there for right modules): a simple
module is either singular or projective.  For a minimal left ideal `L = R y` of a left nonsingular
ring, `L ≅ R / l(y)` is not singular (else `y ∈ Z(_R R) = 0`), so `l(y)` is a direct summand of `R`,
`R = l(y) ⊕ R e` with `R e ≅ L` (the proof of Goodearl's Corollary 1.26 records `S ≅ e R`).  When
`0` and `1` are the only idempotents, `e = 1` (as `R e ≠ 0`), so `l(y) = 0` and `R ≅ L` is a simple
left module: `R` is a division ring.

**Proof formalized.** Pick `0 ≠ y` in a minimal left ideal `L`.  Since `l(y)` is not essential,
some `c ≠ 0` has `R c ∩ l(y) = 0`.  Then `c y ≠ 0`, so `y = s c y`, and `e = s c` is idempotent
with `e y = y`; hence `e = 1`.  So `R c = R` and `l(y) = 0`.  For `a ≠ 0`, `a y ≠ 0` generates
`L ∋ y`, so `y = t a y` and `t a = 1`: every nonzero left ideal is `R`.

**Strengthening.** The rule is an `↔`: a division ring is strongly connected, left nonsingular
and has nonzero left socle.  Companion of `T_100517` (semiprime in place of left
nonsingular).  None of the three hypotheses can be dropped (`ℤ/4`, `ℤ`, `𝔽₂ × 𝔽₂`), and strongly
connected cannot be weakened to directly irreducible (upper-triangular `2 × 2` matrices over a
field are hereditary, hence nonsingular, with nonzero socle). -/

variable {R : Type u} [Ring R]

/-- Forward direction, left-handed: strongly connected ∧ left nonsingular ∧ nonzero left socle
⟹ division ring. -/
theorem P_2_of_P_37_of_P_73_left_of_P_100_left (S : Type u) [Ring S] (h37 : P_37 S)
    (h73 : P_73.left S) (h100 : P_100.left S) : P_2 S := by
  have hns : IsLeftNonsingular S := h73
  have hs : Ring.socle S ≠ ⊥ := h100
  obtain ⟨L, hL⟩ : ∃ L : Ideal S, IsAtom L := by
    by_contra h
    push Not at h
    refine hs ?_
    rw [socle_eq_sSup_atoms]
    exact sSup_eq_bot.mpr fun U hU' => absurd hU' (h U)
  -- Every nonzero element of `L` generates it.
  have hgen : ∀ z ∈ L, z ≠ 0 → ∀ w ∈ L, ∃ s : S, w = s * z := by
    intro z hz hz0 w hw
    have hle : Ideal.span ({z} : Set S) ≤ L := (Ideal.span_singleton_le_iff_mem L).2 hz
    rcases hL.le_iff.1 hle with h | h
    · exact absurd (h ▸ Ideal.mem_span_singleton_self z) (by simpa using hz0)
    · obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (h ▸ hw : w ∈ Ideal.span ({z} : Set S))
      exact ⟨s, hs.symm⟩
  obtain ⟨y, hyL, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL.1
  -- `l(y)` is not essential.
  have hness : ¬ IsEssential (leftAnnihilator ({y} : Set S)) := fun h => hy0 (hns y h)
  simp only [IsEssential, not_forall, not_not, exists_prop] at hness
  obtain ⟨K, hK0, hKl⟩ := hness
  obtain ⟨c, hcK, hc0⟩ := (Submodule.ne_bot_iff K).mp hK0
  have hcan : ∀ r : S, r * c * y = 0 → r * c = 0 := by
    intro r hr
    have hm : r * c ∈ leftAnnihilator ({y} : Set S) ⊓ K :=
      ⟨mem_leftAnnihilator_singleton.mpr hr, K.smul_mem r hcK⟩
    rw [hKl] at hm
    exact hm
  have hcy0 : c * y ≠ 0 := fun h => hc0 (by simpa using hcan 1 (by simpa using h))
  obtain ⟨s, hs⟩ := hgen (c * y) (L.smul_mem c hyL) hcy0 y hyL
  have hey : s * c * y = y := by rw [mul_assoc, ← hs]
  have hidem : IsIdempotentElem (s * c) := by
    have h0 : (s * c * s - s) * c = 0 := by
      refine hcan _ ?_
      have : (s * c * s - s) * c * y = s * c * (s * c * y) - s * c * y := by noncomm_ring
      rw [this, hey, hey, sub_self]
    rw [sub_mul, sub_eq_zero] at h0
    change s * c * (s * c) = s * c
    calc s * c * (s * c) = s * c * s * c := by noncomm_ring
      _ = s * c := h0
  have he1 : s * c = 1 := by
    rcases h37 _ hidem with h | h
    · exact absurd (by rw [← hey, h, zero_mul]) hy0
    · exact h
  -- `l(y) = 0`.
  have hly : ∀ r : S, r * y = 0 → r = 0 := by
    intro r hr
    have h := hcan (r * s) (by rw [mul_assoc r s c, he1, mul_one, hr])
    rwa [mul_assoc, he1, mul_one] at h
  refine P_2_of_isAtom_top S ⟨fun h => hL.1 (eq_bot_iff.mpr (h ▸ le_top)), fun b hb => ?_⟩
  by_contra hb0
  obtain ⟨a, hab, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb0
  have hay0 : a * y ≠ 0 := fun h => ha0 (hly a h)
  obtain ⟨t, ht⟩ := hgen (a * y) (L.smul_mem a hyL) hay0 y hyL
  have hta : t * a = 1 := by
    have := hly (1 - t * a) (by rw [sub_mul, one_mul, mul_assoc, ← ht, sub_self])
    rw [sub_eq_zero] at this
    exact this.symm
  exact hb.ne (eq_top_iff.mpr fun x _ => by
    rw [← mul_one x, ← hta, ← mul_assoc]; exact b.smul_mem _ hab)

/-- A division ring is left nonsingular. -/
theorem P_73_left_of_P_2 (S : Type u) [Ring S] (h : P_2 S) : P_73.left S := by
  obtain ⟨hnt, hu⟩ := h
  intro x hx
  have h := hx ⊤ (by simp)
  rw [inf_top_eq] at h
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨u, rfl⟩ := hu r hr0
  have hux : (u : S) * x = 0 := mem_leftAnnihilator_singleton.mp hr
  simpa using congrArg ((↑u⁻¹ : S) * ·) hux

/-- **T_100599** (matching `T_100599/LOG.yaml`, side codes `0:37 ∧ 2:73 ∧ 2:100 ⟺ 0:2`): a ring whose
only idempotents are `0` and `1`, which is left nonsingular and has nonzero left socle, is a
division ring, and conversely. -/
@[dart_ring_theorem]
theorem T_100599 : P_37 R ∧ P_73.left R ∧ P_100.left R ↔ P_2 R := by
  constructor
  · rintro ⟨h37, h73, h100⟩
    exact P_2_of_P_37_of_P_73_left_of_P_100_left R h37 h73 h100
  · intro h
    obtain ⟨-, h37, h100⟩ := P_11_P_37_P_100_left_of_P_2 R h
    exact ⟨h37, P_73_left_of_P_2 R h, h100⟩

/-- **T_100599, mirror** (side codes `0:37 ∧ 3:73 ∧ 3:100 ⟺ 0:2`). -/
theorem T_100599_right : P_37 R ∧ P_73.right R ∧ P_100.right R ↔ P_2 R := by
  rw [SymmetricRingProperty.symmetric_iff' R P_37, SymmetricRingProperty.symmetric_iff' R P_2]
  exact T_100599 (R := Rᵐᵒᵖ)

end DartLean
