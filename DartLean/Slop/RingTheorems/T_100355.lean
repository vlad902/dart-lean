module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_92.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_178.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100355` — a commutative subdirectly irreducible local ring is continuous

**Source** (extended here, so not the rule's citation): M. F. Yousif, *On continuous rings*, J. Algebra 191 (1997)
495–509, Proposition 1.14: every commutative subdirectly irreducible local ring is continuous.

**Generalization** (the tagged `T_100355`, `T_100355/LOG.yaml`): the CS half needs no locality —
a commutative subdirectly irreducible ring is CS on both sides.  This part goes beyond Yousif's
statement (it is the easy half of his argument).  Locality is genuinely needed for C2: dropping it
clashes with DaRT's `RING_000063`.

Proof.  Let `s ≠ 0` lie in the heart (the minimal nonzero ideal); `s` lies in every nonzero ideal,
so any two nonzero ideals meet (the ring is uniform).  Hence the only direct summands are `0` and
`R`, and every nonzero ideal is essential in `R`: this is CS.  For C2, an ideal `I ≅ R` is `R a`
with `ann(a) = 0`, `a` the preimage of `1`.  If `a` is not a unit it lies in the maximal ideal; if
`a s ≠ 0` then `s ∈ R (a s)`, `s = r a s`, and `1 - r a` is a unit, so `s = 0`; hence `a s = 0`
and `s ∈ ann(a) = 0`, a contradiction.  So `a` is a unit and `I = R`. -/

section CommSI

variable {R : Type u} [CommRing R]

/-- In a commutative subdirectly irreducible ring there is a nonzero element lying in every
nonzero ideal (any nonzero element of the heart). -/
theorem exists_mem_of_ne_bot_of_P_178 (h : P_178 R) :
    ∃ s : R, s ≠ 0 ∧ ∀ K : Ideal R, K ≠ ⊥ → s ∈ K := by
  obtain ⟨H, hH, hmin⟩ := h
  obtain ⟨s, hsH, hs0⟩ : ∃ s ∈ H, s ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hH (TwoSidedIdeal.ext fun x => ⟨fun hx => by simpa using hcon x hx,
      fun hx => by rw [TwoSidedIdeal.mem_bot] at hx; exact hx ▸ H.zero_mem⟩)
  refine ⟨s, hs0, fun K hK => ?_⟩
  have hK' : K.toTwoSided ≠ ⊥ := by
    intro hc
    apply hK
    rw [← Ideal.asIdeal_toTwoSided K, hc, TwoSidedIdeal.bot_asIdeal]
  exact Ideal.mem_toTwoSided.mp (hmin _ hK' hsH)

/-- In a commutative subdirectly irreducible ring a direct summand is `⊥` or `⊤`. -/
theorem eq_bot_or_eq_top_of_isCompl_of_P_178 (h : P_178 R) {D D' : Ideal R}
    (hD : IsCompl D D') : D = ⊥ ∨ D = ⊤ := by
  obtain ⟨s, hs0, hs⟩ := exists_mem_of_ne_bot_of_P_178 h
  by_cases hD0 : D = ⊥
  · exact Or.inl hD0
  · right
    by_cases hD'0 : D' = ⊥
    · simpa [hD'0] using hD.sup_eq_top
    · exfalso
      have : s ∈ D ⊓ D' := ⟨hs D hD0, hs D' hD'0⟩
      rw [hD.inf_eq_bot, Submodule.mem_bot] at this
      exact hs0 this

/-- **CS half of `T_100355`**: a commutative subdirectly irreducible ring is (left) CS. -/
theorem P_110_left_of_comm_of_P_178 (h : P_178 R) : P_110.left R := by
  obtain ⟨s, hs0, hs⟩ := exists_mem_of_ne_bot_of_P_178 h
  intro I hI
  refine ⟨⊤, ⟨⊥, isCompl_top_bot⟩, le_top, fun K _ hK hcon => hs0 ?_⟩
  have : s ∈ I ⊓ K := ⟨hs I hI, hs K hK⟩
  rwa [hcon, Submodule.mem_bot] at this

/-- **Left-handed core of `T_100355`**: a commutative subdirectly irreducible local ring is
(left) continuous. -/
theorem P_92_left_of_comm_of_P_178_of_isLocalRing [IsLocalRing R] (h : P_178 R) :
    P_92.left R := by
  obtain ⟨s, hs0, hs⟩ := exists_mem_of_ne_bot_of_P_178 h
  refine ⟨fun N => ?_, fun I D ⟨D', hD⟩ ⟨φ⟩ => ?_⟩
  · by_cases hN : N = ⊥
    · subst hN
      exact ⟨⊥, ⟨⊤, isCompl_bot_top⟩, ⟨le_rfl, fun K hK hKne _ => hKne (le_bot_iff.mp hK)⟩⟩
    · obtain ⟨D, hDc, hND⟩ := P_110_left_of_comm_of_P_178 h N hN
      exact ⟨D, hDc, hND⟩
  · rcases eq_bot_or_eq_top_of_isCompl_of_P_178 h hD with rfl | rfl
    · -- `I ≅ 0`, so `I = 0`
      refine ⟨⊤, ?_⟩
      have hI : I = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        have h1 : φ ⟨x, hx⟩ = 0 := Subsingleton.elim _ _
        have := congrArg Subtype.val (φ.map_eq_zero_iff.mp h1)
        simpa using this
      rw [hI]
      exact isCompl_bot_top
    · -- `I ≅ R`: `I = R a` with `ann a = 0`
      refine ⟨⊥, ?_⟩
      convert isCompl_top_bot
      set a : R := ((φ.symm ⟨1, Submodule.mem_top⟩ : I) : R) with ha_def
      have haI : a ∈ I := (φ.symm ⟨1, Submodule.mem_top⟩).property
      -- `r * a = 0 → r = 0`
      have hann : ∀ r : R, r * a = 0 → r = 0 := by
        intro r hr
        have h1 : r • (φ.symm ⟨1, Submodule.mem_top⟩) = 0 := Subtype.ext (by simpa using hr)
        rw [← map_smul, LinearEquiv.map_eq_zero_iff] at h1
        simpa using congrArg Subtype.val h1
      have hunit : IsUnit a := by
        by_contra hna
        have ham : a ∈ IsLocalRing.maximalIdeal R := hna
        by_cases has : a * s = 0
        · exact hs0 (hann s (by rw [mul_comm]; exact has))
        · have hspan : Ideal.span {a * s} ≠ ⊥ := by
            rwa [Ne, Ideal.span_singleton_eq_bot]
          obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hs _ hspan)
          have hu : IsUnit (1 - r * a) := by
            by_contra hnu
            have h1 : 1 - r * a ∈ IsLocalRing.maximalIdeal R := hnu
            have h2 : r * a ∈ IsLocalRing.maximalIdeal R := Ideal.mul_mem_left _ r ham
            have := Ideal.add_mem _ h1 h2
            rw [sub_add_cancel] at this
            exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
              ((Ideal.eq_top_iff_one _).mpr this)
          apply hs0
          have : (1 - r * a) * s = 0 := by rw [sub_mul, one_mul, mul_assoc, hr, sub_self]
          exact (hu.mul_right_eq_zero).mp this
      exact Ideal.eq_top_of_isUnit_mem _ haI hunit

end CommSI

variable {R : Type u} [Ring R]

/-- Yousif's Proposition 1.14, which follows from `T_100355` and DaRT's other rules: a commutative subdirectly irreducible local ring is continuous
on both sides (Yousif, *On continuous rings*, Proposition 1.14). -/
theorem T_100355_local (h : P_1 R ∧ P_178 R ∧ P_23 R) : P_92.left R ∧ P_92.right R := by
  obtain ⟨hcomm, hsi, hloc⟩ := h
  have hcomm' : IsMulCommutative R := hcomm
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : IsLocalRing R := hloc
  have hl : P_92.left R := P_92_left_of_comm_of_P_178_of_isLocalRing hsi
  exact ⟨hl, RingProperty.right_of_isMulCommutative hcomm' hl⟩

/-- **Generalization of T_100355** (`T_100355/LOG.yaml`): a commutative subdirectly irreducible ring
is CS on both sides; no locality is needed for the CS half. -/
@[dart_ring_theorem]
theorem T_100355 (h : P_1 R ∧ P_178 R) : P_110.left R ∧ P_110.right R := by
  obtain ⟨hcomm, hsi⟩ := h
  have hcomm' : IsMulCommutative R := hcomm
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hl : P_110.left R := P_110_left_of_comm_of_P_178 hsi
  exact ⟨hl, RingProperty.right_of_isMulCommutative hcomm' hl⟩

end DartLean
