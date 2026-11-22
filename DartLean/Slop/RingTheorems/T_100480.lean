module

public import DartLean.Slop.Valuation.ValuationSelfInjective
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.RingTheorems.T_532
public import DartLean.Slop.RingProperties.P_171.Def
public import DartLean.RingProperties.P_173.Def
public import DartLean.RingProperties.P_80.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100480` — rank-0 valuation rings: maximal ⟺ self-injective

**Citation.**  G. B. Klatt and L. S. Levy, *Pre-self-injective rings*, Trans. Amer. Math. Soc.
137 (1969), 407–419, **Theorem 2.3** (a valuation ring is self-injective iff `ann ann (Rb) = Rb`
for all `b` and `R` is maximal) with **Proposition 1.3** (rank-0 valuation rings satisfy the
annihilator condition).

**Proof** (`DartLean/Slop/Valuation/ValuationSelfInjective.lean`).  Krull dimension `0` makes the maximal
ideal nil, so every element is a unit or a zero divisor, which gives `ann ann (Rb) = Rb`
(`Kaplansky.dvd_of_ann_le`).  Maximal ⟹ Baer's criterion: a map `g : I → R` has `g a = c_a a`,
and the congruences `x ≡ c_a (mod ann a)` are pairwise solvable.  Self-injective ⟹ maximal:
glue `a ↦ a x_α` on `⋃ ann J_α` and extend.  "Maximal" (`P_171`) is linear compactness
(finitely solvable systems); on a valuation ring it is equivalent to Klatt–Levy's
pairwise-solvable form (`congruenceSolvable_of_linearlyCompact`, `T_532`).

**Strengthening.**  The `⟸` direction of `T_100480_iff` needs no dimension hypothesis: the
tagged `T_100480` (`T_100480/LOG.yaml`) proves *valuation ring ∧ self-injective ⟹ maximal* for every valuation ring
(Klatt–Levy's own proof of Theorem 2.3 `⟹`; self-injectivity alone forces non-zero-divisors to
be units, hence the annihilator condition).  The `⟹` direction genuinely needs it (`ℤ_p` is a
maximal valuation domain that is not self-injective). -/

variable {R : Type u} [Ring R]

/-- **Generalization of T_100480 (`⟸`)**: a self-injective valuation ring is a maximal ring. -/
@[dart_ring_theorem]
theorem T_100480 :
    P_173 R ∧ P_80.left R → P_171 R :=
  fun ⟨h173, h80⟩ => by
  obtain ⟨hcomm, hval⟩ := h173
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hB : Module.Baer R R := Module.Baer.of_injective h80
  exact ⟨hcomm, linearlyCompact_of_congruenceSolvable
    (ValuationSelfInjective.congruenceSolvable_of_baer' hB)⟩

/-- **T_100480**: for a valuation ring (`PROP_000173`) of classical Krull dimension `0`
(`DIM_000001`), being a maximal ring (`PROP_000171`) is equivalent to being self-injective
(`PROP_000080`) on both sides. -/
theorem T_100480_iff :
    P_173 R ∧ ringClassicalKrullDim R = 0 ∧ P_171 R ↔ P_173 R ∧ ringClassicalKrullDim R = 0 ∧ (P_80.left R ∧ P_80.right R) :=
  and_congr_right_iff.mpr fun h173 => and_congr_right_iff.mpr fun hd => by
  have h173' := h173
  obtain ⟨hcomm, hval⟩ := h173
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hright : P_80.left R → P_80.right R := fun h =>
    P_80.well_defined (RingEquiv.toOpposite R) h
  constructor
  · rintro ⟨_, hlc⟩
    rw [ringClassicalKrullDim_eq_ringKrullDim] at hd
    have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr (by rw [hd]; rfl)
    have : Nontrivial R := by
      by_contra hnt
      rw [not_nontrivial_iff_subsingleton] at hnt
      rw [ringKrullDim_eq_bot_iff_subsingleton.mpr hnt] at hd
      exact WithBot.bot_ne_zero hd
    have hcs := congruenceSolvable_of_linearlyCompact (ideal_total_of_preValuationRing hval) hlc
    have hl : P_80.left R := Module.Baer.injective
      (ValuationSelfInjective.baer_of_congruenceSolvable
        ValuationSelfInjective.unit_or_zeroDivisor_of_krullDimLE_zero hcs)
    exact ⟨hl, hright hl⟩
  · exact fun h => T_100480 ⟨h173', h.1⟩

end DartLean
