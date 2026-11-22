module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_174.Def
public import DartLean.Slop.Completion.LinearCompactExtension

@[expose] public section

universe u

namespace DartLean

/-! # `T_100118` — an almost maximal ring that is not a domain is maximal

**Source of the entry** (`T_100118_noetherian`, not a row): W. Brandal, *Commutative Rings whose
Finitely Generated Modules Decompose*, LNM 723 (1979), remark at the end of Section 2, pp. 21–22
(citing [2], for Noetherian rings); the valuation-ring case is D. T. Gill, *Almost maximal valuation
rings*, J. London Math. Soc. (2) 4 (1971) 140–146, Proposition 1.  **Citation.**  None states the general rule.  Its one
non-trivial input is the extension lemma for linearly compact modules: D. Zelinsky, *Linearly
compact modules and rings*, Amer. J. Math. 75 (1953) 79–90, Proposition 9, p. 83 (DaRT
`PUB_000299`); also Brandal, op. cit., Proposition 1.2(3).

**Generalization.**  The tagged `T_100118` (`T_100118/LOG.yaml`) drops the Noetherian hypothesis:
*almost maximal ∧ not a domain ⟹ maximal*.  If `R ≠ 0` is not a domain, pick `x ≠ 0` with `ann x ≠ 0`.  Then `R ⧸ xR` and
`xR ≅ R ⧸ ann x` are linearly compact (almost maximality, `x ≠ 0`, `ann x ≠ 0`), so `R` is linearly
compact by Zelinsky's extension lemma (`IsLinearlyCompact.of_submodule_quotient`).  The zero ring is
trivially maximal.  `T_100118_noetherian` (the entry as stated) is the special case. -/

variable {R : Type u} [Ring R]

/-- **Generalization of T_100118**: *almost maximal ring ∧ not a domain ⟹ maximal ring*. -/
@[dart_ring_theorem]
theorem T_100118 : P_174 R ∧ ¬ P_8 R → P_171 R := by
  rintro ⟨⟨hcomm, h174⟩, hdom⟩
  refine ⟨hcomm, ?_⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  change IsLinearlyCompact R R
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact IsLinearlyCompact.of_subsingleton
  -- a nonzero zero divisor
  obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y : R, x * y = 0 ∧ x ≠ 0 ∧ y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : NoZeroDivisors R := ⟨fun {a b} h => by
      by_contra hab
      push Not at hab
      exact hab.2 (hcon a b h hab.1)⟩
    exact hdom (NoZeroDivisors.to_isDomain R)
  -- linear compactness of `R ⧸ I` over `R`, for `I ≠ 0`
  have hq : ∀ I : Ideal R, I ≠ ⊥ → IsLinearlyCompact R (R ⧸ I) := fun I hI => by
    obtain ⟨_, hlc⟩ := h174 I hI
    exact isLinearlyCompact_of_surjective_algebraMap Ideal.Quotient.mk_surjective
      ((p170_left_iff_isLinearlyCompact _).mp hlc)
  set f := LinearMap.toSpanSingleton R R x
  set K := LinearMap.ker f
  have hK : K ≠ ⊥ := fun h => hy (by
    have : y ∈ K := by simp [K, f, mul_comm, hxy]
    rw [h] at this
    simpa using this)
  have hP : IsLinearlyCompact R (LinearMap.range f) :=
    (hq K hK).of_surjective (K.liftQ f.rangeRestrict (by simp [K]))
      (by
        rw [← LinearMap.range_eq_top, Submodule.range_liftQ]
        exact LinearMap.range_rangeRestrict f)
  have hI : (LinearMap.range f : Ideal R) ≠ ⊥ := fun h => hx (by
    have : x ∈ LinearMap.range f := ⟨1, by simp [f]⟩
    rw [h] at this
    simpa using this)
  exact IsLinearlyCompact.of_submodule_quotient hP (hq _ hI)

/-- **T_100118**: *Noetherian (both sides) ∧ not a domain ∧ almost maximal ring ⟹ maximal ring*.
The Noetherian hypothesis is not used (`T_100118_gen`). -/
theorem T_100118_noetherian : P_64.left R ∧ P_64.right R ∧ ¬ P_8 R ∧ P_174 R → P_171 R :=
  fun ⟨_, _, hdom, h174⟩ => T_100118 ⟨h174, hdom⟩

end DartLean
