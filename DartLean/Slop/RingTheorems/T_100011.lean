module

public import DartLean.RingProperties.P_3.Def
public import DartLean.RingProperties.P_5.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_69.Def
public import DartLean.Slop.Injectivity.PCI
public import DartLean.Slop.RingProperties.P_147.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is PCI ring on the right AND ring is not semisimple `===>` ring is simple AND ring is
domain AND ring is Ore domain on the right."*

**Why it is worth adding.** `LOG_000382` (`T_382`) encodes [FaithRT] 3.18C — *"Every right PCI
ring `R` is either semisimple, or a right Noetherian hereditary simple domain"* — but DaRT's rule
language has no `OR`, so `LOG_000382` can only record the **meet** of the two branches
(Noetherian ∧ V ring ∧ hereditary), and `simple`, `domain`, `Ore` are dropped because they fail
in the semisimple branch. DaRT *does* allow `lacks` in hypotheses (`LOG_000479` uses "not
semisimple"), so the second branch can be recorded as its own rule — which is this one.

**Citation.** [FaithRT] 3.18C p 65 (`CITE.yaml`) states the `simple ∧ domain` half verbatim; the
right-Ore conjunct is [Dam79] Theorem 1(b) (`CITE_2.yaml`), *"(b) `R` is a simple right
noetherian, right hereditary, right Ore V-domain"* — Damiano's own wording, quoted from
Damiano, p. 11.

**Sidedness.** `P_147` (PCI) and `P_69` (Ore domain) carry DART side code `3` ("on the right"),
mirrored consistently to `.left` per this repo's left-handed convention; `P_3` (simple), `P_5`
(semisimple) and `P_8` (domain) carry side `0` and are `SymmetricRingProperty`s. All one-sided
occurrences are mirrored uniformly, so this is the faithful mirror of DART's proposed rule; the
un-mirrored original is this theorem at `Rᵐᵒᵖ`. Mathlib's `OreLocalization.OreSet` is the
**left** Ore condition (`oreDenom r s * r = oreNum r s * s`, i.e. `Sr ∩ Rs ≠ ∅`), so `P_69.left`
lines up with `P_147.left` on the same side, as Damiano's Theorem 1(b) asserts.

**Nothing is strengthened here, and nothing can be.** The converse fails outright — any field is
simple, a domain and Ore, yet semisimple, so it refutes the `lacks semisimple` half of a
reversed reading; hence `variety: 0`. Neither hypothesis can be dropped: without
`lacks semisimple` the conclusion is false for `Mat₂(ℚ)` (semisimple, hence PCI, and not a
domain), and without PCI it is false for `ℤ` (not semisimple, not simple). The hypothesis
`lacks semisimple` *could* equivalently be written `lacks left self-injective` — for a left PCI
ring the two coincide, `isSemisimpleRing_iff_selfInjective_of_isLeftPCIRing` — but that is a
restatement, not a weakening. The one real strengthening available, adding `IsNoetherianRing` and
hereditariness to the conclusion, is already `LOG_000382`/`T_382` and so is left out.

**Status.** Essentially pure extraction: `Damiano.thm1` in
`DartLean/Slop/Injectivity/PCI.lean` (Damiano's Theorem 1, proved there in full) already produces the
disjunction `IsSemisimpleRing R ∨ (IsDomain R ∧ IsSimpleRing R ∧ …)`, so the first two conjuncts
fall out of discharging the first disjunct against the `lacks` hypothesis. The Ore conjunct is
`Damiano.inf_span_singleton_ne_bot_of_isLeftPCIRing_of_isDomain` — *"over a non-semisimple left
PCI domain any two nonzero principal left ideals meet"* — repackaged through
`OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors` into the data-carrying `OreSet`.

**Two of the three conclusions are redundant inside DaRT**, which the `LOG.yaml` keeps anyway so
that the recorded rule matches Damiano's own sentence. Within DaRT's rules, the hypotheses
`has(3,147) ∧ lacks(0,5) ∧ has(0,8)` — i.e. with the `domain` conclusion alone — already yield `has(0,3)` and `has(3,69)` from the rest of
the base (`LOG_000382` gives right Noetherian, which with `simple ⟹ semiprime` runs through
`LOG_000253`/`LOG_000273` to finite right uniform dimension and then to `PROP_000069`). So the
minimal form of this rule is `ring_deduced("has",3,147) AND ring_deduced("lacks",0,5) ⟹
ring_deduced("has",0,8)`; with `has(0,8)` dropped, neither of the other two conclusions is
derivable. -/
@[dart_ring_theorem]
theorem T_100011 :
    P_147.left R ∧ ¬ P_5 R → P_3 R ∧ P_8 R ∧ P_69.left R :=
  fun ⟨hc0, hc1⟩ => by
  revert hc0 hc1
  intro hpci hns
  have hns' : ¬ IsSemisimpleRing R := hns
  obtain hss | ⟨hdom, hsimple, -, -⟩ := Damiano.thm1 hpci
  · exact absurd hss hns'
  have : IsDomain R := hdom
  refine ⟨hsimple, hdom, hdom, ?_⟩
  rw [OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors]
  intro r s
  rcases eq_or_ne r 0 with rfl | hr
  · exact ⟨0, 1, by simp⟩
  have hs : (s : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.property
  obtain ⟨z, ⟨hzr, hzs⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp
    (Damiano.inf_span_singleton_ne_bot_of_isLeftPCIRing_of_isDomain hpci hns' hr hs)
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hzr
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hzs
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hz0 (by rw [← hu, zero_mul])
  exact ⟨v, ⟨u, mem_nonZeroDivisors_iff_ne_zero.mpr hu0⟩, by rw [hu, hv]⟩

end DartLean
