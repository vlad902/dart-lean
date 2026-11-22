module

public import DartLean.RingProperties.P_65.Def
public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.Socle.VDomainSymmetry

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is principal ideal domain on the left and right AND ring is V ring on the left `===>`
ring is V ring on the right"* — and its `2 ↔ 3` mirror.

**One `variety: 0` row — not a `variety: 1` row, and not two rows.** A `variety: 1` row would be
wrong: both engines swap `hyps` and `concs` *wholesale* on its reverse reading, dropping the
`PROP_000065` hypothesis and making the candidate look like it fires on nothing — this exact flaw
produced a bogus result for T_100012 once already. The `2 ↔ 3` mirror, on the other hand, needs no
second row: it is generated from `symmetric: false` by upstream RingApp itself
(`LogicUtils.load_logic`: `parse_logic(logic, switch_sides=True)` for every non-`symmetric` rule)
and by the engine's variant generation (`mirror_pred` applied to every variant). Recording the mirror
*also* as an explicit `LOG_2.yaml` was tried and is counterproductive — each of the two rows is
then reported `SUBSUMED` by the other's auto-mirror, whereas the single row is `NEW` on both
variants. Both readings are nevertheless Lean-backed, as `T_100012` and `T_100012_mirror`, with
`T_100012_iff` the common content.

**Source.** S. K. Jain, T. Y. Lam, A. Leroy, *Ore extensions and V-domains*, Contemporary
Mathematics **480** (2009), **Corollary 3.3** (DaRT's `PUB_000385`): *"Let `R` be an atomic
left and right principal ideal domain. Then `R` is a left V-domain if and only if it is a right
V-domain."*

**The Lean theorem is stronger than the source: `atomic` is dropped.** A two-sided principal ideal
domain is automatically atomic, which is `DartLean.isAtomicRing_of_isPrincipalIdealRing_op`
(`DartLean/Slop/Divisibility/PIDAtomic.lean`); the naive commutative argument for that does *not* transcribe
(from `a = b c` one gets `R a ⊆ R c` and `a R ⊆ b R`, but **not** `R a ⊆ R b`), so it is proved by
peeling off a maximal left ideal and running the resulting strictly ascending chain of principal
*right* ideals against right Noetherianity. Since `atomic` is discharged, DaRT's rule needs no
`PROP_000124` hypothesis — which matters, because `PROP_000124` is flagged `commutative_only`.

**`atomic` is *not* redundant in the paper's Theorem 3.2 itself**, whose hypothesis is an atomic
*left* PID: a left PID need not have ACC on principal right ideals (DaRT's own `RING_000118`,
Cohn's simple left-principal right-non-Noetherian domain, is such a ring), so only Cor. 3.3 —
where principality is assumed on *both* sides — is free of it.

**Handedness: the rule is mixed-side and is transcribed literally.** `PROP_000065` carries side
code `1` (both sides), the `PROP_000075` hypothesis side `2` and the conclusion side `3`, so the
statement below is `P_65.left R ∧ P_65.right R ∧ P_75.left R → P_75.right R` with no collapsing to
a single side; the auto-generated mirror swaps the two `PROP_000075` sides. Both are instances of
the honest equivalence `T_100012_iff`.

**Why it is worth adding.** DaRT has no rule crossing sides on `PROP_000075` at all (all nine
rules mentioning it — `LOG_000024`, `069`, `172`, `233`, `373`, `379`, `382`, `387`, `409` — are
same-side or two-sided in the conclusion), and two-sided PIDs are the only class for which the
left/right V-domain question is known to have a positive answer. -/
theorem T_100012_iff (h : P_65.left R ∧ P_65.right R) : P_75.left R ↔ P_75.right R := by
  obtain ⟨⟨hdom, hpid⟩, _, hpidop⟩ := h
  have : IsDomain R := hdom
  have : IsPrincipalIdealRing R := hpid
  have : IsPrincipalIdealRing Rᵐᵒᵖ := hpidop
  exact P_75_left_iff_right_of_isPrincipalIdealRing R

/-- **T_100012, the rule as `LOG.yaml` records it**: `has(1,65) ∧ has(2,75) ⟹ has(3,75)`. See
`T_100012_iff` for the mathematics and the provenance. -/
@[dart_ring_theorem]
theorem T_100012 : P_65.left R ∧ P_65.right R ∧ P_75.left R → P_75.right R := fun h =>
  (T_100012_iff ⟨h.1, h.2.1⟩).mp h.2.2

/-- **T_100012, the mirror rule** — `has(1,65) ∧ has(3,75) ⟹ has(2,75)`, which both engines generate
from `LOG.yaml`'s `symmetric: false` rather than from a row of its own. See `T_100012_iff` for the
mathematics and the provenance. -/
theorem T_100012_mirror : P_65.left R ∧ P_65.right R ∧ P_75.right R → P_75.left R := fun h =>
  (T_100012_iff ⟨h.1, h.2.1⟩).mpr h.2.2

end DartLean
