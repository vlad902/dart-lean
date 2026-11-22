module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_76.Def
public import DartLean.Slop.QuasiFrobenius.ChainDualRing
public import DartLean.Slop.RingProperties.P_101.Def
public import Mathlib.RingTheory.Valuation.ValuationRing

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is commutative AND ring is uniserial ring on the left AND ring is essential socle on
the left `===>` ring is dual on the left."*

**Why it is worth adding.** DaRT concludes `PROP_000091` by exactly four rules — `LOG_000079`,
`LOG_000080` (both from `PROP_000019`, quasi-Frobenius), `LOG_000085` (from `PROP_000078`) and
`LOG_000230` (`PROP_000081 ∧ PROP_000107`) — and none of them applies to a **non-Artinian**
uniserial ring.  So `RING_000051` (Norton) and `RING_000054` (Clark) both carry `PROP_000091` as
a literature-only `input` cell.  No active rule has both `76` and `101` among its hypotheses.
The rule and its mirror are both new.  Its ring-table
impact is `0` *new* cells, which is the point of the entry rather than an argument against it:
the two cells it derives are already recorded, as `input` facts resting on `[Nor78]` p. 113 and
`[NY03B]` p. 133, and this rule turns them into derived ones from columns DaRT already stores.

**Proof.** `P_91_of_chain_of_isEssential_socle` (`DartLean/Slop/QuasiFrobenius/ChainDualRing.lean`), with no
classification of the ideal lattice — unlike both published verifications, which compute the
annihilator of every member of an explicitly listed ideal lattice (Hajarnavis–Norton Example 6.2;
Norton's thesis 3.2.2).  For `z ∈ ann(ann B) \ B`, comparability of `(b)` and `(z)` forces
`B ⊆ z𝔪`; essentiality gives `0 ≠ s = zy ∈ soc(R)`; and `J(R)·soc(R) = 0` puts `y ∈ ann(B)`,
contradicting `zy ≠ 0`.

Locality is *not* a hypothesis: a nontrivial commutative chain ring is local, via Mathlib's
`PreValuationRing.iff_ideal_total` and `ValuationRing.isLocalRing`.  (DaRT knows this too —
`LOG_000071` says uniserial `⟺` local `∧` serial.)  The zero ring satisfies `PROP_000076`
vacuously and is handled separately; it is a dual ring for trivial reasons.

**Strengthening: `PROP_000101` can be weakened to `PROP_000100`.**  In a chain ring a *nonzero*
socle is automatically essential — the socle and any nonzero ideal are comparable, so their
meet is the smaller of the two — which is `isEssential_socle_of_chain_of_ne_bot`, giving the
stronger `P_91_of_chain_of_socle_ne_bot`.  DaRT has no rule deriving `PROP_000101` from
`PROP_000076 ∧ PROP_000100`, so `1 ∧ 76 ∧ 100 ⟹ 91` is a strictly stronger statable rule.

**Every hypothesis is needed, and it is not an equivalence.**
* Drop `PROP_000101`: a valuation domain such as `ℤ_(p)` is a commutative chain ring with zero
  socle, and is not a dual ring (`ann(ann(pℤ_(p))) = ann(0) = ℤ_(p) ≠ pℤ_(p)`).
* Drop `PROP_000076`: Norton's thesis Example 3.2.3 is a commutative local ring with essential
  simple socle that is explicitly shown **not** to be a D-ring (its ideals are not comparable).
* Drop `PROP_000001`: not attempted here.  The argument uses commutativity in several places
  (`ann` on one side only, `(b)` and `(z)` as two-sided principal ideals); whether a left chain
  ring with essential left socle is left dual is left open by this entry.
* Converse: every quasi-Frobenius ring is dual (`LOG_000079`), and `k[x, y]/(x², y²)` is
  commutative QF with ideals that are not comparable, so `PROP_000091 ⇏ PROP_000076` and
  `variety: 0` is right.  (`PROP_000091 ⟹ PROP_000101` *is* true — Hajarnavis–Norton observe
  that in a D-ring every nonzero one-sided ideal contains a minimal one — but that is a separate
  rule, not the converse of this one.)

**Citation.**  Searched and came up empty, so `citation: []`.  What was checked: Hajarnavis &
Norton, *On dual rings and their modules*, J. Algebra **93** (1985) 253–266 — §6's two examples are `RING_000051` and the trivial-extension ring,
both verified by listing the ideal lattice, and §§3–5 contain no chain-ring hypothesis at all;
Norton's thesis (N. C. Norton, *Generalizations of the theory of quasi-Frobenius rings*, PhD thesis, Warwick (1975)), whose 3.2.2 is
DaRT's cited p. 113 and whose only general alternative offered there (Proposition 2.3.19) is
about structure-preserving overrings, not chain rings; and Nicholson & Yousif,
*Quasi-Frobenius Rings*, CUP 2003, whose dual-ring chapter characterises
dual rings as two-sided Kasch + two-sided simple injective (Theorem 6.18) or as two-sided
Ikeda–Nakayama with simple duals of simple modules (Theorem 6.38), and whose p. 133 Example 6.6
is `RING_000054`, again verified by an explicit ideal lattice.  Theorem 6.38 does *contain* this
rule (a commutative uniserial ring is IN; essential socle in a chain ring is simple and makes `R`
Kasch and mininjective), but only as a three-step derivation, not as a stated result, so it is
not an honest `CITE` location for this row. -/
@[dart_ring_theorem]
theorem T_100018 : P_1 R ∧ P_76.left R ∧ P_101.left R → P_91.left R := by
  rintro ⟨hcomm, hchain, hess⟩
  have : IsMulCommutative R := hcomm
  let _ : CommRing R := IsMulCommutative.instCommRing
  rcases subsingleton_or_nontrivial R with _ | _
  · intro B
    ext z
    simp [Subsingleton.elim z (0 : R)]
  · have : PreValuationRing R := PreValuationRing.iff_ideal_total.mpr ⟨fun I J => hchain I J⟩
    have : IsLocalRing R := ValuationRing.isLocalRing R
    exact P_91_of_chain_of_isEssential_socle hchain hess

end DartLean
