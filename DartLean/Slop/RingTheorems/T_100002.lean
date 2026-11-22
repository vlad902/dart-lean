module

public import DartLean.Slop.RingProperties.P_25.Meta
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.RingTheorems.T_593

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is `I₀` AND ring is orthogonally finite `<==>` ring is semiperfect."*

**Nicholson's master rule, which `LOG_000240` weakens.** `LOG_000240` records
`I₀ ∧ finite uniform dimension (either side) ⟹ semiperfect`; DaRT itself records
`LOG_000114 : PROP_000085 ⟹ PROP_000039`, so the hypothesis below is strictly weaker, and the
rule picks up every other route into orthogonal finiteness (`LOG_000117`, `118`, `119`, `148`,
`593`).

**Source — a single numbered result, not a composite.** W. K. Nicholson, *I-rings*, Trans. Amer.
Math. Soc. **207** (1975) 361–373 (DaRT's `PUB_000048`), **Theorem 4.3**, p. 368: for any ring,
(1) `R` is semiperfect ⟺ (2) `R` is an `I₀`-ring with maximum condition on idempotents ⟺
(4) `R` is an `I₀`-ring and `R ⧸ J(R)` is semisimple Artinian. Its **Lemma 4.1**, p. 367,
identifies "maximum condition on idempotents" with "no infinite orthogonal family of
idempotents", i.e. with DART's `PROP_000039`. So (1) ⟺ (2) *is* the equivalence proved below.
(The Lean proof is *organised* as [AF92] Theorem 27.6 composed with Nicholson's lifting
theorem, but the statement is Nicholson's own.)

**Strengthened to an equivalence.** The bare `⟹` direction is strengthened to an equivalence here. The converse is free
here: `isSemipotentRing_of_p25` (`P_25/Meta.lean`, via semiregularity) gives `P_48`, and `T_593`
(`LOG_000593`, semilocal ⟹ orthogonally finite) gives `P_39` from `P_25.1`. It is also exactly
what Nicholson's Theorem 4.3 claims. Note the `⟸` direction adds nothing to DaRT's engine — it
is already derivable there by `LOG_000378` (semiperfect ⟹ potent) + `LOG_000377` (potent ⟺ `I₀`
∧ lift/rad) and `LOG_000103` + `LOG_000593` — so recording the row as `variety: 0` would lose no
deductive power.

**Proof.** `isSemiperfectRing_of_isSemipotentRing` (`DartLean/Slop/ChainConditions/LocalIdempotents.lean`):
orthogonal finiteness splits `1` into finitely many primitive orthogonal idempotents,
semipotence makes each of them *local*, and a ring whose `1` is a finite sum of local idempotents
is semiperfect ([AF92] Thm 27.6) — the `R ⧸ J(R)` half directly, the lifting half by Nicholson's
lifting theorem for `I₀` rings (`idempotentsLiftModJacobson_of_isSemipotentRing`, also in
`LocalIdempotents.lean`). This is the same core `T_240` uses; only the hypothesis is weakened.

*Checked against the ring table:* 88 of the 216 rings are recorded `I₀` ∧ orthogonally finite,
and all 88 are recorded semiperfect — no counterexample. Related Lean facts: the corner-ring
argument is `isArtinianRing_quotient_jacobson_of_isPiRegular` in `DartLean/Slop/Regular/PiRegular.lean`, and the
lifting argument is exactly the `idempotentsLiftModJacobson_of_isSemipotentRing` this proof
already uses.

All three properties are `SymmetricRingProperty`s (DART side code `0` on each), so there is no
sidedness bookkeeping. -/
@[dart_ring_theorem]
theorem T_100002 : P_48 R ∧ P_39 R ↔ P_25 R := by
  constructor
  · rintro ⟨h48, h39⟩
    have hsp : IsSemiperfectRing R :=
      isSemiperfectRing_of_isSemipotentRing (isSemipotentRing_iff.mpr h48) h39
    obtain ⟨hart, hlift⟩ := isSemiperfectRing_iff_isArtinianRing.mp hsp
    exact ⟨hart, P25.liftRad_iff.mpr fun x hx => hlift x hx⟩
  · intro h25
    exact ⟨isSemipotentRing_iff.mp (isSemipotentRing_of_p25 h25), T_593 h25.1⟩

end DartLean
