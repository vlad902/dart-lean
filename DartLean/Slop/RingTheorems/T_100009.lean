module

public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.RingProperties.P_169.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is almost maximal ring AND ring is domain `<==>` ring is almost maximal domain."*



**Why it is worth adding.** Once `PROP_000169` is read as its own cited source reads it —
"almost maximal ring + domain", Brandal Thm 2.9, see `P_169`'s docstring — this implication is *definitional*, and the proof below
is `fun ⟨hcomm, hq⟩ hdom ↦ ⟨hcomm, hdom, hcomm, hq⟩`. Yet DaRT cannot derive it: the rule base,
started from the seed `{ring_deduced("has",0,174), ring_deduced("has",0,8)}`, closes to 50 facts — exactly the 49-fact
closure of `ring_deduced("has",0,8)` alone, plus the `PROP_000174` seed atom itself. The
`PROP_000174` hypothesis contributes nothing at all, and `PROP_000169` is not derived
(`PROP_000174` occurs as a hypothesis atom in only one active rule, `LOG_000532`, which also
demands `PROP_000173`). `LOG_000507` is currently the **only** rule in the whole
base that can conclude `PROP_000169`, so every ring that is known to be an almost maximal ring and
a domain by any other route has its `PROP_000169` cell left unknown.

**Remark.** The implication `PROP_000169 ⟹ PROP_000159`
("almost maximal domain ⟹ arithmetical") is **false**: Brandal's own `k[[X, Y]]` is a
local Noetherian domain that is a maximal (hence almost maximal) ring and is not a Prüfer domain,
so it is an almost maximal domain that is not arithmetical. The implication
`PROP_000165 ⟹ PROP_000159` (almost maximal *valuation* ring ⟹ arithmetical) is true but
**already derivable** in DaRT, by `LOG_000532` (`⟹ PROP_000173`), `LOG_000525`
(`⟹ PROP_000076`), `LOG_000074` (`⟹ PROP_000104`) and `LOG_000492` (`⟹ PROP_000159`).

**Stated as an equivalence.** Once `PROP_000169` is read this way it *is*, definitionally,
`PROP_000174 ∧ PROP_000008`, so the `←` direction is free: the same bookkeeping run in reverse. -/
@[dart_ring_theorem]
theorem T_100009 : P_174 R ∧ P_8 R ↔ P_169 R := by
  constructor
  · rintro ⟨⟨hcomm, hq⟩, hdom⟩
    exact ⟨hcomm, hdom, hcomm, hq⟩
  · rintro ⟨hcomm, hdom, hcomm', hq⟩
    exact ⟨⟨hcomm', hq⟩, hdom⟩

end DartLean
