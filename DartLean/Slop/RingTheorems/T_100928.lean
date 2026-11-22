module

public import DartLean.Slop.RingProperties.P_167.Def
public import DartLean.Slop.RingProperties.P_168.Def
public import DartLean.Slop.RingProperties.P_175.Def
public import DartLean.Slop.RingTheorems.T_504
public import DartLean.Slop.RingTheorems.T_539

@[expose] public section

universe u

namespace DartLean

/-! # `T_100928` — ?-ring ∧ FGC ⟺ torch

**Proof.**  W. Brandal, *Commutative Rings whose Finitely Generated Modules Decompose*, LNM 723
(1979), Main Theorem 9.1, whose proof shows that an FGC ring with a unique minimal prime is a
maximal valuation ring, an almost maximal Bézout domain, or a torch ring.  A ?-ring is not local
and its minimal prime is nonzero, so it is a torch.  The formalization goes directly: clauses 1–3
of torch are clauses 2–4 of ?-ring, an FGC ring is Bézout (`isBezout_of_isFGCRing`), and its
localizations are almost maximal valuation rings (Shores–Wiegand, J. Algebra 32 (1974), Cor. 1.2:
`IsFGCRing.isAlmostMaximalValuation_localization`).

**Strengthening.**  The converse also holds — a torch ring is a ?-ring (`T_539`, DaRT `LOG_000539`)
and FGC (`T_504`, DaRT `LOG_000504`) — so the rule is an equivalence.  The arithmetical clause of
?-ring is not used in the forward direction.
-/

variable {R : Type u} [Ring R]

/-- **T_100928** (matching `T_100928/LOG.yaml`, side codes `0:175 ∧ 0:168 ⟺ 0:167`):
*a ring is a ?-ring and FGC iff it is a torch ring.* -/
@[dart_ring_theorem]
theorem T_100928 : P_175 R ∧ P_168 R ↔ P_167 R := by
  refine ⟨?_, fun h => ⟨T_539 h, T_504 h⟩⟩
  rintro ⟨⟨hc, -, ⟨P, hP0, hP, hPmin, hPuni, hPdom, hPhl⟩, hloc⟩, ⟨_, hfgc⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hfgc' : IsFGCRing R := hfgc
  refine ⟨hc, hloc, ⟨P, hP, hPmin, hP0, hPuni, hPdom, hPhl⟩, isBezout_of_isFGCRing hfgc', ?_⟩
  intro m hm
  exact Torch.isAlmostMaximalValuationRing_of_isAlmostMaximalValuation
    (hfgc'.isAlmostMaximalValuation_localization m)

end DartLean
