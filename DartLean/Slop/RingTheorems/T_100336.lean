module

public import DartLean.RingProperties.P_112.Def
public import DartLean.Slop.RingTheorems.T_100336.Main
public import DartLean.Slop.RingTheorems.T_100336.PruferUniversallyJapanese
public import DartLean.Slop.RingProperties.P_139.Def
public import DartLean.Slop.RingTheorems.T_368

@[expose] public section

universe u

namespace DartLean

/-- **Lyu, Theorem 4 (hard direction).** An N-2 Prüfer domain `D` is universally Japanese: every
finite-type `D`-algebra which is a domain is N-2.

Source: S. Lyu, *The Japanese and universally Japanese properties for valuation rings and Prüfer
domains*, J. Algebra (2025), arXiv:2502.12357, Theorem 4 (proof in §3.5).

Proved in `DartLean/Slop/RingTheorems/T_100336/` as `T100336.isJapanese_of_finiteType_of_prufer`.  The Noetherian
(Dedekind) case is proved independently:
`PruferJapanese.isJapanese_of_finiteType_of_prufer_of_isNoetherianRing`. -/
theorem PruferJapanese.isJapanese_of_finiteType_of_prufer {D A : Type u} [CommRing D] [IsDomain D]
    (hpr : ∀ I : Ideal D, I.FG → Module.Projective D I) (hJ : P138.IsJapanese D) [CommRing A]
    [Algebra D A] [IsDomain A] (hft : Algebra.FiniteType D A) : P138.IsJapanese A :=
  T100336.isJapanese_of_finiteType_of_prufer hpr hJ hft

variable {R : Type u} [Ring R]

/-- *"ring is N-2 AND ring is Prüfer domain `<==>` ring is universally Japanese AND ring is Prüfer
domain."*


Source: S. Lyu, *The Japanese and universally Japanese properties for valuation rings and Prüfer
domains*, J. Algebra (2025), arXiv:2502.12357, **Theorem 4**. Stated exactly as the entry; no
generalization.

* `←` is `T_368` (universally Japanese domain ⟹ N-2), a Prüfer domain being a domain.
* `→` is Lyu's Theorem 4, `PruferJapanese.isJapanese_of_finiteType_of_prufer`
  (`DartLean/Slop/RingTheorems/T_100336/`). Its Noetherian case is also proved independently, giving
  `T_100336_of_isNoetherianRing`. -/
@[dart_ring_theorem]
theorem T_100336 : P_138 R ∧ P_112 R ↔ P_139 R ∧ P_112 R := by
  constructor
  · rintro ⟨⟨hcomm, hdom, hJ⟩, hP⟩
    refine ⟨⟨hcomm, ?_⟩, hP⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    obtain ⟨_, -, hpr⟩ := hP
    intro A _ _ hft hdomA
    exact PruferJapanese.isJapanese_of_finiteType_of_prufer hpr hJ hft
  · rintro ⟨hU, hP⟩
    exact ⟨T_368 ⟨hP.2.1, hU⟩, hP⟩

/-- `T_100336` for a **Noetherian** ring (where a Prüfer domain is a Dedekind domain):
the forward direction is Nagata's dimension-one theorem
(`P139.isJapanese_of_finiteType_of_isJapanese_of_krullDimLE_one`). -/
theorem T_100336_of_isNoetherianRing [IsNoetherianRing R] :
    P_138 R ∧ P_112 R ↔ P_139 R ∧ P_112 R := by
  constructor
  · rintro ⟨⟨hcomm, hdom, hJ⟩, hP⟩
    refine ⟨⟨hcomm, ?_⟩, hP⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    obtain ⟨_, -, hpr⟩ := hP
    intro A _ _ hft hdomA
    exact PruferJapanese.isJapanese_of_finiteType_of_prufer_of_isNoetherianRing hpr hJ hft
  · rintro ⟨hU, hP⟩
    exact ⟨T_368 ⟨hP.2.1, hU⟩, hP⟩

end DartLean
