module

public import DartLean.Slop.Injectivity.NYTheorem422
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.RingProperties.P_20.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_64.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100238` — a continuous Noetherian ring is Artinian (one side)

**Citation** (`T_100238/CITE.yaml`): V. Camillo and M. F. Yousif, *Continuous rings with ACC on
annihilators*, Canad. Math. Bull. 34 (1991), 462–464, proof of Theorem 1 (Lemmas 1–3): a left and
right continuous ring with ACC on left annihilators is semiprimary; only left continuity is used.

**Statement vs entry.**  The entry, `T_100238_artinian`, is *continuous ∧ Noetherian ⟹ Artinian*
on one side, as in G. F. Birkenmeier, J. K. Park and S. T. Rizvi, *Extensions of Rings and
Modules*, Birkhäuser (2013), Theorem 2.1.35 (a right continuous ring with ACC on essential right
ideals is right Artinian).  The tagged `T_100238` proves the stronger row *continuous (left) ∧ ACC
on annihilators (left) ⟹ semiprimary*, which is what `T_100238/LOG.yaml` records: the Noetherian
hypothesis is only used through ACC on annihilators (DaRT: Noetherian ⟹ ACC annihilator), and the
Artinian conclusion is recovered from semiprimary + Noetherian by Hopkins–Levitzki.  The proof uses
Nicholson–Yousif, *Quasi-Frobenius Rings*, Theorem 4.22's machinery (`NY422.isSemiprimaryRing`). -/

variable {R : Type u} [Ring R]

/-- **Generalization of T_100238**: a left continuous ring with ACC on left annihilators is
semiprimary. -/
@[dart_ring_theorem]
theorem T_100238 : P_92.left R ∧ P_89.left R → P_20 R :=
  fun ⟨h92, h89⟩ => NY422.isSemiprimaryRing h92 h89

/-- Left-handed form of T_100238: left continuous + left Noetherian ⟹ left Artinian. -/
theorem T_100238_left : P_92.left R ∧ P_64.left R → P_63.left R := by
  rintro ⟨h92, h64⟩
  have h89 : P_89.left R := (T_116_mirror.mp (T_10 h64)).1
  have : IsSemiprimaryRing R := T_100238 ⟨h92, h89⟩
  have : IsNoetherianRing R := h64
  exact (IsSemiprimaryRing.isNoetherian_iff_isArtinian (R := R) (M := R)).mp this

/-- **T_100238** (Birkenmeier–Park–Rizvi, Thm 2.1.35): a right continuous right Noetherian ring is
right Artinian. -/
theorem T_100238_artinian : P_92.right R ∧ P_64.right R → P_63.right R :=
  T_100238_left (R := Rᵐᵒᵖ)

end DartLean
