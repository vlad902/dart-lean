module

public import DartLean.Slop.Modules.CoherentRules
public import DartLean.Slop.Dimension.WeakGlobalDimLocalValuation
public import DartLean.Slop.RingTheorems.T_481
public import DartLean.Slop.RingTheorems.T_100275
public import DartLean.Slop.RingTheorems.T_492

@[expose] public section

universe u

namespace DartLean

/-! # `T_100459` — a reduced arithmetical ring that is not von Neumann regular has weak global
dimension `1`

**Citation** (`T_100459/CITE.yaml`): S. Glaz and R. Schwarz, *Prüfer conditions in commutative
rings*, Arab. J. Sci. Eng. 36 (2011), no. 6, 967–983, **Theorem 4.2** (credited to Jensen):
*"A ring `R` satisfies `w. dim R ≤ 1` if and only if `R` is an arithmetical reduced ring."*  The
value is then exactly `1` because `w.gl.dim R = 0` means von Neumann regular (DaRT `LOG_000481`,
formalized as `T_481`).  The source's standing commutativity is implied by arithmetical
(`T_492`).

**Strengthening.**  `T_100459_iff` is the full iff of Glaz–Schwarz 4.2 at the value `1`: for a
commutative ring that is not von Neumann regular, `w.gl.dim R = 1 ⟺ arithmetical ∧ reduced`.
The `⟹` half is `T_100275`; the `⟸` half is the entry, `T_100459`.

**Proof of `⟸`.**  For every maximal `𝔪`, `R_𝔪` is a reduced chain ring, hence a valuation domain
(`CoherentRules.valuationRing_localization_of_distrib`), so `w.gl.dim R ≤ 1`
(`weakGlobalDim_le_one_of_localization_valuation`); and `w.gl.dim R ≠ 0` by `T_481`. -/

variable {R : Type u} [Ring R]

/-- **T_100459, strengthened to an iff**: a commutative ring that is not von Neumann regular has weak
global dimension `1` iff it is arithmetical and reduced. -/
theorem T_100459_iff :
    P_1 R ∧ ¬ P_14 R ∧ weakGlobalDim R = 1 ↔ P_1 R ∧ ¬ P_14 R ∧ (P_159 R ∧ P_10 R) :=
  and_congr_right_iff.mpr fun hc0_0 => and_congr_right_iff.mpr fun hc0_1 => by
  have hc0 : P_1 R ∧ ¬ P_14 R := ⟨hc0_0, hc0_1⟩
  revert hc0
  rintro ⟨hcomm, hvnr⟩
  refine ⟨fun h => T_100275_le ⟨hcomm, h.le⟩, ?_⟩
  rintro ⟨⟨_, hd⟩, hred⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have _ : IsReduced R := hred
  have _ : Nontrivial R := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    exact hvnr fun x => ⟨0, Subsingleton.elim _ _⟩
  refine weakGlobalDim_eq_one R ?_ fun h0 => hvnr (T_481.mpr h0)
  exact weakGlobalDim_le_one_of_localization_valuation
    (fun m _ => (CoherentRules.valuationRing_localization_of_distrib hd m).1)
    (fun m _ => (distrib_iff_forall_localization_total R).mp hd m)

/-- **T_100459**: "ring is reduced AND ring is arithmetical AND ring is not von Neumann regular
===> has weak global dimension 1". -/
@[dart_ring_theorem]
theorem T_100459 : P_10 R ∧ P_159 R ∧ ¬ P_14 R → weakGlobalDim R = 1 :=
  fun ⟨h10, h159, h14⟩ =>
    (and_congr_right_iff.mp (and_congr_right_iff.mp T_100459_iff (T_492.mpr h159).1) h14).mpr
      ⟨h159, h10⟩

end DartLean
