module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_140.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.RingTheorems.T_100332

@[expose] public section

universe u

namespace DartLean

/-! # `T_100068` — a one-dimensional Noetherian N-2 ring is a G-ring and Nagata

Its conclusion is *Grothendieck (G-ring) AND Nagata*.

**Source, Nagata half.** Matsumura, *Commutative Algebra*, 2nd ed. (1980), (31.H) Theorem 72
(Nagata): a finite-type algebra over a Nagata ring is a Nagata ring.  The definition is in (31.A)
(*Nagata ring*: Noetherian, every `A ⧸ 𝔭` N-2), whose footnote identifies Nagata rings with EGA's
(Noetherian) universally Japanese rings, i.e. DaRT's `PROP_000140`.  A one-dimensional Noetherian
N-2 domain `A` is a Nagata ring in the sense of (31.A) literally: `A ⧸ 0 = A` is N-2 and every
other `A ⧸ 𝔭` is a field.  Theorem 72 then says every finite-type `A`-algebra domain is N-2.

**Source, G-ring half: a derivation, not a quoted theorem.**  No source we have states "a
one-dimensional Noetherian N-2 (or Nagata) domain is a G-ring".  Stacks' list of G-rings
([07PX](https://stacks.math.columbia.edu/tag/07PX)) only has Dedekind domains of characteristic
zero.  The
statement follows from Matsumura (1980), (31.F) Theorem 71 with Theorem 70 in dimension 1.  Let
`A` be one-dimensional local Nagata with fraction field `K`.  By Theorem 70 `Â` is reduced, so
the generic formal fibre is `K ⊗_A Â = ΦÂ = L₁ × ⋯ × L_r`.  Theorem 71 says each `Lᵢ` is
separable over `K`, hence geometrically regular.  The closed fibre is the residue field, and at
`𝔭 = 0` the local ring is `K`.  So all formal fibres are geometrically regular: (33.A)'s
definition of a G-ring.

**The Lean statement is more general than the row**: `T_100068_le_one` takes dimension `≤ 1`
(dimension `0` is a field, already excellent in DaRT).  DaRT's N-2 is *defined* for domains, so no
domain hypothesis appears (DaRT derives it: `LOG_000350` N-2 ⟹ N-1, `LOG_000351` N-1 ⟹ domain).

**Route: not Nagata's theorem, nor Theorem 71.**  `DartLean/Slop/Excellence/NagataDimOne.lean` proves that
such a ring is a **G-ring** (`isGrothendieckRing_of_isJapanese_of_dimensionLEOne`: the generic
formal fibre `L ⊗_A A_𝔭^∧` is a finite product of localizations of completions of the DVRs of the
integral closure of `A_𝔭` in `L`, finite by N-2) and **J-2** (Matsumura (32.B) Remark 32.1),
hence quasi-excellent.  Quasi-excellent rings are universally Japanese (Stacks
[07QV](https://stacks.math.columbia.edu/tag/07QV),
`P139.isJapanese_of_isGrothendieckRing_of_finiteType`).

**Subsumes the previous T_100068** (*domain ∧ Noetherian ∧ N-2 ∧ dim 1 ⟹ J-2*): with this row, `T_100332` (Nagata ∧ dim 1 ⟹ excellent) gives J-2; `isJ2_of_T_100068_of_T_100332` checks it in
Lean.

**Not an iff**, hence `variety: 0`: `ℤ[X]` is excellent but of dimension 2.
-/

variable {R : Type u} [Ring R]

/-- The `≤ 1` form of **T_100068**: a Noetherian N-2 ring (N-2 includes being a domain) of classical
Krull dimension `≤ 1` is a G-ring and universally Japanese. -/
theorem T_100068_le_one (h : (P_64.left R ∨ P_64.right R) ∧ P_138 R ∧
    ringClassicalKrullDim R ≤ 1) : P_133 R ∧ P_140 R := by
  obtain ⟨hnoeth, ⟨hcomm, hdom, hJ⟩, hdim⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hN : IsNoetherianRing R := by
    rcases hnoeth with hl | hr
    · exact hl
    · exact (RingProperty.left_iff_right_of_isMulCommutative hcomm).mpr hr
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by
    rw [← ringClassicalKrullDim_eq_ringKrullDim]; exact_mod_cast hdim)
  have : Ring.DimensionLEOne R := dimensionLEOne_of_krullDimLE_one R
  refine ⟨⟨hcomm, isGrothendieckRing_of_isJapanese_of_dimensionLEOne R hJ⟩,
    ⟨hcomm, ⟨hcomm, fun A _ _ hft hA ↦ ?_⟩, hN⟩⟩
  exact P139.isJapanese_of_finiteType_of_isJapanese_of_krullDimLE_one hJ hft

/-- **T_100068** (`T_100068/LOG.yaml`): *"ring is Noetherian on the left or right AND ring is N-2 AND
has Krull dimension (classical) 1 `===>` ring is Grothendieck AND ring is Nagata."*

The side-code-4 Noetherian hypothesis is `P_64.left R ∨ P_64.right R`; the two agree for a
commutative ring. -/
@[dart_ring_theorem]
theorem T_100068 (h : (P_64.left R ∨ P_64.right R) ∧ P_138 R ∧
    ringClassicalKrullDim R = 1) : P_133 R ∧ P_140 R :=
  T_100068_le_one ⟨h.1, h.2.1, h.2.2.le⟩

/-- **The previous T_100068 is subsumed**: its statement (*domain ∧ Noetherian ∧ N-2 ∧ dim 1 ⟹ J-2*)
follows from `T_100068` and `T_100332` alone. -/
theorem isJ2_of_T_100068_of_T_100332 (h : P_8 R ∧ (P_64.left R ∨ P_64.right R) ∧ P_138 R ∧
    ringClassicalKrullDim R = 1) : P_134 R :=
  have ⟨hcomm, ⟨_, hJ2⟩, _⟩ := T_100332 ⟨(T_100068 h.2).2, h.2.2.2⟩
  ⟨hcomm, hJ2⟩

end DartLean
