module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Dimension.CatenaryDimOne
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

universe u

namespace DartLean

/-! # `T_100069` — a one-dimensional commutative Noetherian ring is universally catenary

**Source.** Matsumura, *Commutative Ring Theory* (`PUB_000062`), §31, Theorem 31.7,
Corollary 2, p. 255: *"A Noetherian ring of dimension `d` is catenary if `d ≤ 2` and is universally catenary if
`d ≤ 1`."*  The row is exactly the `d = 1` case.

**The row has no domain hypothesis**, which the first draft of T_100069 had (*domain ∧ Noetherian ∧
dim 1*).  Matsumura's corollary does not need it.  The row does need **commutative**
(`PROP_000001`), because DaRT's universally catenary (`PROP_000132`) is `commutative_only` and
neither domain, Noetherian nor Krull dimension is.  Without it the row fails for noncommutative
Noetherian domains of classical Krull dimension 1, e.g. the Lipschitz quaternions `ℤ⟨i, j, k⟩`.

**The Lean statement is more general than the row**: `T_100069_le_one` takes dimension `≤ 1`
(a zero-dimensional Noetherian ring is Artinian, hence Cohen–Macaulay).

**Route: not Ratliff.**  Matsumura derives the corollary from Ratliff's criterion (Theorem 31.7,
Corollary 1: `A` is universally catenary iff `A[X]` is catenary).
`DartLean/Slop/Dimension/CatenaryDimOne.lean` goes through Cohen–Macaulay rings instead.  A Noetherian
domain of dimension `≤ 1` is Cohen–Macaulay, hence universally catenary (Matsumura Th. 17.9).
And universal catenarity can be checked modulo minimal primes, since saturated chains starting at `P` stay in
`V(𝔭A) ≅ Spec (A ⧸ 𝔭A)` for a minimal `𝔭 ⊆ P ∩ R`.

**Not an iff**, hence `variety: 0`: `ℤ[X]` is universally catenary of dimension 2.
-/

variable {R : Type u} [Ring R]

/-- The `≤ 1` form of **T_100069**: a commutative Noetherian ring of classical Krull dimension `≤ 1` is
universally catenary. -/
theorem T_100069_le_one (h : P_1 R ∧ (P_64.left R ∨ P_64.right R) ∧
    ringClassicalKrullDim R ≤ 1) : P_132 R := by
  obtain ⟨hcomm, hnoeth, hdim⟩ := h
  have hcomm : IsMulCommutative R := hcomm
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hN : IsNoetherianRing R := by
    rcases hnoeth with hl | hr
    · exact hl
    · exact (RingProperty.left_iff_right_of_isMulCommutative hcomm).mpr hr
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by
    rw [← ringClassicalKrullDim_eq_ringKrullDim]; exact_mod_cast hdim)
  exact ⟨hcomm, isUniversallyCatenaryRing_of_krullDimLE_one R⟩

/-- **T_100069** (`T_100069/LOG.yaml`): *"ring is commutative AND ring is Noetherian on the left or
right AND has Krull dimension (classical) 1 `===>` ring is universally catenary."*

The side-code-4 Noetherian hypothesis is `P_64.left R ∨ P_64.right R`; the two agree for a
commutative ring. -/
@[dart_ring_theorem]
theorem T_100069 (h : P_1 R ∧ (P_64.left R ∨ P_64.right R) ∧
    ringClassicalKrullDim R = 1) : P_132 R :=
  T_100069_le_one ⟨h.1, h.2.1, h.2.2.le⟩

/-- The first draft of T_100069, with a domain hypothesis and the commutativity it silently needed:
a special case of `T_100069`. -/
theorem T_100069_of_isDomain (h : P_1 R ∧ P_8 R ∧ (P_64.left R ∨ P_64.right R) ∧
    ringClassicalKrullDim R = 1) : P_132 R :=
  T_100069 ⟨h.1, h.2.2⟩

end DartLean
