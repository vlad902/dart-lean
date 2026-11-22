module

public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.CommutativeAlgebra.CohenMacaulayLowDim
public import DartLean.Slop.RingProperties.P_117.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100157` — a one-dimensional reduced Noetherian commutative ring is Cohen–Macaulay

**Citation** (`T_100157/CITE.yaml`): H. Matsumura, *Commutative Ring Theory*, Cambridge (1986),
Exercise 17.1(b), p. 139: *"A one-dimensional ring is CM provided that it is reduced"* (rings in
Matsumura's §17 are Noetherian).

**Proof** (`isCohenMacaulayRing_of_isReduced_of_ringKrullDim_le_one`,
`DartLean/Slop/CommutativeAlgebra/CohenMacaulayLowDim.lean`): at a prime `𝔭`, `R_𝔭` is reduced, Noetherian, local of
dimension `≤ 1`.  If its maximal ideal is minimal, `dim R_𝔭 = 0 ≤ depth`.  Otherwise prime avoidance
over the finitely many minimal primes gives `x ∈ 𝔪` in none of them; in a reduced ring such an `x`
is a nonzerodivisor, so `depth ≥ 1 ≥ dim`.

**Sides.** `P_117` is `commutative_only`, so the commutativity conjunct is needed (as the entry
says); with it, the two sides of `P_64` coincide and only `.left` is used.

**Statement vs entry:** same row; the Lean core `T_100157_le_one` is the `DIM_000001 ≤ 1` form
(the `= 0` case is already in DaRT). -/

variable {R : Type u} [Ring R]

/-- **T_100157, uniform form**: Noetherian ∧ commutative ∧ classical Krull dimension `≤ 1` ∧ reduced
⟹ Cohen–Macaulay. -/
theorem T_100157_le_one (hnoeth : P_64.left R) (hcomm : P_1 R)
    (hdim : ringClassicalKrullDim R ≤ 1) (hred : P_10 R) : P_117 R := by
  have hcomm' : IsMulCommutative R := hcomm
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsNoetherianRing R := hnoeth
  have : IsReduced R := hred
  rw [ringClassicalKrullDim_eq_ringKrullDim] at hdim
  exact ⟨hcomm', inferInstance, isCohenMacaulayRing_of_isReduced_of_ringKrullDim_le_one R hdim⟩

/-- **T_100157** (DaRT side codes `1, 0, 0, 0 ⟹ 0`): *Noetherian (both sides) ∧ commutative ∧ Krull
dimension (classical) `= 1` ∧ reduced ⟹ Cohen–Macaulay*. -/
@[dart_ring_theorem]
theorem T_100157 : P_64.left R ∧ P_64.right R ∧ P_1 R ∧ ringClassicalKrullDim R = 1 ∧ P_10 R →
    P_117 R := fun ⟨hn, _, hc, hd, hr⟩ => T_100157_le_one hn hc hd.le hr

end DartLean
