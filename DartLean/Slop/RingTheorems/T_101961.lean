module

public import DartLean.Slop.Completion.AB5StarJ1
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingProperties.P_131.Def
public import DartLean.Slop.RingProperties.P_141.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101961` — a commutative catenary dual ring is J-1

**Statement.**  *"ring is catenary AND ring is dual on the left ===> ring is J-1"*
(`T_101961/LOG.yaml`; DaRT's `commutative` hypothesis is part of `P_131`).  The right-handed
mirror is `T_101961_right`.

**Strengthening.**  Duality is used only through the AB5\* property of the ideal lattice
(`K + ⋂ᵢ Tᵢ = ⋂ᵢ (K + Tᵢ)` for downward directed families), and catenarity only to bound the
Krull dimension.  The core result, `AB5Ring.isOpen_regularLocus`, is: *every
commutative ring of finite Krull dimension with an AB5\* ideal lattice is J-1*.  This also
contains `T_101937` (linearly compact rings are AB5\*).  The general finite-dimensional form is
`T_101961_finiteDim`.  Neither hypothesis can simply be dropped: dual
valuation-type rings of infinite rank (e.g. `R_101182`, dual, non-catenary) need not be J-1, and
catenary rings in general need not be J-1.

**Proof** (`DartLean/Slop/Completion/AB5Star*.lean`).
1. A commutative dual ring is AB5\*: the annihilator is an inclusion-reversing involution of the
   ideal lattice (`AB5Ring.isAB5Star_of_P91`).
2. An AB5\* ring has finitely many maximal ideals and finitely many minimal primes, so a catenary
   one is finite-dimensional (`AB5Ring.exists_dimLE_of_catenary`).
3. The core step: reduce to the quotients by minimal primes via closed supports, then argue on a
   local AB5\* domain by induction on the dimension: Noetherian ones are J-1 because every ideal
   of the completion is extended (`AB5Ring.isOpen_regularLocus_of_isNoetherianRing`); if some
   `⋂ₙ xⁿR ≠ 0`, pass to `R[1/x]` (`AB5Ring.isAB5Star_away`);
   otherwise the spectrum is finite or the ring is Noetherian (`AB5Ring.finite_primeSpectrum`, via
   `AB5Ring.not_antichain`, `AB5Ring.isNoetherianRing_of_wellFoundedGT` and
   `AB5Ring.isNoetherianRing_localization`).

**Citation.**  None; the argument is this project's.  Relevant background: Hajarnavis–Norton 1985,
Ánh–Herbera–Menini 1998 and 2002, Nicholson–Yousif 1999, Zelinsky 1953.
-/

variable {R : Type u} [Ring R]

/-- **Finite-dimensional commutative dual rings are J-1** (the strong form of `T_101961`). -/
theorem T_101961_finiteDim (hc : P_1 R) (hd : P_91.left R) (n : ℕ)
    (hdim : ringClassicalKrullDim R ≤ n) : P_141 R := by
  have hc' : IsMulCommutative R := hc
  let : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hc', AB5Ring.isOpen_regularLocus (n := n) (AB5Ring.isAB5Star_of_P91 hd) fun s => ?_⟩
  have h1 := Order.LTSeries.length_le_krullDim s
  rw [ringClassicalKrullDim_eq_ringKrullDim] at hdim
  have h2 : (s.length : WithBot ℕ∞) ≤ n := h1.trans hdim
  exact_mod_cast h2

/-- **T_101961** (`0:131 ∧ 2:91 ⟹ 0:141`): *a commutative catenary dual ring is J-1.* -/
@[dart_ring_theorem]
theorem T_101961 : P_131 R ∧ P_91.left R → P_141 R := by
  rintro ⟨⟨hc, hcat⟩, hd⟩
  let : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hc, AB5Ring.isOpen_regularLocus_of_catenary (AB5Ring.isAB5Star_of_P91 hd) hcat⟩

/-- **T_101961, right-handed hypothesis** (the DaRT mirror). -/
theorem T_101961_right : P_131 R ∧ P_91.right R → P_141 R := by
  rintro ⟨h131, hd⟩
  refine T_101961 ⟨h131, ?_⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ h131.1
  exact P_91.well_defined (RingEquiv.toOpposite R).symm hd

end DartLean
