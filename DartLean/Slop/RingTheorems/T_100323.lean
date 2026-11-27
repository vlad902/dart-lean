module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_24.Def
public import DartLean.RingProperties.P_54.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.CommutativeAlgebra.GoldmanSemilocal
public import DartLean.Slop.RingTheorems.T_372
public import DartLean.Slop.Dimension.AlmostDedekindDimOne
public import DartLean.Slop.Valuation.FGCSemilocal

@[expose] public section

universe u

namespace DartLean

/-! # `T_100323` — a Noetherian non-field domain is Goldman iff it is semilocal of dimension one

**Citation** (`T_100323/CITE.yaml`): P.-J. Cahen and J.-L. Chabert, *Integer-Valued
Polynomials*, Math. Surveys Monogr. 48, AMS (1997), Section VII.4, p. 177 (recalled properties of
Goldman ideals; cf. Exercise VII.21(ii) and Kaplansky, *Commutative Rings*): a Noetherian domain
that is not a field is a G-domain iff it is semilocal of dimension one.

**Statement.** `T_100323` reads: "ring is Goldman domain AND ring is
Noetherian on the left and right AND ring is not field <==> has Krull dimension (classical) 1 AND
ring is semilocal AND ring is commutative AND ring is Noetherian on the left and right AND ring is
domain AND ring is not field".  On the left-hand side, the source's commutative domain hypothesis
is implied by Goldman domain (`T_372`).  It is derived from two
generalizations, each its own DaRT row:
* `T_100323_2` (`LOG_2.yaml`): **Noetherian ∧ Goldman ⟹ semilocal** — no ¬field hypothesis;
* `T_100323_3` (`LOG_3.yaml`): **commutative domain ∧ semilocal ∧ dim `= 1` ⟹ Goldman** — no
  Noetherian or ¬field hypothesis (uniform form `T_100323_3_le_one`: dim `≤ 1`).
These go beyond the cited statement (which assumes Noetherian throughout).

**Proof.** (⟹) In a Noetherian Goldman domain a chain `⊥ < p < m` is impossible
(`not_P_145_of_lt_of_lt`), so nonzero primes are maximal; every nonzero maximal ideal contains the
Goldman witness `u` and is minimal over `(u)`, and a Noetherian ring has finitely many such
(`GoldmanSemilocal.finite_maximal_of_P_145`).  ¬field gives dimension exactly `1`.
(⟸) In a domain of dimension `≤ 1` with finitely many maximal ideals, the product of nonzero
elements, one from each maximal ideal, is a nonzero element of the Jacobson radical, which makes
`R` Goldman (`GoldmanSemilocal.P_145_of_finite_maximal`). -/

variable {R : Type u} [Ring R]

/-- **T_100323, second generalization**: Noetherian (both sides) ∧ Goldman domain ⟹ semilocal. -/
@[dart_ring_theorem]
theorem T_100323_2 : (P_64.left R ∧ P_64.right R) ∧ P_145 R → P_24 R := by
  rintro ⟨⟨hnoeth, -⟩, h145⟩
  obtain ⟨hcomm, hdom⟩ := T_372 h145
  dsimp only [P_1, P_64, P_8, RingProperty.left, SymmetricRingProperty.coe_apply]
    at hcomm hnoeth hdom
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsNoetherianRing R := hnoeth
  exact P_24_of_finite_maximal (GoldmanSemilocal.finite_maximal_of_P_145 h145)

/-- **T_100323, first generalization, uniform form**: a commutative semilocal domain of classical
Krull dimension `≤ 1` is a Goldman domain. -/
theorem T_100323_3_le_one :
    P_1 R ∧ P_8 R ∧ P_24 R ∧ ringClassicalKrullDim R ≤ 1 → P_145 R := by
  rintro ⟨hcomm, hdom, h24, hdim⟩
  dsimp only [P_1, P_8, SymmetricRingProperty.coe_apply] at hcomm hdom
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hle : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by
    rw [← ringClassicalKrullDim_eq_ringKrullDim]; exact_mod_cast hdim)
  have hmax := (Ring.krullDimLE_one_iff_of_noZeroDivisors (R := R)).mp hle
  have : Ring.DimensionLEOne R := ⟨fun h0 hp => hmax _ h0 hp⟩
  exact GoldmanSemilocal.P_145_of_finite_maximal (AlmostDedekindDim.finite_maximal_of_P_24 h24)

/-- **T_100323, first generalization** (DaRT row `LOG_3.yaml`): commutative ∧ domain ∧ semilocal ∧
classical Krull dimension `= 1` ⟹ Goldman domain. -/
@[dart_ring_theorem]
theorem T_100323_3 : P_1 R ∧ P_8 R ∧ P_24 R ∧ ringClassicalKrullDim R = 1 → P_145 R :=
  fun ⟨h1, h8, h24, hdim⟩ => T_100323_3_le_one ⟨h1, h8, h24, hdim.le⟩

/-- **T_100323**: for a commutative Noetherian (both sides) domain that is not a field, Goldman domain
⟺ classical Krull dimension `= 1` ∧ semilocal. -/
theorem T_100323_iff (h : P_1 R ∧ (P_64.left R ∧ P_64.right R) ∧ P_8 R ∧ ¬ P_54 R) :
    P_145 R ↔ ringClassicalKrullDim R = 1 ∧ P_24 R := by
  obtain ⟨hcomm, hnoeth, hdom, h54⟩ := h
  refine ⟨fun h145 => ⟨?_, T_100323_2 ⟨hnoeth, h145⟩⟩,
    fun ⟨hdim, h24⟩ => T_100323_3 ⟨hcomm, hdom, h24, hdim⟩⟩
  dsimp only [P_1, P_8, P_54, P_64, RingProperty.left, SymmetricRingProperty.coe_apply]
    at hcomm hdom h54 hnoeth
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsNoetherianRing R := hnoeth.1
  have hnf : ¬ IsField R := h54
  have : Ring.KrullDimLE 1 R := GoldmanSemilocal.krullDimLE_one_of_P_145 h145
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  exact AlmostDedekindDim.ringKrullDim_eq_one_of_krullDimLE_one hnf

/-- **T_100323** (DaRT row `LOG.yaml`, `variety: 1`): Goldman domain ∧ Noetherian (both sides) ∧
not a field ⟺ classical Krull dimension `= 1` ∧ semilocal ∧ commutative ∧ Noetherian (both sides)
∧ domain ∧ not a field. -/
@[dart_ring_theorem]
theorem T_100323 :
    P_145 R ∧ (P_64.left R ∧ P_64.right R) ∧ ¬ P_54 R ↔
      ringClassicalKrullDim R = 1 ∧ P_24 R ∧ P_1 R ∧ (P_64.left R ∧ P_64.right R) ∧ P_8 R ∧
        ¬ P_54 R :=
  ⟨fun ⟨h145, hN, h54⟩ =>
    have hg := ⟨(T_372 h145).1, hN, (T_372 h145).2, h54⟩
    ⟨((T_100323_iff hg).mp h145).1, ((T_100323_iff hg).mp h145).2, hg⟩,
    fun ⟨hdim, h24, hg⟩ => ⟨(T_100323_iff hg).mpr ⟨hdim, h24⟩, hg.2.1, hg.2.2.2⟩⟩

end DartLean
