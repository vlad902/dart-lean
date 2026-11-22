module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_24.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Radicals.DimensionOneJacobson
public import DartLean.Slop.Valuation.FGCSemilocal

@[expose] public section

universe u

namespace DartLean

/-! # `T_100221` — a one-dimensional Noetherian domain that is not semilocal is Jacobson

**Citation** (`T_100221/CITE.yaml`): The Stacks Project, *Commutative Algebra*, Lemma 10.35.6
(tag 00G4): a Noetherian domain of dimension `1` with infinitely many maximal ideals is Jacobson.

**Statement vs entry:** same (the entry already has `DIM_000001 ≤ 1`; the `LOG.yaml` row records
the value `1`, the value `0` being vacuous since a field is semilocal).

**Proof.**  For a commutative ring, not semilocal means infinitely many maximal ideals
(`P_24_of_finite_maximal`).  In a domain of dimension `≤ 1` every nonzero prime is maximal, so
by `isJacobsonRing_of_dimensionLEOne_of_jacobson_eq_bot` it suffices that `J(R) = 0`.  If
`0 ≠ x ∈ J(R)`, every maximal ideal contains `x` and is then minimal over `(x)` (a prime between
`(x)` and `m` is nonzero, hence maximal); but a Noetherian ring has only finitely many minimal
primes over `(x)`. -/

section Lemma

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]

/-- **Stacks 00G4.**  A Noetherian domain of Krull dimension `≤ 1` with infinitely many maximal
ideals is a Jacobson ring. -/
theorem isJacobsonRing_of_krullDimLE_one_of_infinite_maximal [Ring.KrullDimLE 1 A]
    (hinf : {I : Ideal A | I.IsMaximal}.Infinite) : IsJacobsonRing A := by
  have hmax : ∀ I : Ideal A, I ≠ ⊥ → I.IsPrime → I.IsMaximal :=
    Ring.krullDimLE_one_iff_of_noZeroDivisors.mp inferInstance
  have : Ring.DimensionLEOne A := ⟨fun h0 hp => hmax _ h0 hp⟩
  refine isJacobsonRing_of_dimensionLEOne_of_jacobson_eq_bot ?_
  rw [eq_bot_iff]
  intro x hx
  rw [Ideal.mem_bot]
  by_contra hx0
  rw [← Ideal.jacobson_bot, Ideal.jacobson, Submodule.mem_sInf] at hx
  apply hinf
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing A (Ideal.span {x})).subset ?_
  intro m (hm : m.IsMaximal)
  have hxm : Ideal.span {x} ≤ m := (Ideal.span_singleton_le_iff_mem m).mpr (hx m ⟨bot_le, hm⟩)
  refine ⟨⟨hm.isPrime, hxm⟩, fun q ⟨hq, hxq⟩ hqm => ?_⟩
  have hq0 : q ≠ ⊥ := fun h => hx0 (by
    have := (Ideal.span_singleton_le_iff_mem q).mp hxq
    rwa [h, Ideal.mem_bot] at this)
  exact ((hmax q hq0 hq).eq_of_le hm.ne_top hqm).ge

end Lemma

variable {R : Type u} [Ring R]

/-- **T_100221**: commutative ∧ domain ∧ Noetherian (both sides) ∧ classical Krull dimension `≤ 1`
∧ not semilocal ⟹ Jacobson. -/
theorem T_100221_le :
    P_1 R ∧ P_8 R ∧ (P_64.left R ∧ P_64.right R) ∧ ringClassicalKrullDim R ≤ 1 ∧ ¬ P_24 R →
      P_125 R := by
  dsimp only [P_1, P_8, P_64, P_125, RingProperty.left, SymmetricRingProperty.coe_apply]
  rintro ⟨hcomm, hdom, ⟨hnoeth, -⟩, hdim, h24⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsNoetherianRing R := hnoeth
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by
    rw [← ringClassicalKrullDim_eq_ringKrullDim]; exact_mod_cast hdim)
  refine ⟨hcomm, isJacobsonRing_of_krullDimLE_one_of_infinite_maximal fun hfin => h24 ?_⟩
  exact P_24_of_finite_maximal hfin

/-- **T_100221** (`T_100221/LOG.yaml`), the row's exact value `1` of `T_100221_le`. -/
@[dart_ring_theorem]
theorem T_100221 :
    P_1 R ∧ P_8 R ∧ P_64.left R ∧ P_64.right R ∧ ringClassicalKrullDim R = 1 ∧ ¬ P_24 R →
      P_125 R := fun ⟨h1, h8, hl, hr, hd, h24⟩ => T_100221_le ⟨h1, h8, ⟨hl, hr⟩, hd.le, h24⟩

end DartLean
