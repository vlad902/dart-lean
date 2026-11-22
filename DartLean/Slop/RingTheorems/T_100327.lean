module

public import DartLean.RingProperties.P_24.Def
public import DartLean.RingProperties.P_65.Def
public import DartLean.Slop.CommutativeAlgebra.GoldmanSemilocal
public import DartLean.Slop.RingTheorems.T_284
public import DartLean.Slop.RingTheorems.T_313
public import Mathlib.RingTheory.DedekindDomain.PID
public import DartLean.Slop.Dimension.AlmostDedekindDimOne
public import DartLean.Slop.Valuation.FGCSemilocal

@[expose] public section

universe u

namespace DartLean

/-! # `T_100327` — a Krull Goldman domain is a semilocal principal ideal domain

**Citation** (`T_100327/CITE.yaml`): R. E. Block, *The irreducible representations of the Lie
algebra sl(2) and of the Weyl algebra*, Adv. Math. 39 (1981) 69–110, §4.5, p. 92 (asserted
there without proof): a Krull domain is a G-domain iff it is a PID with only finitely many primes.

**Statement vs entry:** generalized.  The entry concludes only "PID (both sides)"; `T_100327`
also concludes **semilocal** (`P_24`), which is Block's "finitely many primes".  Block's converse
is `T_100327_2` (`LOG_2.yaml`), which needs the hypothesis *commutative* (two-sided noncommutative
semilocal PIDs exist and are neither Krull nor Goldman, those being commutative-only properties).

**Proof.**  Forward: `GoldmanSemilocal.isDedekindDomain_and_finite_maximal_of_krull` (the Goldman
witness `u` lies in every nonzero prime; only finitely many height-one primes contain `u`; prime
avoidance and "a nonzero nonunit lies in a height-one prime" force every nonzero maximal ideal to
be one of them, so `dim ≤ 1` and `R` is Dedekind with finitely many maximal ideals), then
`IsPrincipalIdealRing.of_finite_maximals` and `P_24_of_finite_maximal`.  Converse: a commutative
PID is Dedekind (`T_313`) hence Krull (`T_284`), and a Dedekind domain with finitely many maximal
ideals is Goldman (`GoldmanSemilocal.P_145_of_finite_maximal`). -/

variable {R : Type u} [Ring R]

/-- **T_100327, generalized**: Krull domain ∧ Goldman domain ⟹ principal ideal domain (both sides)
∧ semilocal. -/
@[dart_ring_theorem]
theorem T_100327 : P_130 R ∧ P_145 R → (P_65.left R ∧ P_65.right R) ∧ P_24 R := by
  rintro ⟨h130, h145⟩
  dsimp only [P_130, SymmetricRingProperty.coe_apply] at h130
  obtain ⟨hcomm, hdom, hK⟩ := h130
  let _ : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨hded, hfin⟩ := GoldmanSemilocal.isDedekindDomain_and_finite_maximal_of_krull hK h145
  have hL : P_65.left R := ⟨hdom, IsPrincipalIdealRing.of_finite_maximals hfin⟩
  exact ⟨⟨hL, RingProperty.right_of_isMulCommutative hcomm hL⟩, P_24_of_finite_maximal hfin⟩

/-- **T_100327, converse** (Block's "PID with finitely many primes ⟹ Krull G-domain"): commutative ∧
principal ideal domain (both sides) ∧ semilocal ⟹ Krull domain ∧ Goldman domain. -/
@[dart_ring_theorem]
theorem T_100327_2 : P_1 R ∧ (P_65.left R ∧ P_65.right R) ∧ P_24 R → P_130 R ∧ P_145 R := by
  rintro ⟨hcomm, h65, h24⟩
  have h111 : P_111 R := T_313 ⟨hcomm, Or.inl h65.1⟩
  refine ⟨T_284 h111, ?_⟩
  dsimp only [P_1, P_111, SymmetricRingProperty.coe_apply] at hcomm h111
  obtain ⟨_, hded⟩ := h111
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsDedekindDomain R := hded
  exact GoldmanSemilocal.P_145_of_finite_maximal (AlmostDedekindDim.finite_maximal_of_P_24 h24)

end DartLean
