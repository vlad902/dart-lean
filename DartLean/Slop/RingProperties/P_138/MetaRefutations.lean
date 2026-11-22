module

public import DartLean.Slop.RingProperties.P_138.Meta
public import DartLean.Slop.RingProperties.P_138.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingTheorems.T_350
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.Rings.R_100245.Def
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.Products.PiDomainFamilyProducts
@[expose] public section

/-! # Hand-written refutations for `P_138` -/

namespace DartLean

/-- **Arbitrary corners — REFUTED.**  `e = 0` is a legal idempotent and `0·R·0` is the zero ring,
which is not a domain, hence not N-2; `ULift ℚ` is (`P_138_of_field`). -/
@[dart_metaproperty]
theorem not_MP_7_P_138.{u} : ¬ MP_7.{u} P_138 :=
  not_MP_7_of_requires_nontrivial (fun h => by obtain ⟨_, ⟨_, _⟩⟩ := h; infer_instance)
    (P_138_of_field QWitness.{u})

/-- **Finite products — REFUTED at `|ι| = 2`.**  DART-unrecorded (`METAPROP_000005` has no record
for `PROP_000138`).

Exactly as for `P_137`: `P_138`'s predicate contains `IsDomain R` outright, and a product of two
nontrivial rings has the zero divisors `(1,0)`, `(0,1)`
(`PiDomainObstruction.not_isDomain_pi`).  `𝔽₂` is N-2, `𝔽₂ × 𝔽₂` is not. -/
@[dart_metaproperty]
theorem not_MP_5_P_138 : ¬ MP_5.{u} P_138 :=
  PiDomainObstruction.not_MP_5_of_isDomain (fun h ↦ h.2.1) F2Witness.{u} (P_138_of_field _)

/-- `P_138` (N-2) forces the ring to be a domain. -/
theorem isDomain_of_P_138 {R : Type*} [Ring R] (h : P_138.left R) : IsDomain R := by
  obtain ⟨_, hd, _⟩ := h
  exact hd

/-- **`MP_11` ("is local") is FALSE for `P_138` (N-2).**  DART-unrecorded.  Every stalk of the
Boolean ring `∏_ℕ 𝔽₂` (`BooleanWitness`) is a field, which has `P_138` (`P_138_of_field`), but
`∏_ℕ 𝔽₂` is not a domain (`not_MP_11_of_forces_isDomain`). -/
@[dart_metaproperty]
theorem not_MP_11_P_138.{u} : ¬ MP_11.{u} P_138 :=
  not_MP_11_of_forces_isDomain (fun h => isDomain_of_P_138 h) P_138_of_field

/-- **Power series rings — REFUTED.**  DART-unrecorded (`METAPROP_000014` has no record for
`PROP_000138`).  Witness `W := R_100220.W`, a valuation subring of an algebraic closure of
the rank-`ω` Hahn field `Frac (R_100099.V)` dominating `R_100099.V`.  `W` is N-2 because its
fraction field is algebraically closed (`R_100220.P_138_W`), while `W⟦X⟧` is not even N-1
(`R_100220.not_module_finite_integralClosure_W`): the escaping square roots
`t^{εₘ}·√(1 + X·t^{-2εₘ})` of `R_100099` have no common denominator, since
`⋂ₘ t^{εₘ}·W = 0`.  N-2 `⟹` N-1 is `T_350`. -/
@[dart_metaproperty]
theorem not_MP_14_P_138.{u} : ¬ MP_14.{u} P_138 := by
  intro h
  obtain ⟨_, _, hfin⟩ := T_350 (h R_100220.P_138_W.{u})
  exact R_100220.not_module_finite_integralClosure_W.{u} hfin

/-- **Polynomial rings — REFUTED.**  DART-unrecorded (`METAPROP_000012` has no record for
`PROP_000138`).  Witness: the D+M ring `R = {f ∈ ℂ⟦t^ℚ⟧ | f(0) algebraic over ℚ}` inside the
algebraically closed Hahn field `K = ℂ((t^ℚ))`.  `R` is integrally closed with fraction field
`K`, hence N-2 (`R_100245.P_138_R`).  `R[X]` is not N-2 (`R_100245.not_P_138_polynomial`): in
`L = Frac(R[X])(√(X - c))`, `c` transcendental, every `m√(X - c)` (`v m > 0`) is integral while the
`√(X - c)`-coordinates of integral elements have constant terms in the non-finitely-generated
maximal ideal `M`.  Stacks 032O / Nagata's theorem needs a Noetherian hypothesis; `R` is not
Noetherian. -/
@[dart_metaproperty]
theorem not_MP_12_P_138.{u} : ¬ MP_12.{u} P_138 :=
  (show PolynomialRingOf (Polynomial R_100245.R) R_100245.R from ⟨RingEquiv.refl _⟩).not_MP_12
    (P_138.ulift_iff.mpr R_100245.P_138_R)
    (fun h => R_100245.not_P_138_polynomial (P_138.ulift_iff.mp h))

end DartLean
