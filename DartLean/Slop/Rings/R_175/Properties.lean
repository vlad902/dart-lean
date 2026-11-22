module

public import DartLean.Slop.Excellence.FieldExcellentP136
public import DartLean.Slop.Rings.R_175.Def
public import DartLean.Slop.RingProperties.P_51.Meta
public import DartLean.Slop.RingTheorems.T_100015

@[expose] public section

/-! # `R_175`: ring-property facts

Proofs of `P_m` facts about `R_175` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- DART records `PROP_000051` (polynomial identity) as **true on both sides** for
`RING_000175` (`ℚ[T; T⁻¹]`), with the bespoke reason "SUBRING_OF ring=3".

Here it is free from commutativity instead: every commutative ring satisfies the identity
`x₀x₁ − x₁x₀` (`P_51_of_isMulCommutative`), and `R_175` is a `CommRing`.  `P_51` is a
`SymmetricRingProperty`, so this covers `has_on_left = has_on_right = true`. -/
@[dart_ring_property]
theorem P_51_R_175 : P_51 R_175 := P_51_of_isMulCommutative R_175 ⟨⟨mul_comm⟩⟩

end

section

/-- **`RING_000175` (`ℚ[t, t⁻¹]`) is not (left) primitive** (`PROP_000074`): a primitive PI ring is
simple Artinian (Kaplansky, `T_100015`), and `R_175` is PI (`P_51_R_175`, commutative); but a
commutative simple ring is a field (`isSimpleRing_iff_isField`), which `R_175` is not
(`R_175_not_isField`). -/
@[dart_ring_property]
theorem not_P_74_left_R_175 : ¬ P_74.left R_175 := fun h => by
  have h4 := T_100015 ⟨(Or.inl h), P_51_R_175⟩
  exact R_175_not_isField ((isSimpleRing_iff_isField R_175).1 h4.1)

end

section

/-- `ℚ[x, x⁻¹]` is excellent: it is the localization of the finitely generated `ℚ`-algebra
`ℚ[x]` at the powers of `x` (`P_136_of_isLocalization_of_finiteType_field`). -/
@[dart_ring_property]
theorem P_136_R_175 : P_136 R_175 :=
  P_136_of_isLocalization_of_finiteType_field (K := ℚ) (Polynomial ℚ) inferInstance
    (Submonoid.powers Polynomial.X) (LaurentPolynomial ℚ)

end

end DartLean
