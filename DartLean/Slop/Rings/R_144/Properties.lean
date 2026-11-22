module

public import DartLean.Slop.Rings.R_144.Def
public import DartLean.Slop.Rings.R_144.DimOne
public import DartLean.Slop.RingProperties.P_169.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_68.Def

@[expose] public section

/-! # `R_144`: ring-property facts

Proofs of `P_m` facts about `R_144` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

variable {prm : R_144.Param}

/-- `RING_000144` is commutative (`PROP_000001`). -/
@[dart_ring_property]
theorem P_1_R_144 (prm : R_144.Param) : P_1 (R_144 prm) := by
  dsimp [P_1, R_144]
  infer_instance

end

section

variable {prm : R_144.Param}

/-- `RING_000144` is **not local** (`PROP_000023 = false`): the series variable `x` and `1 - x`
are both nonunits of `D₁ ∩ D₂` (`x⁻¹ ∉ D₁` and `(1-x)⁻¹ ∉ D₂`) and they sum to `1`. -/
@[dart_ring_property]
theorem not_P_23_R_144 (prm : R_144.Param) : ¬ P_23 (R_144 prm) := by
  dsimp [P_23]
  exact R_144_not_isLocalRing

end

noncomputable section

variable {prm : R_144.Param}

/-- `RING_000144 × PROP_000067`: **`R_144` is a Bézout ring** (both sides — it is commutative).

The generator of `(a, b)` is written down explicitly in `Localization.lean`: whichever of `a`, `b`
is `v₁`-smaller, times `1 - x`, plus the other times `x`.  This is Kaplansky, *Commutative Rings*,
Theorem 107 (a finite intersection of pairwise independent valuation rings of a field is Prüfer)
plus semilocality, which is the reason Shores–Wiegand give in Example 4.4. -/
@[dart_ring_property]
theorem P_67_left_R_144 (prm : R_144.Param) : P_67.left (R_144 prm) := R_144_isBezout

/-- `RING_000144 × PROP_000067`, **right**: `R_144` is commutative, so the right cell transports
from the left one. -/
@[dart_ring_property]
theorem P_67_right_R_144 (prm : R_144.Param) : P_67.right (R_144 prm) :=
  (RingProperty.left_iff_right_of_isMulCommutative (P := P_67)
    CommMagma.to_isCommutative).mp (P_67_left_R_144 prm)

end

noncomputable section

variable {prm : R_144.Param}

/-! `RING_000144 × PROP_000068`: **`R_144` is a Bézout domain.**

`R_144` being a Bézout ring is `P_67_left_R_144`/`P_67_right_R_144`. -/

/-- `PROP_000068` for `RING_000144`, **left** — see the note above. -/
@[dart_ring_property]
theorem P_68_left_R_144 (prm : R_144.Param) : P_68.left (R_144 prm) := ⟨inferInstance,
    R_144_isBezout⟩

/-- `PROP_000068` for `RING_000144`, **right** — see the note above. -/
@[dart_ring_property]
theorem P_68_right_R_144 (prm : R_144.Param) : P_68.right (R_144 prm) :=
  (RingProperty.left_iff_right_of_isMulCommutative (P := P_68)
  CommMagma.to_isCommutative).mp ⟨inferInstance, R_144_isBezout⟩

end

section

variable {prm : R_144.Param}

/-- `RING_000144 × PROP_000138`: **Osofsky's ring is N-2.**  Its fraction field `F144 = ℂ((x^ℚ))`
is algebraically closed (`R_144_fractionRing_isAlgClosed`), so the only finite extension is the
fraction field itself, and `R_144` is integrally closed (a Bézout, hence GCD, domain): the integral
closure of `R_144` in any finite extension is `R_144`. -/
@[dart_ring_property]
theorem P_138_R_144 (prm : R_144.Param) : P_138 (R_144 prm) := SqDomain.P_138_of_isAlgClosed
    (R_144 prm)

end

noncomputable section

variable {prm : R_144.Param}

/-- Every maximal ideal of `R_144` is `M144` or `M144sec`, so **any** set of maximal ideals is
finite. -/
theorem R_144_setOf_isMaximal_finite (I : Ideal (R_144 prm)) :
    {m : Ideal (R_144 prm) | m.IsMaximal ∧ I ≤ m}.Finite := by
  refine Set.Finite.subset (Set.toFinite ({M144 prm, M144sec prm} : Set (Ideal (R_144 prm)))) ?_
  rintro m ⟨hm, -⟩
  rcases isMaximal_eq hm with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- **`R_144` is `h`-local.**  The finiteness clause is free (there are only two maximal ideals,
`isMaximal_eq`); uniqueness is `not_le_and_le`: `x(1−x)` is a common "uniformizer" for the two
valuations, so a nonzero prime cannot sit inside both maximal ideals. -/
theorem isHLocal_R_144 : IsHLocal (R_144 prm) := by
  refine ⟨fun I _ _ => R_144_setOf_isMaximal_finite I, ?_⟩
  intro P hP hbot
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal P hP.ne_top
  refine ⟨m, ⟨hm, hle⟩, ?_⟩
  rintro m' ⟨hm', hle'⟩
  by_contra hne
  -- two distinct maximal ideals above `P` must be `M144` and `M144sec` in some order
  rcases isMaximal_eq hm with rfl | rfl <;> rcases isMaximal_eq hm' with rfl | rfl
  · exact hne rfl
  · exact not_le_and_le hP hbot hle hle'
  · exact not_le_and_le hP hbot hle' hle
  · exact hne rfl

/-- `RING_000144 × PROP_000166`: **Osofsky's Type I ring is an `h`-local domain.**

Shores–Wiegand, *Rings whose finitely generated modules are direct sums of cyclics*, J. Algebra
**32** (1974), Example 4.4, p. 166.  The proof here is self-contained and does **not** use the
classical input `F144_isAlgClosed` beyond the construction of `phi144` itself: it only needs that
`R_144` is the intersection of two valuation subrings of a field, which forces the maximal
spectrum to be `{M₁ ∩ R, M₂ ∩ R}`, plus the element `x(1−x)` which has positive valuation for
both valuations and divides a power of every nonzero element. -/
@[dart_ring_property]
theorem P_166_R_144 (prm : R_144.Param) : P_166 (R_144 prm) :=
  ⟨CommMagma.to_isCommutative, inferInstance, isHLocal_R_144⟩

end

noncomputable section

variable {prm : R_144.Param}

/-- **Every proper quotient of `R_144` is linearly compact.**

Brandal's Theorem 2.9 "⟸" (`isLinearlyCompact_quotient_of_isHLocal'`,
`DartLean/Slop/CommutativeAlgebra/HLocal.lean`): `R_144` is an `h`-local domain (`isHLocal_R_144`) whose
localizations at the two maximal ideals are the almost maximal valuation rings `D₁`, `D₂`
(`R_144_isAlmostMaximalValuation_localization`). -/
theorem R_144_isLinearlyCompact_quotient {J : Ideal (R_144 prm)} (hJ : J ≠ ⊥) :
    IsLinearlyCompact (R_144 prm ⧸ J) (R_144 prm ⧸ J) :=
  isLinearlyCompact_quotient_of_isHLocal' isHLocal_R_144
    R_144_isAlmostMaximalValuation_localization hJ

/-- **`R_144` is an almost maximal domain** (`RING_000144 × PROP_000169`) — Shores–Wiegand,
Example 4.4, p. 166 ("`R` is an almost maximal Bézout domain"). -/
@[dart_ring_property]
theorem P_169_R_144 (prm : R_144.Param) : P_169 (R_144 prm) := by
  refine ⟨CommMagma.to_isCommutative, inferInstance, CommMagma.to_isCommutative, ?_⟩
  intro J hJ
  exact ⟨CommMagma.to_isCommutative,
    (p170_left_iff_isLinearlyCompact (R_144 prm ⧸ J)).mpr (R_144_isLinearlyCompact_quotient hJ)⟩

end

section

variable {prm : R_144.Param}

/-- `RING_000144 × PROP_000176` (left): **Osofsky's ring is not semi-Noetherian.**  Its Jacobson
radical `J = M144 ⊓ M144sec` is nonzero and idempotent (every element is a square of an element
of `J`), so by Nakayama it has no maximal submodule (Shores–Wiegand, Example 4.4: the maximal
ideals of the `Dᵢ` are idempotent). -/
@[dart_ring_property]
theorem not_P_176_left_R_144 (prm : R_144.Param) : ¬ P_176.left (R_144 prm) :=
  SqDomain.not_P_176_left_of_le_mul_self R_144_jac_ne_bot R_144_jac_le_mul_self
    R_144_jac_le_jacobson

end

end DartLean
