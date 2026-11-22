module

public import DartLean.Slop.QuasiFrobenius.CogeneratorFiniteSimple

@[expose] public section

universe u

namespace DartLean

/-! # `T_100181` — right PF ⟺ right CS right cogenerator

**Citation** (`T_100181/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Corollary 7.33, p. 182: *"R is a right PF ring if and only if
R_R is a cogenerator that is a right CS ring."*

**Statement vs. citation.**  `T_100181_iff` is Corollary 7.33 (`PROP_000078` right ⟺
`PROP_000102` right ∧ `PROP_000110` right). The tagged `T_100181` (`T_100181/LOG.yaml`) is
N–Y Theorem 1.56 `(6) ⟹ (1)` in its finitely cogenerated form: *a right cogenerator, right
finitely cogenerated ring is right PF* (`PROP_000102` right ∧ `PROP_000103` right ⟹ `PROP_000078`
right). With DaRT's other rules it gives `T_100181_iff`.

**Proof** (`DartLean/Slop/QuasiFrobenius/CogeneratorFiniteSimple.lean`, left-handed, applied to `Rᵐᵒᵖ`).
(⟹) PF ⟹ self-injective + Kasch ⟹ cogenerator; self-injective ⟹ CS.
(⟸) cogenerator ⟹ Kasch; CS + Kasch ⟹ finitely many simple classes (Gómez Pardo–Guil Asensio,
N–Y Lemma 7.28, `CSKasch.finite_simpleClass`); and a cogenerator ring with finitely many simple
classes is self-injective: the Faith–Walker argument of `CogeneratorSemilocal.lean` goes through
with semilocality replaced by "finitely many cores of maximal left ideals", which holds because
isomorphic simples have equal annihilators. No projective covers or Theorem B.21 are needed. -/

variable (R : Type u) [Ring R]

/-- **T_100181** (N–Y Cor 7.33): `R` is right PF iff `R_R` is a CS cogenerator. -/
theorem T_100181_iff : P_78.right R ↔ P_102.{u}.right R ∧ P_110.right R :=
  CogenFinite.p78_left_iff_p102_and_p110 (R := Rᵐᵒᵖ)

/-- **T_100181, generalized** (N–Y Thm 1.56 `(6) ⟹ (1)`): a right cogenerator, right finitely
cogenerated ring is right PF. -/
@[dart_ring_theorem]
theorem T_100181 : P_102.{u}.right R ∧ P_103.right R → P_78.right R :=
  fun h => CogenFinite.p78_left_of_p102_of_p103 (R := Rᵐᵒᵖ) h.1 h.2

end DartLean
