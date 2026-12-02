module

public import DartLean.Slop.Valuation.NormalGoldmanGlobal
public import DartLean.Slop.RingTheorems.T_100
public import DartLean.Slop.RingTheorems.T_100559
public import DartLean.Slop.RingTheorems.T_100577
public import DartLean.Slop.RingProperties.P_169.Def
public import DartLean.Slop.Valuation.FGCSemilocal
public import DartLean.Slop.RingProperties.P_145.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101193` — almost maximal ∧ normal ∧ Goldman domain ⟹ FGC ∧ semilocal

**Strengthening.**  The rule was found as "⟹ arithmetical (`P_159`)".  The proof gives more: `R` is
semilocal, hence (semilocal ⟹ top regular, `T_100`; top regular + distributive, `T_100559`) Bézout, hence (Bézout + almost maximal,
`T_100577`, Brandal) FGC.  FGC implies arithmetical in the rule base, so `P_168 ∧ P_24` subsumes the
original conclusion.

**Proof.**  Let `v ≠ 0` be a Goldman element: every nonzero `q` divides a power of `v`.
1. *Semilocal* (`NormalGoldman.finite_setOf_isMaximal`): every nonzero maximal ideal contains `v`,
   and `R ⧸ vR` is linearly compact, so has finitely many maximal ideals.
2. *Each `R_M` is a valuation ring* (`NormalGoldman.valuationRing_localization`): `R_M` is an
   integrally closed local domain, Goldman with the same `v`, and `R_M ⧸ vR_M` is linearly compact
   (Brandal 2.9, `isLinearlyCompact_localization_quotient`), hence of finite Goldie dimension
   (`NormalGoldman.hasFiniteUniformDimension_of_isLinearlyCompact`).  Then
   `NormalGoldman.valuationRing_of_hasFiniteUniformDimension` applies: if `z, z⁻¹ ∉ R_M`, the elements
   `1/(1 - λz)` for units `λ` with distinct residues (over `R_M[X]/(f)` with `f̄` irreducible of
   large degree when the residue field is finite) give arbitrarily many independent nonzero cyclic
   submodules of `(R_M ⧸ vR_M)ᵈ` by `NormalGoldman.exists_eq_one_sub_mul_mul_of_colon`, contradicting
   `n ≤ d · udim`.
3. Hence the ideal lattice is distributive (Jensen), and with 1. `R` is Bézout and FGC.

**Hypotheses are needed.**  Dropping Goldman: `k⟦x, y⟧`; dropping normal: `k⟦t², t³⟧`; dropping
almost maximal: `k + x·k(y)⟦x⟧` (`k` algebraically closed in `k(y)`).

**Citation.**  None: DaRT's publication list and the held literature (Zelinsky 1953, Brandal 1973 /
LNM 723, Matlis, Gilmer) were searched; step 2 in this form (no dimension or countability
hypothesis) was not found, so the row carries no citation.
-/

/-- *An integrally closed almost maximal Goldman domain is FGC and semilocal* (in particular
arithmetical, i.e. Prüfer); semilocality alone holds for every almost
maximal Goldman domain. -/
theorem T_101193_semilocal {R : Type u} [Ring R] :
    P_169 R ∧ P_127 R ∧ P_145 R → P_168 R ∧ P_24 R := by
  rintro ⟨h169, h127, h145⟩
  have h174 : P_174 R := h169.2.2
  obtain ⟨hc, hdom, h174c⟩ := h169
  obtain ⟨_, h174'⟩ := h174c
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hq : ∀ I : Ideal R, I ≠ ⊥ → IsLinearlyCompact (R ⧸ I) (R ⧸ I) := fun I hI =>
    (p170_left_iff_isLinearlyCompact (R ⧸ I)).mp (h174' I hI).2
  obtain ⟨_, _, hic⟩ := h127
  obtain ⟨_, _, v, hv, hloc⟩ := h145
  have hdvd := NormalGoldman.dvd_pow_of_isLocalization_away hloc
  have h24 : P_24 R := P_24_of_finite_maximal (NormalGoldman.finite_setOf_isMaximal hq hv hdvd)
  have h104 : P_104.left R := NormalGoldman.distrib_of_almostMaximal_goldman hq hv hdvd
  exact ⟨T_100577 ⟨T_100559_left ⟨h104, T_100 h24⟩, h174⟩, h24⟩

/-- **T_101193** (`0:169 ∧ 0:127 ∧ 0:145 ⟹ 0:168`): an integrally closed almost maximal Goldman
domain is FGC. -/
@[dart_ring_theorem]
theorem T_101193 {R : Type u} [Ring R] : P_169 R ∧ P_127 R ∧ P_145 R → P_168 R := fun h =>
  (T_101193_semilocal h).1

end DartLean
