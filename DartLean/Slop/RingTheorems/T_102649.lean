module

public import DartLean.Slop.Socle.TopSimpleSocleFG
public import DartLean.Slop.Annihilators.McCoyKaschQuasiDuo
public import DartLean.Slop.Radicals.TopSimpleRefutations
public import DartLean.Slop.Regular.StablyFiniteLifting
public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.RingProperties.P_23.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_102649` — top simple, nonzero left socle, right McCoy ⟹ local

**Statement.** *"ring is top simple AND ring is nonzero socle on the left AND ring is McCoy on
the right ===> ring is local"* (`T_102649/LOG.yaml`).  No published source is known; the proof
is this project's own.

**Proof.**  As `Ring.socle R ≠ ⊥` is semisimple, it contains a minimal left ideal `W`; pick
`0 ≠ u ∈ W`.  The kernel `P` of the surjection `R → W`, `x ↦ x • u`, is a maximal left ideal
(`W` simple) and `P u = 0`.  A right McCoy ring has every maximal left ideal with nonzero right
annihilator two-sided (`McCoyKaschQD.mul_mem_of_P_156_right`), so `P` is two-sided.  Hence
`R ⧸ P` is a division ring (`isDivisionRing_quotient_of_isMaximal`), and top simplicity
(`P_29`) forces `R` local (`TopSimple.isLocalRing_of_divisionRing_quotient_of_P_29`).
-/

variable {R : Type u} [Ring R]

/-- **T_102649** (side codes `0:29 ∧ 2:100 ∧ 3:156 ⟹ 0:23`): *top simple ∧ nonzero left socle ∧
right McCoy ⟹ local*. -/
@[dart_ring_theorem]
theorem T_102649 : P_29 R ∧ P_100.left R ∧ P_156.right R → P_23 R := by
  rintro ⟨h29, h100, h156⟩
  obtain ⟨W, _, hWsimple, -, -, -, -⟩ := TopSimpleSocleFG.exists_simple_compl h100
  have hWne : W ≠ ⊥ := (isSimpleModule_iff_isAtom.mp hWsimple).1
  obtain ⟨u, huW, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  let uW : W := ⟨u, huW⟩
  have huW0 : uW ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
  let φ : R →ₗ[R] W := LinearMap.toSpanSingleton R W uW
  have hsurj : Function.Surjective φ := IsSimpleModule.toSpanSingleton_surjective R huW0
  let P : Ideal R := LinearMap.ker φ
  have hPmax : P.IsMaximal :=
    Ideal.isMaximal_def.mpr (LinearMap.isCoatom_ker_of_surjective hsurj)
  have hPu : ∀ n ∈ P, n * u = 0 := by
    intro n hn
    have h0 : n • uW = 0 := by simpa [P, φ] using hn
    simpa using congrArg Subtype.val h0
  have hPtwo : P.IsTwoSided := ⟨fun {a} b ha =>
    McCoyKaschQD.mul_mem_of_P_156_right h156 hPmax hu0 hPu a ha b⟩
  have hdiv : IsDivisionRing (R ⧸ P) :=
    @isDivisionRing_quotient_of_isMaximal R _ P hPtwo hPmax
  let := hdiv.toDivisionRing
  exact TopSimple.isLocalRing_of_divisionRing_quotient_of_P_29 (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective h29

/-- Mirror of **T_102649** (side codes `0:29 ∧ 3:100 ∧ 2:156 ⟹ 0:23`). -/
theorem T_102649_mirror : P_29 R ∧ P_100.right R ∧ P_156.left R → P_23 R := by
  rintro ⟨h29, h100, h156⟩
  have h156' : P_156.right Rᵐᵒᵖ := P_156.well_defined (RingEquiv.opOp R) h156
  have h' : P_23 Rᵐᵒᵖ :=
    T_102649 (R := Rᵐᵒᵖ) ⟨P_29.symmetric h29, h100, h156'⟩
  exact (P_23.symmetric_iff' R).mpr h'

end DartLean
