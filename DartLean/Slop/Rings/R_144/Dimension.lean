module

public import Mathlib.RingTheory.Localization.Cardinality
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.CountablyGeneratedIdealsGlobalDim
public import DartLean.Slop.RingTheorems.T_100034
public import DartLean.Slop.RingTheorems.T_267
public import DartLean.Slop.RingTheorems.T_462
public import DartLean.Slop.RingTheorems.T_591
public import DartLean.Slop.Rings.R_144.Properties
public import DartLean.Slop.Modules.CountablyGeneratedModule

@[expose] public section

/-!
# `RING_000144`: left global dimension `2`

* **Every ideal is countably generated** (`R_144_countablyGeneratedSubmodules`): an element
  `a ≠ 0` of `R_144 = D₁ ∩ D₂` divides every `b` with `ord₁ a ≤ ord₁ b` and `ord₂ a ≤ ord₂ b`
  (`dvd_of_ord_le`), and the pair of orders lies in the countable set `ℚ × ℚ`.  So choosing one
  element of an ideal `I` for each pair of orders that occurs in `I` gives a countable generating
  set.
* **`w.gl.dim R_144 ≤ 1`**: a Bézout domain is semihereditary (`T_462`, `T_591`, `T_100034`).
* **Upper bound**: C. U. Jensen, *On homological dimensions of rings with countably generated
  ideals*, Math. Scand. **18** (1966) 97–105, Theorem 1
  (`CountablyGeneratedIdeals.globalDimension_le_two_of_weakGlobalDim_le_one`).
* **Lower bound**: if every ideal were projective, `R_144` would be a Dedekind domain
  (`isDedekindDomain_of_projective`), hence Noetherian, contradicting
  `R_144_not_isNoetherianRing`.
-/

namespace DartLean

section

variable {prm : R_144.Param}

/-- **Every ideal of `R_144` is countably generated.** -/
theorem R_144_countablyGeneratedSubmodules : CountablyGeneratedSubmodules (R_144 prm) (R_144 prm) :=
    by
  classical
  intro I
  let T : Set (ℚ × ℚ) := {q | ∃ a ∈ I, a ≠ 0 ∧ (ord1 a, ord2 a) = q}
  choose g hgI hg0 hgq using fun q : T ↦ q.property
  refine ⟨Set.range g, Set.countable_range g, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    exact hgI q
  · intro a ha
    rcases eq_or_ne a 0 with rfl | ha0
    · exact zero_mem _
    set q : T := ⟨(ord1 a, ord2 a), a, ha, ha0, rfl⟩
    have hq := hgq q
    simp only [q, Prod.mk.injEq] at hq
    obtain ⟨c, hc⟩ := dvd_of_ord_le (hg0 q) hq.1.le hq.2.le
    rw [hc, mul_comm]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨q, rfl⟩)

/-- `R_144` is semihereditary: a Bézout domain. -/
theorem R_144_isLeftSemihereditaryRing : IsLeftSemihereditaryRing (R_144 prm) :=
  T_591 ⟨(T_462 (R := R_144 prm)).mpr (by dsimp [P_8]; infer_instance) |>.1, P_67_left_R_144 prm⟩

theorem R_144_weakGlobalDim_le_one : weakGlobalDim (R_144 prm) ≤ 1 :=
  weakGlobalDim_le_one_of_isLeftSemihereditaryRing (R_144 prm) R_144_isLeftSemihereditaryRing

/-- `R_144` is not hereditary: it would be a Dedekind domain, hence Noetherian. -/
theorem R_144_exists_not_projective : ∃ I : Ideal (R_144 prm), ¬ Module.Projective (R_144 prm) I :=
    by
  by_contra h
  push Not at h
  exact R_144_not_isNoetherianRing (T_267Aux.isDedekindDomain_of_projective h).toIsNoetherian

end

section

open Cardinal

variable {prm : R_144.Param}

/-- `#ℂ((ℚ)) = 𝔠`: Hahn series embed in `ℚ → ℂ` and contain the constants `ℂ`. -/
theorem F144_card_eq : #F144 = 𝔠 := by
  refine le_antisymm ?_ ?_
  · refine (mk_le_of_injective (HahnSeries.coeff_injective (Γ := ℚ) (R := ℂ))).trans ?_
    rw [mk_arrow, Cardinal.mk_complex, Cardinal.mkRat, lift_id, lift_aleph0,
      continuum_power_aleph0]
  · rw [← Cardinal.mk_complex]
    exact mk_le_of_injective (HahnSeries.C_injective (Γ := ℚ) (R := ℂ))

/-- **`RING_000144` has cardinality `𝔠`** (`DIM_000003`): its fraction field is `F144 = ℂ((ℚ))`
(`R_144_isFractionRing`), which has cardinality `𝔠`. -/
@[dart_ring_fact]
theorem R_144_card_eq : Cardinal.mk (R_144 prm) = Cardinal.continuum := by
  let _ : Algebra (R_144 prm) F144 := (incl144 prm).toAlgebra
  have := R_144_isFractionRing (prm := prm)
  rw [← F144_card_eq, IsFractionRing.cardinalMk (R := R_144 prm) F144]

section
/-- **`RING_000144` has (left) global dimension `2`** (`DIM_000004`). -/
@[dart_ring_fact]
theorem R_144_globalDimension_eq : globalDimension.{0} (R_144 prm) = 2 := by
  obtain ⟨I, hI⟩ := R_144_exists_not_projective
  exact le_antisymm
    (CountablyGeneratedIdeals.globalDimension_le_two_of_weakGlobalDim_le_one
      R_144_countablyGeneratedSubmodules R_144_weakGlobalDim_le_one)
    (two_le_globalDimension_of_not_projective_ideal (R_144 prm) hI)
end

section
open HahnSeries
/-- **`ringKrullDim R_144 = 1`.** -/
@[dart_ring_fact]
theorem R_144_krullDim_eq : ringClassicalKrullDim (R_144 prm) = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine eq_of_le_of_not_lt ?_ fun h' ↦ R_144_not_isField (prm := prm) ?_
  · rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
    infer_instance
  · have h'' : ringKrullDim (R_144 prm) ≤ 0 := Order.le_of_lt_succ h'
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h''
    exact Ring.KrullDimLE.isField_of_isDomain
end
end

end DartLean
