module

public import DartLean.Slop.Rings.R_141.Properties
public import DartLean.Slop.Dimension.GlobalDimReduced
public import DartLean.Slop.Dimension.CountablyGeneratedIdealsGlobalDim
public import DartLean.Slop.RingTheorems.T_502
public import DartLean.Slop.RingTheorems.T_507
import DartLean.Slop.Dimension.BooleanIdempotentsGlobalDim

@[expose] public section

namespace DartLean

universe u

/-- **`#R_141 = #k ⊔ ℵ₀`** (DART `DIM_000003`), as a function of the coefficient field `k`
(DaRT's free parameter): `R_141 prm` sits between `k[G⁺]` and `k[G⁺] × T`, and
`#k[G⁺] = #k ⊔ ℵ₀` since `G⁺` is countably infinite.  For countable `k` (e.g. `ℚ`) this is
`ℵ₀`. -/
@[dart_ring_fact]
theorem R_141_card_eq (prm : R_141.Param.{u}) :
    Cardinal.mk (R_141 prm) = Cardinal.mk prm.k ⊔ Cardinal.aleph0 :=
  (mk_localization_141 prm.k).trans (mk_A_141 prm.k)

/-- `R_141` is not a Dedekind domain: a Dedekind domain is Noetherian of dimension `≤ 1`, hence
`h`-local (`T_507`, `T_502`), and `R_141` is not `h`-local. -/
@[dart_ring_property]
theorem not_P_111_R_141 (prm : R_141.Param.{u}) : ¬ P_111 (R_141 prm) := by
  intro h
  have : IsDedekindDomain (R_141 prm) := h.2
  have hd : ringKrullDim (R_141 prm) ≤ 1 := Ring.krullDimLE_iff.mp inferInstance
  exact not_P_166_R_141 prm (T_502 (T_507_of_ringKrullDim_le_one inferInstance inferInstance hd))

/-- Every ideal of `R_141` is countably generated, whatever the field `k`: it is spanned by the
monomials `X^s` it contains (every nonzero element is a unit times some `X^s`,
`R_141.exists_eq_unit_mul_mo`), and there are only countably many exponents `s ∈ G⁺`. -/
theorem R_141_countablyGeneratedSubmodules (prm : R_141.Param.{u}) :
    CountablyGeneratedSubmodules (R_141 prm) (R_141 prm) := by
  intro I
  have := countable_Pos_141
  refine ⟨(fun s => R_141.mo prm.k s) '' {s | R_141.mo prm.k s ∈ I}, (Set.to_countable _).image _,
    le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact hs
  · intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact zero_mem _
    obtain ⟨s, v, hv, rfl⟩ := R_141.exists_eq_unit_mul_mo (𝕜 := prm.k) hx0
    have hs : R_141.mo prm.k s ∈ I := by
      have : R_141.mo prm.k s = (↑hv.unit⁻¹ : Localization (T141sub prm.k)) * (v * R_141.mo prm.k s) := by
        rw [← mul_assoc, hv.val_inv_mul, one_mul]
      rw [this]
      exact I.smul_mem _ hx
    exact Submodule.smul_mem _ v (Submodule.subset_span ⟨s, hs, rfl⟩)

/-- DART `DIM_000004` (left) for `RING_000141`: **`2`**, for every coefficient field `k`.  Every
ideal is countably generated and `w.gl.dim = 1` (Bézout domain), so `gl.dim ≤ 2` (Jensen,
*On homological dimensions of rings with countably generated ideals*, Math. Scand. **18** (1966)
97–105, Theorem 1); `R_141` is not Dedekind, hence not hereditary, so `gl.dim ≥ 2`. -/
@[dart_ring_fact]
theorem R_141_globalDimension_eq (prm : R_141.Param.{u}) :
    globalDimension.{u} (R_141 prm) = 2 :=
  le_antisymm
    (CountablyGeneratedIdeals.globalDimension_le_two_of_weakGlobalDim_le_one
      (R_141_countablyGeneratedSubmodules prm) (weakGlobalDim_le_one_of_isBezout _))
    (two_le_globalDimension_of_not_P_70_left (not_P_70_left_of_not_P_111 (not_P_111_R_141 prm)))

end DartLean
