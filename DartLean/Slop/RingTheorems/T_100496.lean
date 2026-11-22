module

public import DartLean.Slop.Valuation.DVRRefutations
public import DartLean.Slop.RingProperties.P_92.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100496` — a continuous ring (on either side) is not a DVR

**Citation:** see `T_100496/CITE.yaml` (C2 rings: regular elements are units).

Proof: only condition (C2) is used.  For a uniformizer `ϖ`, `r ↦ r ϖ` is an isomorphism
`R ≅ R ϖ`, and `R` is a summand of itself, so (C2) makes `R ϖ` a summand: `1 = u + v` with
`u ∈ R ϖ`, `v` in a complement.  Then `ϖ v = ϖ - ϖ u ∈ R ϖ ∩ complement = 0`, so `v = 0` and
`1 ∈ R ϖ`, making `ϖ` a unit.

**Strengthening.** DaRT's row has continuous on both sides (side `1`); one side suffices (side
`4`), and only (C2) is used (not the CS condition). -/

variable {R : Type u} [Ring R]

/-- **T_100496** (DaRT side codes `4 ⟹ ¬0`): a left or right continuous ring is not a DVR. -/
@[dart_ring_theorem]
theorem T_100496 : P_92.left R ∨ P_92.right R → ¬ P_160 R := by
  intro h h160
  obtain ⟨hc, hdom, ϖ, hϖ0, hϖu, -⟩ := DVRRef.of_P_160 h160
  have hl : P_92.left R := h.elim id (RingProperty.left_iff_right_of_isMulCommutative hc).mpr
  obtain ⟨-, hC2⟩ := hl
  let f : R →ₗ[R] R := LinearMap.toSpanSingleton R R ϖ
  have hf : Function.Injective f := fun a b hab => by
    have : (a - b) * ϖ = 0 := by
      have h' : a * ϖ = b * ϖ := hab
      rw [sub_mul, h', sub_self]
    exact sub_eq_zero.mp ((hdom _ _ this).resolve_right hϖ0)
  let e1 : R ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf
  let e2 : LinearMap.range f ≃ₗ[R] (R ∙ ϖ) :=
    LinearEquiv.ofEq _ _ (LinearMap.span_singleton_eq_range R R ϖ).symm
  let e3 : (⊤ : Submodule R R) ≃ₗ[R] R := LinearEquiv.ofTop ⊤ rfl
  obtain ⟨I', hI'⟩ := hC2 (R ∙ ϖ) ⊤ ⟨⊥, isCompl_top_bot⟩
    ⟨(e1.trans e2).symm.trans e3.symm⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hI'.sup_eq_top ▸ Submodule.mem_top :
    (1 : R) ∈ (R ∙ ϖ) ⊔ I')
  have hϖspan : ϖ ∈ (R ∙ ϖ) := Submodule.mem_span_singleton_self ϖ
  have hϖv : ϖ * v = 0 := by
    have h1 : ϖ * v ∈ (R ∙ ϖ) := by
      have : ϖ * v = ϖ - ϖ * u := by
        rw [eq_sub_iff_add_eq, add_comm, ← mul_add, huv, mul_one]
      rw [this]
      exact sub_mem hϖspan ((R ∙ ϖ).smul_mem ϖ hu)
    have h2 : ϖ * v ∈ I' := I'.smul_mem ϖ hv
    have := hI'.inf_eq_bot ▸ Submodule.mem_inf.mpr ⟨h1, h2⟩
    exact (Submodule.mem_bot R).mp this
  have hv0 : v = 0 := (hdom _ _ hϖv).resolve_left hϖ0
  rw [hv0, add_zero] at huv
  obtain ⟨c, hcu⟩ := Submodule.mem_span_singleton.mp hu
  exact hϖu (DVRRef.isUnit_of_mul_eq_one' hc (by rw [← huv, ← hcu, smul_eq_mul]))

end DartLean
