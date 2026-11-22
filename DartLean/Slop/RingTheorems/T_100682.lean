module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.Annihilators.LocalQuasiDuoMcCoy

@[expose] public section

universe u

namespace DartLean

/-! # `T_100682` — top simple ∧ left quasi-duo ⟹ local

**Proof.**  Elementary; no literature source known.  Let `R ⧸ J(R)` be a simple ring and
`R` left quasi-duo.  A maximal left ideal `L` contains `J = J(R)` and is two-sided, so `R ⧸ L` is a
nonzero ring and the induced map `R ⧸ J → R ⧸ L` is injective (`R ⧸ J` is simple): `L = J`.  So
`J` is the unique maximal left ideal, and it is two-sided, hence `R` is local
(`LocalQuasiDuoMcCoy.isLocalRing_of_forall_isMaximal_eq`).  `R ⧸ J` simple forces `R` nontrivial.
-/

variable {R : Type u} [Ring R]

namespace TopSimpleQuasiDuo

/-- **T_100682, core.** If `R ⧸ J(R)` is simple and `R` is left quasi-duo, `R` is local. -/
theorem isLocalRing (h29 : P_29 R) (h96 : P_96.left R) : IsLocalRing R := by
  have h96' : ∀ I : Ideal R, I.IsMaximal → ∀ x ∈ I, ∀ r : R, x * r ∈ I := h96
  have hs : IsSimpleRing (R ⧸ Ring.jacobson R) := h29
  have : Nontrivial R := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have : Subsingleton (R ⧸ Ring.jacobson R) := Ideal.Quotient.subsingleton_iff.mpr
      (Subsingleton.elim _ _)
    exact not_subsingleton (R ⧸ Ring.jacobson R) this
  have hJ : ∀ L : Ideal R, L.IsMaximal → L = Ring.jacobson R := by
    intro L hL
    have : L.IsTwoSided := ⟨fun b ha => h96' L hL _ ha b⟩
    have : Nontrivial (R ⧸ L) := Ideal.Quotient.nontrivial_iff.mpr hL.ne_top
    have hle : Ring.jacobson R ≤ L := Ring.jacobson_le_of_isMaximal L
    refine le_antisymm (fun x hx => ?_) hle
    have hinj := (Ideal.Quotient.factor hle).injective
    have h0 : Ideal.Quotient.factor hle (Ideal.Quotient.mk (Ring.jacobson R) x) =
        Ideal.Quotient.factor hle 0 := by
      rw [Ideal.Quotient.factor_mk, map_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hinj h0)
  exact LocalQuasiDuoMcCoy.isLocalRing_of_forall_isMaximal_eq (Ring.jacobson R)
    (fun x hx r => Ideal.mul_mem_right r _ hx) hJ

end TopSimpleQuasiDuo

/-- **T_100682** (matching `T_100682/LOG.yaml`, side codes `0:29 ∧ 2:96 ⟹ 0:23`): *a top simple left
quasi-duo ring is local.* -/
@[dart_ring_theorem]
theorem T_100682 : P_29 R ∧ P_96.left R → P_23 R := fun ⟨h29, h96⟩ =>
  TopSimpleQuasiDuo.isLocalRing h29 h96

/-- **T_100682, mirror** (`0:29 ∧ 3:96 ⟹ 0:23`), applied to `Rᵐᵒᵖ`. -/
theorem T_100682_right : P_29 R ∧ P_96.right R → P_23 R := fun ⟨h29, h96⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_23).mpr
    (T_100682 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_29).mp h29, h96⟩)

end DartLean
