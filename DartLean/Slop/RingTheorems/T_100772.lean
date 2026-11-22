module

public import DartLean.Slop.Regular.AbelianLiftRadHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100772` — Abelian ∧ CS ∧ I₀ ⟹ lift/rad

**Proof.**  This project's own argument (no published statement of it is known); see `isLiftRad_of_abelian_of_semipotent_of_sup` in
`DartLean/Slop/Regular/AbelianLiftRadHelpers.lean`.  All idempotents are central.  Given `x` with
`x² - x ∈ J`, Zorn gives a maximal set `T` of orthogonal idempotents `t` with `t (1 - x) ∈ J`.
By left CS, `Σ R t` is essential in a summand `R e`, `e² = e`.  If `e (1 - x) ∉ J`, `I₀` gives a
nonzero idempotent `g ∈ R e (1 - x)`; each `t g` is an idempotent in `J`, hence `0`, so
`R g ⊆ R e` meets `Σ R t` trivially, contradicting essentiality.  If `x (1 - e) ∉ J`, `I₀` gives a
nonzero idempotent `h ∈ R x (1 - e)` orthogonal to `T` with `h (1 - x) ∈ J`, contradicting
maximality.  So `x - e = x (1 - e) - (1 - x) e ∈ J`.

**Statement vs entry.**  As the entry.  The proof only uses that the Boolean algebra of (central)
idempotents has suprema of orthogonal sets in the sense of `sup_of_leftCS`; Baer supplies the same
(T_100773).
-/

variable {R : Type u} [Ring R]

/-- **T_100772** (matching `T_100772/LOG.yaml`, `0:40 ∧ 2:110 ∧ 0:48 ⟹ 0:26`): *Abelian ∧ left CS ∧
`I₀` ⟹ idempotents lift modulo `J(R)`.* -/
@[dart_ring_theorem]
theorem T_100772 : P_40 R ∧ P_110.left R ∧ P_48 R → P_26 R := by
  rintro ⟨h40, h110, h48⟩
  exact isLiftRad_of_abelian_of_semipotent_of_sup h40 h48 fun T _ _ => sup_of_leftCS h110 T

/-- Mirror of **T_100772** (`0:40 ∧ 3:110 ∧ 0:48 ⟹ 0:26`). -/
theorem T_100772_right : P_40 R ∧ P_110.right R ∧ P_48 R → P_26 R := by
  rintro ⟨h40, h110, h48⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_26).mpr <| T_100772 (R := Rᵐᵒᵖ)
    ⟨(SymmetricRingProperty.symmetric_iff' R P_40).mp h40, h110,
      (SymmetricRingProperty.symmetric_iff' R P_48).mp h48⟩

end DartLean
