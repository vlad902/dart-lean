module

public import DartLean.Slop.Duo.DuoINPerfect

@[expose] public section

universe u

namespace DartLean

/-! # `T_101080` — left perfect ∧ left duo ∧ right IN ⟹ quasi-Frobenius

**Proof** (this project's own; no source is known; compare Camillo–Nicholson–Yousif, *Ikeda–Nakayama rings*, J. Algebra 226 (2000), whose
Theorem 13 needs IN on *both* sides).
0. *Reduction to local* (`DuoIN.P_19_of_perfect`): a left perfect ring is semiperfect, and left duo
   makes every idempotent central, so `R ≅ ∏ eᵢReᵢ` with local corners; left duo, left perfect and
   right IN pass to central corners, and QF is closed under finite products.
1. *Socle*: left T-nilpotence of `J` gives `s ≠ 0` with `s J = 0` (`DuoIN.exists_kasch_of_tnil`).
2. *Right dual and duo* (`T_101079`, Camillo–Nicholson–Yousif Lemma 9): `r(l(T)) = T` for right
   ideals, and `R` is duo.
3. *`J / J²` is finite-dimensional* (`DuoIN.Setting.finite_U`): with `M = l(J²)` and `S = l(J)`,
   `θ : M/S → Hom(J/J², S)`, `θ(a)(x̄) = a x`, is onto (`DuoIN.exists_mem_M_mul_ne_zero` and
   right IN on `xR + J²`, `ker φ`); every hyperplane of `M/S` is `M ∩ r(w)` (right duality);
   Erdős–Kaplansky and Cantor then forbid `dim J/J² = ∞`.
4. *`J` finitely generated and nilpotent* (`DuoIN.Setting.isArtinianRing`): `J = ∑ R uᵢ + J²`
   gives `J = ∑ R uᵢ` (Nakayama via T-nilpotence), monomials in the `uᵢ` span `Jⁿ` (duo), and
   König's lemma on nonzero monomials contradicts T-nilpotence unless some `Jᴺ = 0`.  So `R` is
   semiprimary with f.g. radical, hence left Noetherian and left Artinian (Hopkins–Levitzki).
5. *QF* (`DuoIN.P_19_of_isArtinianRing`): the base chain `T_158`, `T_157`, `T_100586`, `T_100823`,
   `T_7`, `T_100155`.
-/

variable {R : Type u} [Ring R]

/-- **T_101080** (matching `T_101080/LOG.yaml`, side codes `2:84 ∧ 3:106 ∧ 2:82 ⟹ 0:19`):
*a left perfect, left duo, right IN ring is quasi-Frobenius.* -/
@[dart_ring_theorem]
theorem T_101080 : P_84.left R ∧ P_106.right R ∧ P_82.left R → P_19 R :=
  fun ⟨h84, h106, h82⟩ => DuoIN.P_19_of_perfect h84 h106 h82

/-- **T_101080, mirror** (`3:84 ∧ 2:106 ∧ 3:82 ⟹ 0:19`), applied to `Rᵐᵒᵖ`. -/
theorem T_101080_mirror : P_84.right R ∧ P_106.left R ∧ P_82.right R → P_19 R :=
  fun ⟨h84, h106, h82⟩ => (SymmetricRingProperty.symmetric_iff R P_19).mpr
    (T_101080 (R := Rᵐᵒᵖ) ⟨h84, (RingProperty.left_iff_right_op (P := P_106) R).mp h106, h82⟩)

end DartLean
