module

public import DartLean.Slop.FPF.FPFQuotientDenoms
public import DartLean.Slop.RingProperties.P_75.Meta
public import DartLean.Slop.RingTheorems.T_379
public import TauCeti.RingTheory.Idempotents.Corner.Basic

@[expose] public section

universe u

namespace DartLean

open MulOpposite

/-! # `T_100714` — von Neumann regular ∧ left FPF ⟹ left and right V ring

**Citation** (`T_100714/CITE.yaml`): C. Faith and S. Page, *FPF Ring Theory: Faithful Modules and
Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge University Press (1984), Theorem 3.14A
and Corollary 3.11F (Page: a regular ring is FPF iff it is self-injective of bounded index, iff it
is Morita equivalent to a strongly regular self-injective ring), together with the classical
"strongly regular ⟹ V ring" (DaRT `LOG_000379`) and Morita invariance of the V-ring property.

**Proof.**  `R` is regular and left FPF.
1. `R` is left self-injective (Faith–Page 3.13C, `FPFQuot.P_80_left_of_P_14_of_P_79_left'`).
2. `R` has a full abelian idempotent `G` (`R G R = R`, Faith–Page 3.11C/3.11F,
   `FPFRegular.exists_full_abelianIdem`), and the corner `C = G R G` is strongly regular
   (`P_12_corner_of_isAbelianIdem`).
3. `C` and `Cᵐᵒᵖ` are strongly regular, hence left V rings (`T_379_left`).  `C` is Morita
   equivalent to `R` and `Cᵐᵒᵖ ≅ (op G) Rᵐᵒᵖ (op G)` is a full corner of `Rᵐᵒᵖ`, so both V-ring
   properties transfer (`MP_1_P_75`).

This uses the single full abelian corner instead of Goodearl's structure theorem (*Von Neumann
Regular Rings*, Thm 7.20: `R ≅ ∏ M_{nᵢ}(Sᵢ)`).

**Statement vs. entry.**  Same as the entry.  The mirror (`0:14 ∧ 3:79 ⟹ 2:75 ∧ 3:75`) is
`T_100714_right`, hence `symmetric: false`. -/

variable {R : Type u} [Ring R]

attribute [-instance] IsIdempotentElem.Corner.instAlgebra in
/-- A regular left self-injective ring with a full abelian idempotent is a left and right V
ring. -/
theorem P_75_left_right_of_full_abelianIdem (hreg : IsVonNeumannRegular R) {G : R}
    (hG : IsIdempotentElem G) (hab : IsAbelianIdem G)
    (hfull : TwoSidedIdeal.span ({G} : Set R) = ⊤) : P_75.left R ∧ P_75.right R := by
  have h12 : P_12 hG.Corner := P_12_corner_of_isAbelianIdem hreg hG hab
  refine ⟨MP_1_P_75 (IsMoritaEquivalent.symm ℤ (Corner.corner_isMoritaEquivalent hG hfull))
    (T_379_left h12), ?_⟩
  have hG' : IsIdempotentElem (op G) := by
    change op G * op G = op G
    rw [← op_mul, hG.eq]
  have hfull' := RingRelationMeta.span_op_eq_top hfull
  have hM : IsMoritaEquivalent ℤ hG'.Corner Rᵐᵒᵖ :=
    IsMoritaEquivalent.symm ℤ (Corner.corner_isMoritaEquivalent hG' hfull')
  have hCop : P_75.left (hG.Corner)ᵐᵒᵖ := T_379_left (P_12.symmetric h12)
  exact MP_1_P_75 hM (P_75.well_defined (opCornerEquiv' hG hG') hCop)

/-- **T_100714** (matching `T_100714/LOG.yaml`, side codes `0:14 ∧ 2:79 ⟹ 3:75 ∧ 2:75`):
*von Neumann regular ∧ left FPF ⟹ right and left V ring.* -/
@[dart_ring_theorem]
theorem T_100714 : P_14 R ∧ P_79.{u}.left R → P_75.right R ∧ P_75.left R := by
  rintro ⟨hreg, hfpf⟩
  have hinj : P_80.left R := FPFQuot.P_80_left_of_P_14_of_P_79_left' hreg hfpf
  obtain ⟨G, hG, hab, n, a, b, hsum⟩ := FPFRegular.exists_full_abelianIdem hfpf hreg hinj
  exact (P_75_left_right_of_full_abelianIdem hreg hG hab (span_eq_top_of_sum hsum)).symm

/-- **T_100714, mirror** (`0:14 ∧ 3:79 ⟹ 2:75 ∧ 3:75`). -/
theorem T_100714_right : P_14 R ∧ P_79.{u}.right R → P_75.left R ∧ P_75.right R := by
  rintro ⟨hreg, hfpf⟩
  obtain ⟨h1, h2⟩ := T_100714 (R := Rᵐᵒᵖ) ⟨P_14.symmetric hreg, hfpf⟩
  exact ⟨(RingProperty.left_iff_right_op R).2 h1, h2⟩

end DartLean
