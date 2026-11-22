module

public import DartLean.Slop.CSContinuous.QuasiContinuousNonsingularSplit
public import DartLean.Slop.Injectivity.UtumiSelfInjective
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.RingProperties.P_40.Def
public import DartLean.RingProperties.P_80.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101247` — directly irreducible, right nonsingular, right quasi-continuous, not abelian ⟹
right self-injective and von Neumann regular

**Citation** (`T_101247/CITE.yaml`): V. K. Goel and S. K. Jain, *π-injective modules and rings
whose cyclics are π-injective*, Comm. Algebra **6** (1978) 59–73, **Theorem 1.15**, p. 65: a right
nonsingular self π-injective (= right quasi-continuous) ring is `A ⊕ B` with `A` regular and right
self-injective and `B` strongly regular.  Direct irreducibility leaves one summand, and `B` strongly
regular would make `R` abelian, so `R = A`.  The Lean proof below takes a different route.

**Proof** (formalized as the mirror `T_101247_left`).  The splitting theorem
(`QCNonsingular.exists_isQCSplit`, Goodearl *VNRR* 13.14–13.17 + Goel–Jain via
Birkenmeier–Park–Rizvi 2013 Thm 2.1.25) gives a central idempotent `h` with `hR` abelian and
`(1 - h)R` regular.  Direct irreducibility forces `h = 0` or `h = 1`; `h = 1` would make `R`
abelian, so `h = 0` and `R` is von Neumann regular.  A regular quasi-continuous (so CS) ring whose
only central idempotents are `0`, `1`, and which is not abelian, has no nonzero abelian central
idempotent, so it is self-injective on that side (Goodearl *VNRR* Cor 13.18, here
`injective_of_isCSRing_of_no_abelian_central`, proved without the maximal quotient ring).

Two-sided self-injectivity does not follow: `End_k(V)` for infinite-dimensional `V` satisfies all
hypotheses but is self-injective on one side only. -/

variable {R : Type u} [Ring R]

/-- **T_101247, left mirror**. -/
theorem T_101247_left :
    P_38 R ∧ P_109.left R ∧ P_73.left R ∧ ¬ P_40 R → P_80.left R ∧ P_14 R := by
  rintro ⟨hdi, hqc, hns, hnab⟩
  obtain ⟨h, hi, hc, hab, hreg⟩ :=
    QCNonsingular.exists_isQCSplit (QuasiContIC.isQC_of_P_109 hqc) hns
  -- an abelian central idempotent `v` is `0`
  have hno : ∀ v : R, IsIdempotentElem v → v ∈ Set.center R → IsAbelianAt v → v = 0 := by
    intro v hv hvc hvab
    rcases hdi v hv (fun x => ((Semigroup.mem_center_iff.mp hvc) x).symm) with h0 | h1
    · exact h0
    · subst h1
      exact absurd (fun e he x => ((Semigroup.mem_center_iff.mp
        (hvab e he (mul_one e))) x).symm) hnab
  have h0 : h = 0 := hno h hi hc hab
  have hR : IsVonNeumannRegular R := fun x => hreg x (by rw [h0, sub_zero, mul_one])
  exact ⟨injective_of_isCSRing_of_no_abelian_central hR hqc.1 hns
    (isSemiprime_of_isVonNeumannRegular hR) hno, hR⟩

/-- **T_101247, as stated in DaRT**: directly irreducible ∧ right nonsingular ∧ right
quasi-continuous ∧ not abelian ⟹ right self-injective ∧ von Neumann regular. -/
@[dart_ring_theorem]
theorem T_101247 :
    P_38 R ∧ P_109.right R ∧ P_73.right R ∧ ¬ P_40 R → P_80.right R ∧ P_14 R := by
  rintro ⟨hdi, hqc, hns, hnab⟩
  obtain ⟨h80, h14⟩ := T_101247_left (R := Rᵐᵒᵖ)
    ⟨(SymmetricRingProperty.symmetric_iff R P_38).mp hdi, hqc, hns,
      fun h => hnab ((SymmetricRingProperty.symmetric_iff R P_40).mpr h)⟩
  exact ⟨h80, (SymmetricRingProperty.symmetric_iff R P_14).mpr h14⟩

end DartLean
