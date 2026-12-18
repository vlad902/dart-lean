module

public import DartLean.Slop.RingTheorems.T_101742
public import DartLean.Slop.RingTheorems.T_146

@[expose] public section

/-! # The central decomposition of semiprimitive quasi-continuous rings

The square-free and quasi-injective summands in Mohamed–Müller, *Continuous and
Discrete Modules* (1990), Theorem 2.37, become central factors in a
semiprimitive ring. The first has central idempotents and the second is
self-injective on the given side.
-/

namespace DartLean.QuasiContinuousVFinite

open QuasiContIC QCTypes

universe u

variable {R : Type u} [Ring R]

/-- A semiprimitive left quasi-continuous ring splits centrally into an Abelian
corner and a left self-injective corner. -/
theorem exists_split (hJ : P_6 R) (hqc : P_109.left R) :
    ∃ (e : R) (he : IsIdempotentElem e), e ∈ Set.center R ∧
      P_40 he.Corner ∧ P_80.left he.one_sub.Corner := by
  have hQC := isQC_of_P_109 hqc
  obtain ⟨D, P, hd⟩ := exists_decomp hQC
  obtain ⟨e, he, heD, heP⟩ := exists_isIdempotentElem_of_isCompl hd.compl
  have hc := QuasiContIC.central_of_orth hQC hJ he (heD ▸ heP ▸ hd.orth)
  refine ⟨e, he, hc, ?_, injective_corner_of_relInj he.one_sub (one_sub_mem_center hc)
    (heP ▸ hd.qi)⟩
  intro f hf x
  have hfv : IsIdempotentElem f.val := congrArg Subtype.val hf.eq
  have hfc := QuasiContIC.central_of_orth hQC hJ hfv
    (orth_span_of_sqFree_central he hc hfv (Corner.val_mul he f) (heD ▸ hd.sqFree))
  exact Subtype.ext ((Semigroup.mem_center_iff.mp hfc x.val).symm)

/-- Direct finiteness of both central factors gives direct finiteness of the ring. -/
theorem dedekindFinite_of_central_corners {e : R} (he : IsIdempotentElem e)
    (hc : e ∈ Set.center R) (h₁ : IsDedekindFiniteMonoid he.Corner)
    (h₂ : IsDedekindFiniteMonoid he.one_sub.Corner) : IsDedekindFiniteMonoid R := by
  let c₁ := PIRegularSI.cproj he hc
  let c₂ := PIRegularSI.cproj he.one_sub (one_sub_mem_center hc)
  let _ : IsDedekindFiniteMonoid he.Corner := h₁
  let _ : IsDedekindFiniteMonoid he.one_sub.Corner := h₂
  constructor
  intro a b hab
  have eq₁ : c₁ b * c₁ a = 1 :=
    mul_eq_one_comm.mp (by rw [← map_mul, hab, map_one])
  have eq₂ : c₂ b * c₂ a = 1 :=
    mul_eq_one_comm.mp (by rw [← map_mul, hab, map_one])
  have h₁' : e * (b * a) = e := congrArg Subtype.val ((map_mul c₁ b a).trans eq₁)
  have h₂' : (1 - e) * (b * a) = 1 - e := congrArg Subtype.val ((map_mul c₂ b a).trans eq₂)
  calc
    b * a = (e + (1 - e)) * (b * a) := by rw [add_sub_cancel, one_mul]
    _ = 1 := by rw [add_mul, h₁', h₂', add_sub_cancel]

end DartLean.QuasiContinuousVFinite
