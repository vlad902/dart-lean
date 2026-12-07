module

public import DartLean.RingProperties.P_65.Def
public import DartLean.Slop.RingTheorems.T_382
public import DartLean.Slop.RingTheorems.T_100437

@[expose] public section

namespace DartLean

open MulOpposite

variable {R : Type*} [Ring R]

/-! # A left PID is left PCI iff it is left V and satisfies right ACCP -/

private def principalRight (f : R) : {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} :=
  ⟨Ideal.span {op f}, op f, rfl⟩

private theorem principalRight_mul_lt [IsDomain R] {a b : R} (ha : a ≠ 0)
    (hb : ¬ IsUnit b) : principalRight (a * b) < principalRight a := by
  change Ideal.span {op (a * b)} < Ideal.span {op a}
  refine lt_of_le_not_ge ?_ ?_
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mem_span_singleton'.mpr ⟨op b, by rw [← op_mul]⟩))
  · intro h
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.subset_span rfl))
    have heq : a * (b * t.unop) = a * 1 := by
      simpa only [unop_mul, unop_op, mul_assoc, mul_one] using congrArg unop ht
    exact hb (isUnit_iff_exists_inv.mpr ⟨t.unop, mul_left_cancel₀ ha heq⟩)

private theorem quotient_decomposition_of_injective [IsDomain R] {b : R}
    (hI : Module.Injective R (R ⧸ Ideal.span {b})) {g : R} (hg : g ≠ 0) (m : R) :
    ∃ u v : R, m = u * b + g * v := by
  let I : Ideal R := Ideal.span {b}
  have : Module.Injective R (R ⧸ Ideal.span {b}) := hI
  obtain ⟨q, hq⟩ := Module.Injective.exists_smul_eq (n := g)
    (fun r hr => (mul_eq_zero.mp hr).resolve_right hg) (I.mkQ m)
  obtain ⟨v, rfl⟩ := I.mkQ_surjective q
  have hmem : m - g * v ∈ I := by
    apply (Submodule.Quotient.eq I).mp
    exact hq.symm
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hmem
  exact ⟨u, v, by rw [hu]; exact (sub_add_cancel m (g * v)).symm⟩

/-- Use a maximal left ideal containing `Rf` to remove a right factor of `f`.
Right ACCP allows induction on the principal right ideals of the remaining factors. -/
private theorem quotient_decomposition [IsDomain R] [IsPrincipalIdealRing R]
    (hV : P_75.left R) (hACC : P_88.right R) {f : R} (hf : f ≠ 0) :
    ∀ g : R, g ≠ 0 → ∀ m : R, ∃ u v : R, m = u * f + g * v := by
  let : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} := hACC
  suffices h : ∀ I : {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}, ∀ f : R, principalRight f = I →
      f ≠ 0 → ∀ g : R, g ≠ 0 → ∀ m : R, ∃ u v : R, m = u * f + g * v by
    exact h (principalRight f) f rfl hf
  intro I
  refine wellFounded_gt.induction (C := fun I => ∀ f : R, principalRight f = I →
    f ≠ 0 → ∀ g : R, g ≠ 0 → ∀ m : R, ∃ u v : R, m = u * f + g * v) I ?_
  intro I ih f hI hf g hg m
  let J : Ideal R := Ideal.span {f}
  by_cases ht : J = ⊤
  · have hm : m ∈ J := by rw [ht]; trivial
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hm
    exact ⟨u, 0, by simp [hu]⟩
  obtain ⟨K, hK, hJK⟩ := J.exists_le_maximal ht
  obtain ⟨b, rfl⟩ := IsPrincipalIdealRing.principal K
  have hb : ¬ IsUnit b := fun h => hK.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span rfl) h)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hJK (Ideal.subset_span rfl))
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hf (by simpa using ha.symm)
  have hlt : I < principalRight a := by
    rw [← hI, ← ha]
    exact principalRight_mul_lt ha0 hb
  have hs : IsSimpleModule R (R ⧸ Ideal.span {b}) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hK)
  have hInj : Module.Injective R (R ⧸ Ideal.span {b}) :=
    Module.Baer.injective (P75.baer_of_simple hV)
  obtain ⟨y, z, hy⟩ := quotient_decomposition_of_injective (b := b) hInj hg m
  obtain ⟨u, w, hu⟩ := ih (principalRight a) hlt a rfl ha0 g hg y
  refine ⟨u, w * b + z, ?_⟩
  rw [hy, hu, ← ha]
  noncomm_ring

private theorem injective_quotient_of_decomposition [IsPrincipalIdealRing R] {I : Ideal R}
    (h : ∀ g : R, g ≠ 0 → ∀ m : R, ∃ v : R, m - g * v ∈ I) :
    Module.Injective R (R ⧸ I) := by
  refine Module.Baer.injective ?_
  intro J φ
  obtain ⟨g, rfl⟩ := IsPrincipalIdealRing.principal J
  by_cases hg : g = 0
  · subst g
    refine ⟨0, fun x hx => ?_⟩
    have hx0 : x = 0 := by simpa using hx
    subst x
    exact φ.map_zero.symm
  · let j : Ideal.span ({g} : Set R) := ⟨g, Ideal.subset_span rfl⟩
    obtain ⟨m, hm⟩ := I.mkQ_surjective (φ j)
    obtain ⟨v, hv⟩ := h g hg m
    have he : φ j = g • I.mkQ v := hm ▸ (Submodule.Quotient.eq I).mpr hv
    refine ⟨LinearMap.toSpanSingleton R _ (I.mkQ v), fun x hx => ?_⟩
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hx
    have hxu : (⟨x, hx⟩ : Ideal.span ({g} : Set R)) = u • j := Subtype.ext hu.symm
    rw [hxu, map_smul, he, LinearMap.toSpanSingleton_apply, ← mul_smul, hu]

/-- For a left PID, left PCI is equivalent to left V and ACC on principal right ideals.
The V-ring implication uses the argument of Jain, Lam and Leroy, *Ore extensions and
V-domains*, Theorem 3.2. Right ACC supplies the factorization induction. The converse
uses the general implications from left PCI to left V and to right ACCP. -/
@[dart_ring_theorem]
theorem T_101286 :
    (P_65.left R ∧ P_147.left R) ↔ (P_65.left R ∧ P_75.left R ∧ P_88.right R) := by
  refine and_congr_right fun hPID => ⟨fun h => ⟨(T_382 h).2.1, T_100437_mirror h⟩, ?_⟩
  intro ⟨hV, hACC⟩ I hI
  obtain ⟨hDom, hPIR⟩ := hPID
  let : IsDomain R := hDom
  let : IsPrincipalIdealRing R := hPIR
  obtain ⟨f, rfl⟩ := IsPrincipalIdealRing.principal I
  have hf : f ≠ 0 := by
    rintro rfl
    exact hI ⟨Submodule.quotEquivOfEqBot _ (by simp)⟩
  refine injective_quotient_of_decomposition fun g hg m => ?_
  obtain ⟨u, v, hv⟩ := quotient_decomposition hV hACC hf g hg m
  exact ⟨v, Ideal.mem_span_singleton'.mpr ⟨u, by rw [hv, add_sub_cancel_right]⟩⟩

/-- The right-handed equivalence for right principal ideal domains. -/
theorem T_101286_mirror :
    (P_65.right R ∧ P_147.right R) ↔ (P_65.right R ∧ P_75.right R ∧ P_88.left R) := by
  simpa only [← RingProperty.right_iff_left_op R, ← RingProperty.left_iff_right_op R]
    using (T_101286 (R := Rᵐᵒᵖ))

end DartLean
