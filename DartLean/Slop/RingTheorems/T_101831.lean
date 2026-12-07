module

public import DartLean.Slop.Annihilators.CentralCover
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.Matrix.SkewMatrixSubsets
public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.RingTheorems.T_100229
public import DartLean.Slop.RingTheorems.T_100656
public import DartLean.Slop.RingTheorems.T_136

@[expose] public section

/-! # Right continuous, left IN, left coherent rings are right principally injective

Coherence gives finitely many generators for the intersection of two principal left ideals.
The IN identity turns the annihilator of that intersection into the required finite detector.
In a continuous ring, such a detector spans the detected element. The proof uses Utumi's
theorem on the radical and regular quotient of a continuous ring, from *On continuous rings
and self injective rings* (1965), §4. No published source for the implication was found.
-/

namespace DartLean

open MulOpposite

variable {R : Type*} [Ring R]

private theorem mem_span_of_finite_detector (hc : P_92.left R) {ι : Type*} [Finite ι]
    (b : R) (x : ι → R) (hkill : ∀ z : R, (∀ i, z * (b * x i) = 0) → z * b = 0) :
    op b ∈ Ideal.span (Set.range fun i => op (b * x i)) := by
  obtain ⟨D, ⟨D', hD⟩, hbD, hess⟩ := hc.1 (Ideal.span {b})
  obtain ⟨e, he, hedef⟩ := exists_isIdempotentElem_mem_iff_of_isCompl hD
  have hbe : b * e = b := (hedef b).mp (hbD (Ideal.mem_span_singleton_self _))
  have hz0 (z : R) (hze : z * e = z) (hz : ∀ i, z * x i = 0) : z = 0 := by
    by_contra hn
    obtain ⟨r, hr0, hr⟩ := exists_smul_mem_of_isEssentialIn ⟨hbD, hess⟩ ((hedef z).mpr hze) hn
    obtain ⟨c, hcz⟩ := Ideal.mem_span_singleton'.mp hr
    have hc0 : c * b = 0 := hkill c (fun i => by rw [← mul_assoc, hcz, smul_eq_mul, mul_assoc, hz, mul_zero])
    exact hr0 (hcz ▸ hc0)
  let q := Ideal.Quotient.mk (Ring.jacobson R)
  let Q := R ⧸ Ring.jacobson R
  let L : Ideal Rᵐᵒᵖ := Ideal.span (Set.range fun i => op (e * x i))
  let Lq := Ideal.map q.op L
  have hL : L.FG := Submodule.fg_span (Set.finite_range _)
  have hqreg : IsVonNeumannRegular Qᵐᵒᵖ := P_14.symmetric (T_136 (Or.inl hc)).2
  obtain ⟨f, hf, hfL⟩ := exists_isIdempotentElem_span_eq_of_fg hqreg Lq (hL.map q.op)
  have heq : op (q e) ∈ Lq := by
    by_contra hne
    let gq := (1 - unop f) * q e
    have hgq0 : gq ≠ 0 := by
      intro hz
      have hh : unop f * q e = q e := by
        change (1 - unop f) * q e = 0 at hz
        rw [sub_mul, one_mul, sub_eq_zero] at hz
        exact hz.symm
      exact hne (hfL ▸ Ideal.mem_span_singleton'.mpr ⟨op (q e), congrArg op hh⟩)
    obtain ⟨g₀, hg₀⟩ := Ideal.Quotient.mk_surjective gq
    let g := g₀ * e
    have hge : g * e = g := by
      change g₀ * e * e = g₀ * e
      rw [mul_assoc, he.eq]
    have hgq : q g = gq := by
      change q (g₀ * e) = _
      rw [map_mul, hg₀]
      change (1 - unop f) * q e * q e = (1 - unop f) * q e
      rw [mul_assoc, ← map_mul, he.eq]
    have hgi (i : ι) : g * x i ∈ Ring.jacobson R := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_mul, hgq]
      have hmem : op (q (e * x i)) ∈ Lq := Ideal.mem_map_of_mem q.op (Ideal.subset_span (Set.mem_range_self i))
      rw [hfL] at hmem
      obtain ⟨c, hcf⟩ := Ideal.mem_span_singleton'.mp hmem
      change (1 - unop f) * q e * q (x i) = 0
      rw [mul_assoc, ← map_mul, ← show unop f * unop c = q (e * x i) from congrArg unop hcf,
        ← mul_assoc, sub_mul, one_mul, show unop f * unop f = unop f from congrArg unop hf.eq,
        sub_self, zero_mul]
    have hEss : IsEssential (⨅ i, leftAnnihilator ({g * x i} : Set R)) :=
      MatrixRows.isEssential_iInf fun i => isEssential_leftAnnihilator_of_mem_jacobson_of_p92 hc (hgi i)
    have hAnn : (⨅ i, leftAnnihilator ({g * x i} : Set R)) ≤ leftAnnihilator {g} := by
      intro z hz
      apply mem_leftAnnihilator_singleton.mpr
      refine hz0 (z * g) (by rw [mul_assoc, hge]) fun i => ?_
      rw [mul_assoc]
      exact mem_leftAnnihilator_singleton.mp ((Submodule.mem_iInf _).mp hz i)
    exact hgq0 (hgq ▸ Ideal.Quotient.eq_zero_iff_mem.mpr
      (mem_jacobson_of_isEssential_leftAnnihilator_of_isC2 hc.2 (IsEssential.mono hAnn hEss)))
  have hqsurj : Function.Surjective q.op := by
    intro y
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (unop y)
    exact ⟨op t, congrArg op ht⟩
  obtain ⟨t, ht, htq⟩ := (Ideal.mem_map_iff_of_surjective q.op hqsurj).mp heq
  have hJ : e - unop t ∈ Ring.jacobson R := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, show q (unop t) = q e from op_injective htq, sub_self]
  let I : Ideal Rᵐᵒᵖ := Ideal.span (Set.range fun i => op (b * x i))
  have hmul : L ≤ Submodule.comap (LinearMap.mulRight Rᵐᵒᵖ (op b)) I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change op (b * (e * x i)) ∈ I
    rw [← mul_assoc, hbe]
    exact Ideal.subset_span (Set.mem_range_self _)
  have hbmul : op (b * unop t) ∈ I := hmul ht
  have hu := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hJ
  obtain ⟨u, hu⟩ := hu
  have hbu : b * (u : R) = b * unop t := by rw [hu, mul_sub, mul_one, mul_sub, hbe, sub_sub_cancel]
  have hbu' : op (b * (u : R)) ∈ I := hbu ▸ hbmul
  have hfix := Ideal.mul_mem_left I (op (↑u⁻¹ : R)) hbu'
  change op (b * (u : R) * (↑u⁻¹ : R)) ∈ I at hfix
  rwa [mul_assoc, Units.mul_inv, mul_one] at hfix

private theorem pinjective_of_continuous_of_op_IN_of_op_coherent
    (hc : P_92.left R) (hin : P_106.right R) (hcoh : P_87.right R) : P_95.left R := by
  apply (P_95_iff R).mpr
  intro a b hab
  let A : Ideal Rᵐᵒᵖ := Ideal.span {op a}
  let B : Ideal Rᵐᵒᵖ := Ideal.span {op b}
  let I := A ⊓ B
  obtain ⟨s, hs⟩ := PrimaryCoherent.fg_inf hcoh
    (Submodule.fg_span_singleton (op a)) (Submodule.fg_span_singleton (op b))
  have hI : Ideal.span (s : Set Rᵐᵒᵖ) = I := hs
  have hgen (i : s) : (i : Rᵐᵒᵖ) ∈ B := (hI ▸ Ideal.subset_span i.property : (i : Rᵐᵒᵖ) ∈ I).2
  choose c hc' using fun i : s => Ideal.mem_span_singleton'.mp (hgen i)
  have hx (i : s) : op (b * unop (c i)) = i.val := hc' i
  have hspan : Ideal.span (Set.range fun i : s => op (b * unop (c i))) = I := by
    simp_rw [hx]
    change Ideal.span (Set.range (Subtype.val : s → Rᵐᵒᵖ)) = I
    rw [Subtype.range_coe, hI]
  have hkill (z : R) (hz : ∀ i : s, z * (b * unop (c i)) = 0) : z * b = 0 := by
    have hzI : ∀ v ∈ I, v * op z = 0 := by
      intro v hv
      have hle : I ≤ LinearMap.ker (LinearMap.mulRight Rᵐᵒᵖ (op z)) := by
        rw [← hspan]
        refine Ideal.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact congrArg op (hz i)
      exact hle hv
    obtain ⟨y, w, hy, hw, hzw⟩ := (hin A B (op z)).mp hzI
    have hy' : unop y * b = 0 := hab _ (congrArg unop (hy (op a) (Ideal.mem_span_singleton_self _)))
    have hw' : unop w * b = 0 := congrArg unop (hw (op b) (Ideal.mem_span_singleton_self _))
    rw [show z = unop y + unop w from congrArg unop hzw, add_mul, hy', hw', add_zero]
  have hbI := hspan ▸ mem_span_of_finite_detector hc b (fun i : s => unop (c i)) hkill
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (show op b ∈ A from hbI.1)
  exact ⟨unop d, (congrArg unop hd).symm⟩

@[dart_ring_theorem]
theorem T_101831 : P_92.right R ∧ P_106.left R ∧ P_87.left R → P_95.right R :=
  fun ⟨hc, hin, hcoh⟩ => pinjective_of_continuous_of_op_IN_of_op_coherent hc
    ((RingProperty.left_iff_right_op R).mp hin) ((RingProperty.left_iff_right_op R).mp hcoh)

/-- The opposite-ring form of `T_101831`. -/
theorem T_101831_left : P_92.left R ∧ P_106.right R ∧ P_87.right R → P_95.left R :=
  fun ⟨hc, hin, hcoh⟩ => pinjective_of_continuous_of_op_IN_of_op_coherent hc hin hcoh

end DartLean
