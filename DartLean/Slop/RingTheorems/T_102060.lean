module

public import DartLean.Slop.Completion.AB5StarScalarDivision
public import DartLean.Slop.ChainConditions.SemiNoetherianCommutative
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingTheorems.T_100118
public import DartLean.Slop.Completion.AlmostMaximalDomain

@[expose] public section

/-! # Almost maximal rings with ACC on principal ideals are semi-Noetherian

When the ring is linearly compact, the linear compactness criterion for semi-Noetherianity
applies directly. In the domain case an ideal `K` with no maximal subideal lies in the
Jacobson radical `J`, the compact quotient by `K` makes the ring semilocal, and `JK = K`.
Choose `b ∈ K` generating a maximal nonzero principal subideal and apply simultaneous scalar
division in `K/(b²)`. A unit correction lifts the resulting division of `b` to `K`, contradicting
maximality. No published source for this implication was found.
-/

namespace DartLean

namespace AlmostMaximalSemiNoetherian

universe u

variable {R : Type u} [CommRing R]

private theorem radical_of_no_maximal (hAM : P_174 R) {K : Ideal R} (hK : K ≠ ⊥)
    (hMK : ∀ m : Ideal R, m.IsMaximal → m * K = K) :
    K ≤ Ring.jacobson R ∧ {m : Ideal R | m.IsMaximal}.Finite ∧ Ring.jacobson R * K = K := by
  classical
  have hq (I : Ideal R) (hI : I ≠ ⊥) : IsLinearlyCompact (R ⧸ I) (R ⧸ I) := (hAM.2 I hI).2
  let J := Ring.jacobson R
  have hKJ : K ≤ J := by
    change K ≤ Ring.jacobson R
    rw [Ring.jacobson_eq_sInf_isMaximal]
    refine le_sInf fun m hm => ?_
    change K ≤ m
    calc K = m * K := (hMK m hm).symm
      _ ≤ m := Ideal.mul_le_left
  have hfin : {m : Ideal R | m.IsMaximal}.Finite :=
    (finite_setOf_isMaximal_ge_of_quotient K (finite_setOf_isMaximal_of_isLinearlyCompact (hq K hK))).subset
      fun m hm => by
        have : m.IsMaximal := hm
        exact ⟨hm, hKJ.trans (Ring.jacobson_le_of_isMaximal m)⟩
  let I : Ideal R := ∏ m ∈ hfin.toFinset, m
  have hIK : I * K = K := by
    refine Finset.prod_induction (fun m => m) (fun U : Ideal R => U * K = K) ?_ ?_ ?_
    · intro a b ha hb
      rw [mul_assoc, hb, ha]
    · exact one_mul K
    · intro m hm
      exact hMK m (hfin.mem_toFinset.mp hm)
  have hIJ : I ≤ J := by
    change I ≤ Ring.jacobson R
    rw [Ring.jacobson_eq_sInf_isMaximal]
    exact le_sInf fun m hm => Ideal.prod_le_inf.trans (Finset.inf_le (hfin.mem_toFinset.mpr hm))
  refine ⟨hKJ, hfin, le_antisymm Ideal.mul_le_right ?_⟩
  calc K = I * K := hIK.symm
    _ ≤ J * K := Ideal.mul_mono_left hIJ

variable [IsDomain R]

private theorem scalar_divisor (hAM : P_174 R) {K : Ideal R}
    (hKJ : K ≤ Ring.jacobson R) (hfin : {m : Ideal R | m.IsMaximal}.Finite)
    (hJK : Ring.jacobson R * K = K) {b : R} (hbK : b ∈ K) (hb0 : b ≠ 0) :
    ∃ t ∈ Ring.jacobson R, ∃ d ∈ K, b = t * d := by
  classical
  let J := Ring.jacobson R
  let B : Ideal R := Ideal.span {b ^ 2}
  have hB : B ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (pow_ne_zero _ hb0)
  let f : K →ₗ[R] R ⧸ B := B.mkQ.comp K.subtype
  have hlc : IsLinearlyCompact R (R ⧸ B) :=
    isLinearlyCompact_of_surjective_algebraMap Ideal.Quotient.mk_surjective (hAM.2 B hB).2
  have htop : J • (⊤ : Submodule R K) = ⊤ := by
    apply Submodule.map_injective_of_injective K.injective_subtype
    rw [Submodule.map_smul'', Submodule.map_subtype_top]
    exact hJK
  have hrad : J • (⊤ : Submodule R f.range) = ⊤ := by
    have hmap : (⊤ : Submodule R K).map f.rangeRestrict = ⊤ :=
      (Submodule.map_top _).trans (LinearMap.range_eq_top.mpr f.surjective_rangeRestrict)
    rw [← hmap, ← Submodule.map_smul'', htop]
  let z : f.range := f.rangeRestrict ⟨b, hbK⟩
  obtain ⟨t, ht, htdiv⟩ := (hlc.of_le f.range).isAB5Star.exists_common_scalar
    hfin J le_rfl hrad {z}
  obtain ⟨y, hy⟩ := htdiv z (Finset.mem_singleton_self _)
  obtain ⟨d, hd⟩ := f.surjective_rangeRestrict y
  subst y
  have he := congrArg Subtype.val hy
  change B.mkQ (t * (d : R)) = B.mkQ b at he
  have hb' : b - t * d.val ∈ B := (Submodule.Quotient.mk_eq_zero B).mp (by
    change B.mkQ (b - t * d.val) = 0
    rw [map_sub, he, sub_self])
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hb'
  have hu : IsUnit (1 - r * b) :=
    TauCeti.Ring.isUnit_one_sub_of_mem_jacobson (J.mul_mem_left _ (hKJ hbK))
  obtain ⟨c, hc⟩ := hu.exists_left_inv
  let d' := c * (d : R)
  have hd' : d' ∈ K := K.mul_mem_left _ d.property
  have hbd : b = t * d' := by
    change b = t * (c * (d : R))
    linear_combination -c * hr - b * hc
  exact ⟨t, ht, d', hd', hbd⟩


theorem hasMaxSubmodules_of_domain (hAM : P_174 R) (hacc : P_88.left R) :
    P_176.left R := by
  classical
  apply P_176_of_forall_exists_maximal_mul_ne
  intro K hK
  by_contra! hMK
  obtain ⟨hKJ, hfin, hJK⟩ := radical_of_no_maximal hAM hK hMK
  let p (x : R) : {I : Ideal R // I.IsPrincipal} := ⟨Ideal.span {x}, ⟨x, rfl⟩⟩
  let F : Set {I : Ideal R // I.IsPrincipal} := p '' {x ∈ K | x ≠ 0}
  obtain ⟨a, haK, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨_, ⟨b, ⟨hbK, hb0⟩, rfl⟩, hmax⟩ :=
    (@wellFounded_gt _ _ hacc).has_min F ⟨p a, ⟨a, ⟨haK, ha0⟩, rfl⟩⟩
  obtain ⟨t, ht, d', hd', hbd⟩ := scalar_divisor hAM hKJ hfin hJK hbK hb0
  have hd'0 : d' ≠ 0 := fun h => hb0 (by rw [hbd, h, mul_zero])
  have hle : Ideal.span {b} ≤ Ideal.span {d'} := (Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.mem_span_singleton'.mpr ⟨t, hbd.symm⟩)
  have hlt : p b < p d' := lt_of_le_of_ne hle fun h => by
    have he : Ideal.span {b} = Ideal.span {d'} := congrArg Subtype.val h
    have hd'b : d' ∈ Ideal.span {b} := he.symm ▸ Ideal.mem_span_singleton_self d'
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hd'b
    have huw := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson ((Ring.jacobson R).mul_mem_right w ht)
    apply hb0 ((huw.mul_right_eq_zero).mp ?_)
    linear_combination hbd - t * hw
  exact hmax (p d') ⟨d', ⟨hd', hd'0⟩, rfl⟩ hlt

end AlmostMaximalSemiNoetherian

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_102060 : P_88.left R ∧ P_174 R → P_176.left R := by
  rintro ⟨hacc, hAM⟩
  let : IsMulCommutative R := hAM.1
  let : CommRing R := IsMulCommutative.instCommRing
  by_cases hd : IsDomain R
  · exact AlmostMaximalSemiNoetherian.hasMaxSubmodules_of_domain hAM hacc
  · exact LCACCP.hasMaxSubmodules (T_100118 ⟨hAM, hd⟩).2 hacc

/-- The right-handed implication follows by commutativity. -/
theorem T_102060_right : P_88.right R ∧ P_174 R → P_176.right R := by
  rintro ⟨hacc, hAM⟩
  exact T_102060 (R := Rᵐᵒᵖ) ⟨hacc, P_174.symmetric hAM⟩

end DartLean
