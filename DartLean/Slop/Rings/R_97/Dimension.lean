module

public import DartLean.Slop.Rings.R_97.Def
public import DartLean.Slop.Rings.R_69.Dimension
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Triangular.TriangularGlobalDimension
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_97.PuninskiTriangular
public import DartLean.Slop.ChainConditions.UniformDimConstructions
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal

@[expose] public section

namespace DartLean

/-- **`|R_97| = 𝔠`**, DART's recorded cardinality: the underlying set is
`(ℤ_(2) × ℤ_2) × ℤ_{2^∞}` with `|ℤ_(2)| = |ℤ_{2^∞}| = ℵ₀` and `|ℤ_2| = 𝔠`. -/
@[dart_ring_fact]
theorem R_97_card_eq : Cardinal.mk R_97 = Cardinal.continuum := by
  have h : Cardinal.mk R_97 = Cardinal.mk (((R_69 × ℤ_[2]) × Zpinf)) :=
    Cardinal.mk_congr (Triangular.equivProd (A := R_69) (B := ℤ_[2]) (N := Zpinf))
  have h84 : Cardinal.mk ℤ_[2] = Cardinal.continuum := R_84_card_eq
  rw [h, Cardinal.mk_prod, Cardinal.mk_prod]
  simp only [Cardinal.lift_id]
  rw [R_69_card_eq, Zpinf.card_eq, h84, Cardinal.aleph0_mul_continuum,
    Cardinal.continuum_mul_aleph0]

/-- **DART's `DIM_000001` for `RING_000097`: `1`.**  Puninski's `[[ℤ_(2), ℤ_{2^∞}], [0, ℤ_2]]`
has the classical Krull dimension of its diagonal `ℤ_(2) × ℤ_2`, two DVRs. -/
@[dart_ring_fact]
theorem R_97_krullDim_eq : ringClassicalKrullDim R_97 = 1 := by
  change ringClassicalKrullDim (Triangular R_69 ℤ_[2] Zpinf) = 1
  have h2 : ringKrullDim ℤ_[2] = 1 := ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_84_krullDim_eq)
  rw [ringClassicalKrullDim_triangular_comm, ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_69_krullDim_eq), h2, max_self]

/-! ## `DIM_000004` (left global dimension) of `RING_000097`: `3`

`T = [[ℤ_(2), ℤ_{2^∞}], [0, ℤ_2]]` with both corners DVRs.

* `≤ 3` (`TriGlDim.globalDimension_le_three`): every left ideal `L` sits in
  `0 → F_A(L') → L → π(L) → 0` with `pd F_A(L') ≤ 1` (Chase, `l.gl.dim ℤ_(2) = 1`) and `π(L)` a
  projective ideal of `ℤ_(2) × ℤ_2`, which has `pd_T ≤ 2` because the kernel `ℤ_{2^∞}` of the
  diagonal has `pd_T ≤ 1`.
* `≥ 3` (`TriGlDim.three_le_globalDimension` with `α = β = 2`): with `P = T e₂₂` and
  `Q = P · 2`, the sequences `0 → F_A(ℤ_{2^∞}[2]) → P → Q → 0` (`ℤ_{2^∞}` is divisible) and
  `0 → Q → P → P/Q → 0` show `pd(P/Q) ≤ 2` would make `ℤ_{2^∞}[2] ≅ ℤ/2` a projective
  `ℤ_(2)`-module.  (This is `Tor₁^{ℤ_2}(ℤ_{2^∞}, 𝔽₂) = ℤ/2 ≠ 0`.) -/

open CategoryTheory in
@[dart_ring_fact]
theorem R_97_globalDimension_eq : globalDimension.{0} R_97 = 3 := by
  change globalDimension.{0} (Triangular R_69 ℤ_[2] Zpinf) = 3
  have h69 : ∀ I : Ideal R_69, Module.Projective R_69 I :=
    fun I => projective_ideal_of_isPrincipalIdealRing I
  have h84 : ∀ I : Ideal ℤ_[2], Module.Projective ℤ_[2] I :=
    fun I => projective_ideal_of_isPrincipalIdealRing I
  have hA : ∀ X : ModuleCat.{0} R_69, HasProjectiveDimensionLT X 2 := fun X =>
    (globalDimension_le_iff R_69 1).mp (by simpa using (globalDimension_le_one_iff R_69).mpr h69) X
  have hS : ∀ J : Ideal (R_69 × ℤ_[2]), Module.Projective (R_69 × ℤ_[2]) J :=
    GlobalDimNonReduced.P_70_left_prod (A := R_69) (B := ℤ_[2]) h69 h84
  refine le_antisymm (TriGlDim.globalDimension_le_three hA hS) ?_
  have h2 : (2 : R_69) ≠ 0 := fun h => two_ne_zero (by
    have := congrArg R_69ToPadic h
    rwa [map_ofNat, map_zero] at this : (2 : ℤ_[2]) = 0)
  refine TriGlDim.three_le_globalDimension (A := R_69) (B := ℤ_[2]) (N := Zpinf) h2
    (β := 2) (fun b hb => (mul_eq_zero.mp hb).resolve_right two_ne_zero) ?_ ?_
    (v₀ := Zpinf.mk ((2 : ℚ_[2]) ^ 1)⁻¹) ?_ ?_
  · intro n
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ n
    refine ⟨Submodule.Quotient.mk (x / 2), ?_⟩
    rw [Zpinf.op_smul_eq, ← Submodule.Quotient.mk_smul]
    congr 1
    rw [Algebra.smul_def]
    simp only [map_ofNat]
    field_simp
  · intro n hn
    rw [Zpinf.r69_smul_def, map_ofNat, ← Zpinf.op_smul_eq]
    exact hn
  · rw [Ne, Zpinf.mk_eq_zero_iff, not_le, Zpinf.norm_inv_two_pow]
    norm_num
  · rw [Zpinf.op_smul_eq, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      mem_zpSub_iff, Algebra.smul_def]
    simp only [map_ofNat, pow_one, norm_mul, norm_inv]
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr two_ne_zero)]

/-! ## `DIM_000004` (right global dimension) of `RING_000097`: `3`

`R_97ᵐᵒᵖ ≅ [[ℤ_2, ℤ_{2^∞}], [0, ℤ_(2)]]` (`TriangularOp.opEquiv`; both corners are commutative), a
triangular ring of the same shape with the corners swapped, so the left-hand argument applies
verbatim: `≤ 3` from `TriGlDim.globalDimension_le_three` (both corners DVRs), and `≥ 3` from
`TriGlDim.three_le_globalDimension` with `α = 2 ∈ ℤ_2`, `β = 2 ∈ ℤ_(2)`: `2` acts surjectively on
the divisible group `ℤ_{2^∞}` with kernel `ℤ/2`, which is not a projective `ℤ_2`-module. -/

namespace R_97

/-- `ℤ_(2)` acting on `ℤ_{2^∞}` "on the right", through `ℤ_(2) → ℤ_2`. -/
@[instance_reducible]
noncomputable def r69OpModule : Module R_69ᵐᵒᵖ Zpinf :=
  Module.compHom Zpinf (R_69ToPadic.comp (RingEquiv.toOpposite R_69).symm.toRingHom)

attribute [local instance] r69OpModule

instance : SMulCommClass ℤ_[2] R_69ᵐᵒᵖ Zpinf where
  smul_comm a b x := by
    change a • (R_69ToPadic b.unop • x) = R_69ToPadic b.unop • (a • x)
    rw [smul_smul, smul_smul, mul_comm]

/-- `R_97ᵐᵒᵖ ≅ [[ℤ_2, ℤ_{2^∞}], [0, ℤ_(2)]]`. -/
noncomputable def opEquiv :
    (Triangular R_69 ℤ_[2] Zpinf)ᵐᵒᵖ ≃+* Triangular ℤ_[2] R_69 Zpinf :=
  TriangularOp.opEquiv (A := R_69) (B := ℤ_[2]) (N := Zpinf) (RingEquiv.toOpposite ℤ_[2])
    (RingEquiv.toOpposite R_69) (fun _ _ => rfl) (fun _ _ => rfl)

theorem two_smul_eq (n : Zpinf) :
    (MulOpposite.op (2 : R_69) : R_69ᵐᵒᵖ) • n = (2 : ℤ_[2]) • n := by
  change R_69ToPadic 2 • n = _
  rw [map_ofNat]

end R_97

attribute [local instance] R_97.r69OpModule

open R_97 CategoryTheory in
/-- **DART's `DIM_000004` for `RING_000097`, right: `3`.** -/
@[dart_ring_fact]
theorem R_97_globalDimension_op_eq : globalDimension.{0} R_97ᵐᵒᵖ = 3 := by
  change globalDimension.{0} (Triangular R_69 ℤ_[2] Zpinf)ᵐᵒᵖ = 3
  rw [globalDimension_eq_of_ringEquiv opEquiv]
  have h69 : ∀ I : Ideal R_69, Module.Projective R_69 I :=
    fun I => projective_ideal_of_isPrincipalIdealRing I
  have h84 : ∀ I : Ideal ℤ_[2], Module.Projective ℤ_[2] I :=
    fun I => projective_ideal_of_isPrincipalIdealRing I
  have hA : ∀ X : ModuleCat.{0} ℤ_[2], HasProjectiveDimensionLT X 2 := fun X =>
    (globalDimension_le_iff ℤ_[2] 1).mp
      (by simpa using (globalDimension_le_one_iff ℤ_[2]).mpr h84) X
  have hS : ∀ J : Ideal (ℤ_[2] × R_69), Module.Projective (ℤ_[2] × R_69) J :=
    GlobalDimNonReduced.P_70_left_prod (A := ℤ_[2]) (B := R_69) h84 h69
  refine le_antisymm (TriGlDim.globalDimension_le_three hA hS) ?_
  have h2 : (2 : R_69) ≠ 0 := fun h => two_ne_zero (by
    have := congrArg R_69ToPadic h
    rwa [map_ofNat, map_zero] at this : (2 : ℤ_[2]) = 0)
  refine TriGlDim.three_le_globalDimension (A := ℤ_[2]) (B := R_69) (N := Zpinf)
    (two_ne_zero : (2 : ℤ_[2]) ≠ 0)
    (β := 2) (fun b hb => (mul_eq_zero.mp hb).resolve_right h2) ?_ ?_
    (v₀ := Zpinf.mk ((2 : ℚ_[2]) ^ 1)⁻¹) ?_ ?_
  · intro n
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ n
    refine ⟨Submodule.Quotient.mk (x / 2), ?_⟩
    rw [two_smul_eq, ← Submodule.Quotient.mk_smul]
    congr 1
    rw [Algebra.smul_def]
    simp only [map_ofNat]
    field_simp
  · intro n hn
    rw [two_smul_eq] at hn
    exact hn
  · rw [Ne, Zpinf.mk_eq_zero_iff, not_le, Zpinf.norm_inv_two_pow]
    norm_num
  · rw [two_smul_eq, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      mem_zpSub_iff, Algebra.smul_def]
    simp only [map_ofNat, pow_one, norm_mul, norm_inv]
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr two_ne_zero)]

/-! ## `DIM_000005` (weak global dimension) of `RING_000097`: `3`

`≤ 3` from `w.gl.dim ≤ l.gl.dim = 3`.  `≥ 3` from `TriGlDim.three_le_weakGlobalDim` with
`α = 2 ∈ ℤ_(2)`, `β = 2 ∈ ℤ_2`, `v₀ = 1/2 + ℤ_2`: the kernel of `2` on `ℤ_{2^∞}` is
`{0, v₀} = ℤ_(2) v₀ ≅ ℤ_(2)/(2)`. -/

namespace R_97

theorem smul_v₀ (a : R_69) :
    a • Zpinf.mk ((2 : ℚ_[2]) ^ 1)⁻¹ = Zpinf.mk ((R_69ToPadic a : ℚ_[2]) * 2⁻¹) := by
  rw [Zpinf.r69_smul_def, ← Submodule.Quotient.mk_smul, Algebra.smul_def, pow_one]
  rfl

theorem ann_iff (a : R_69) :
    a • Zpinf.mk ((2 : ℚ_[2]) ^ 1)⁻¹ = 0 ↔ ∃ c : R_69, a = c * 2 := by
  have h2q : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using (Padic.norm_p (p := 2))
  rw [smul_v₀, Zpinf.mk_eq_zero_iff, norm_mul, norm_inv, h2q, inv_inv,
    PadicInt.norm_coe]
  constructor
  · intro h
    have hnu : ¬ IsUnit a := fun hu => by
      have h1 : ‖R_69ToPadic a‖ = 1 := PadicInt.isUnit_iff.mp (hu.map R_69ToPadic)
      rw [h1] at h
      norm_num at h
    have hm : a ∈ IsLocalRing.maximalIdeal R_69 := (IsLocalRing.mem_maximalIdeal a).mpr hnu
    rw [R_69_maximalIdeal_eq] at hm
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hm
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩
    rw [map_mul, map_ofNat, norm_mul]
    have h2 : ‖(2 : ℤ_[2])‖ = 2⁻¹ := by
      have := PadicInt.norm_p (p := 2)
      exact_mod_cast this
    rw [h2]
    have hc := PadicInt.norm_le_one (R_69ToPadic c)
    nlinarith [norm_nonneg (R_69ToPadic c)]

theorem gen (n : Zpinf) (hn : (2 : ℤ_[2]) • n = 0) :
    ∃ a : R_69, a • Zpinf.mk ((2 : ℚ_[2]) ^ 1)⁻¹ = n := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ n
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_zpSub_iff,
    Algebra.smul_def] at hn
  let y : ℤ_[2] := ⟨algebraMap ℤ_[2] ℚ_[2] 2 * x, hn⟩
  obtain ⟨k, -, hk⟩ := PadicInt.exists_mem_range (x := y)
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hk
  obtain ⟨t, ht⟩ := hk
  refine ⟨(k : R_69), ?_⟩
  rw [smul_v₀, map_natCast]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk x
  rw [Submodule.Quotient.eq, mem_zpSub_iff]
  have hy : ((y : ℚ_[2])) = 2 * x := by
    change algebraMap ℤ_[2] ℚ_[2] 2 * x = 2 * x
    rw [map_ofNat]
  have ht' : ((t : ℚ_[2])) * 2 = 2 * x - k := by
    have := congrArg (fun w : ℤ_[2] => (w : ℚ_[2])) ht
    simp only [PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_natCast] at this
    rw [← hy]
    exact_mod_cast this
  have : ((k : ℤ_[2]) : ℚ_[2]) * 2⁻¹ - x = -(t : ℚ_[2]) := by
    rw [PadicInt.coe_natCast]
    field_simp
    linear_combination ht'
  rw [this, norm_neg]
  exact PadicInt.norm_le_one t

end R_97

open R_97 in
/-- **DART's `DIM_000005` for `RING_000097`: `3`.** -/
@[dart_ring_fact]
theorem R_97_weakGlobalDim_eq : weakGlobalDim R_97 = 3 := by
  refine le_antisymm ((weakGlobalDim_le_globalDimension R_97).trans R_97_globalDimension_eq.le) ?_
  change (3 : WithBot ℕ∞) ≤ weakGlobalDim (Triangular R_69 ℤ_[2] Zpinf)
  have h2 : (2 : R_69) ≠ 0 := fun h => two_ne_zero (by
    have := congrArg R_69ToPadic h
    rwa [map_ofNat, map_zero] at this : (2 : ℤ_[2]) = 0)
  refine TriGlDim.three_le_weakGlobalDim (A := R_69) (B := ℤ_[2]) (N := Zpinf) h2 (β := 2)
    (fun b hb => (mul_eq_zero.mp hb).resolve_right two_ne_zero)
    (v₀ := Zpinf.mk ((2 : ℚ_[2]) ^ 1)⁻¹) ?_ ?_ ?_ ann_iff
  · rw [Zpinf.op_smul_eq, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      mem_zpSub_iff, Algebra.smul_def]
    simp only [map_ofNat, pow_one, norm_mul, norm_inv]
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr two_ne_zero)]
  · rw [Ne, Zpinf.mk_eq_zero_iff, not_le, Zpinf.norm_inv_two_pow]
    norm_num
  · intro n hn
    rw [Zpinf.op_smul_eq] at hn
    exact gen n hn

/-! # Uniform dimension of `R_97 = [[ℤ_(2), ℤ(2^∞)], [0, ℤ₂]]`: `2` on both sides

The Prüfer group `ℤ(2^∞)` is uniform over `ℤ_(2)` and over `ℤ₂` (every nonzero element generates
`1/2`), divisible (so no nonzero scalar on either side kills it), and the diagonal rings `ℤ_(2)`,
`ℤ₂` are commutative domains.  So both column ideals and both row ideals are uniform. -/

namespace R_97

open MulOpposite R_97

theorem isUniform_N_left : IsUniformSubmodule (⊤ : Submodule R_69 Zpinf) := by
  refine UDC.isUniformSubmodule_of_forall top_ne_bot fun x _ y _ hx hy => ?_
  obtain ⟨c, hc⟩ := exists_r69_smul_eq_gen_one hx
  obtain ⟨d, hd⟩ := exists_r69_smul_eq_gen_one hy
  exact ⟨c, d, hc.trans hd.symm, hc ▸ Zpinf.gen_one_ne_zero⟩

theorem isUniform_N_right : IsUniformSubmodule (⊤ : Submodule ℤ_[2]ᵐᵒᵖ Zpinf) := by
  refine UDC.isUniformSubmodule_of_forall top_ne_bot fun x _ y _ hx hy => ?_
  obtain ⟨c, hc⟩ := exists_r69_smul_eq_gen_one hx
  obtain ⟨d, hd⟩ := exists_r69_smul_eq_gen_one hy
  refine ⟨op (R_69ToPadic c), op (R_69ToPadic d), ?_, ?_⟩
  · rw [Zpinf.op_smul_eq, Zpinf.op_smul_eq, ← Zpinf.r69_smul_def, ← Zpinf.r69_smul_def, hc, hd]
  · rw [Zpinf.op_smul_eq, ← Zpinf.r69_smul_def, hc]; exact Zpinf.gen_one_ne_zero

end R_97

open R_97 in
/-- **DART's `DIM_000006` for `RING_000097`**, left: uniform dimension `2`. -/
@[dart_ring_fact]
theorem R_97_udim_eq : udim R_97 R_97 = 2 :=
  UDC.Tri.udim_eq_two (A := R_69) (B := ℤ_[2]) (N := Zpinf)
    (ProdUniform.isUniform_top_of_isDomain R_69) isUniform_N_left fun b hb => by
      obtain ⟨y, hy⟩ := Zpinf.exists_smul_eq hb (Zpinf.gen 1)
      exact ⟨y, by rw [Zpinf.op_smul_eq, hy]; exact Zpinf.gen_one_ne_zero⟩

open R_97 in
/-- **DART's `DIM_000006` for `RING_000097`**, right: uniform dimension `2`. -/
@[dart_ring_fact]
theorem R_97_udim_op_eq : udim R_97ᵐᵒᵖ R_97ᵐᵒᵖ = 2 :=
  UDC.Tri.udim_op_eq_two (A := R_69) (B := ℤ_[2]) (N := Zpinf)
    (ProdUniform.isUniform_top_of_isDomain ℤ_[2]ᵐᵒᵖ) isUniform_N_right fun a ha => by
      by_contra h
      push Not at h
      exact ha (R_97.r69_eq_zero_of_forall_smul_eq_zero h)

end DartLean
