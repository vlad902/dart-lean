module

public import DartLean.Slop.Rings.R_126.Def
public import DartLean.Slop.Rings.R_126.Properties
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Triangular.TriangularGlobalDimension
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Rings.R_126.Uniform
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.KrullDimension.PID

@[expose] public section

namespace DartLean

/-- DART's `DIM_000003` (cardinality) for `RING_000126`: **`ℵ₀`**.  Countable by `P_149_R_126`;
infinite because `TrivSqZeroExt.inl` embeds the infinite ring `ℤ × R_66`. -/
@[dart_ring_fact]
theorem R_126_card_eq (prm : R_126.Param) : Cardinal.mk (R_126 prm) = Cardinal.aleph0 := by
  have hc : Countable (R_126 prm) := P_149_R_126 prm
  have hi : Infinite (R_126 prm) :=
    Infinite.of_injective (TrivSqZeroExt.inl (R := ℤ × R_66) (M := R_126N prm))
      (fun a b h => by simpa using congrArg TrivSqZeroExt.fst h)
  exact Cardinal.mk_eq_aleph0 (R_126 prm)

/-- **DART's `DIM_000001` for `RING_000126`: `1`.**  `R = (ℤ × A₁(ℚ)) ⋉ N` has the classical Krull
dimension of `ℤ × A₁(ℚ)` (`ringClassicalKrullDim_trivSqZeroExt`), which is
`max (dim ℤ) (dim A₁(ℚ)) = max 1 0` (`ringClassicalKrullDim_prod`; the Weyl algebra is simple). -/
@[dart_ring_fact]
theorem R_126_krullDim_eq (prm : R_126.Param) :
    ringClassicalKrullDim (R_126 prm) = 1 := by
  change ringClassicalKrullDim (TrivSqZeroExt (ℤ × R_66) (R_126N prm)) = 1
  have : IsSimpleRing R_66 := R_66_isSimpleRing
  rw [ringClassicalKrullDim_trivSqZeroExt, ringClassicalKrullDim_prod,
    ringClassicalKrullDim_eq_zero_of_isSimpleRing R_66, ringClassicalKrullDim_eq_ringKrullDim,
    IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField]
  rfl

/-! ## `DIM_000004` / `DIM_000005` of `RING_000126`: left `3`, right `2`, weak `2`

`T = [[ℤ, N], [0, S]]`, `S = A₁(ℚ)` (hereditary domain), `N = S/M` a simple right `S`-module, which
is a `ℚ`-vector space.

* **Left `3`.** `≤ 3`: `TriGlDim.globalDimension_le_three` (`ℤ`, `S` hereditary).  `≥ 3`:
  `TriGlDim.three_le_globalDimension_of_not_projective` with `β ∈ M \ 0`: the kernel
  `V = {n | n β = 0} ∋ 1 + M` is a nonzero `ℚ`-vector space, not a projective `ℤ`-module.
  (Conceptually: `N_S` is not flat, so `Tor₁^S(N, S/Sβ) ≠ 0` is a non-projective `ℤ`-module.)
* **Right `2`.** `Tᵐᵒᵖ ≅ [[Sᵐᵒᵖ, N], [0, ℤ]]` (`TriangularOp.opEquiv`).  `≤ 2`:
  `TriGlDim.globalDimension_le_of_principal` (`ℤ` a PID, `N` torsion-free over `ℤ`, `Sᵐᵒᵖ`
  hereditary).  `≥ 2`: `N` is not a projective `Sᵐᵒᵖ`-module (killed by `M ≠ 0`).
* **Weak `2`.** `T` is right Noetherian, so `w.gl.dim = r.gl.dim`. -/

namespace R_126

open CategoryTheory R_126

/-- A nonzero divisible abelian group is not a projective `ℤ`-module. -/
theorem not_projective_int_of_divisible {V : Type*} [AddCommGroup V] {v : V} (hv : v ≠ 0)
    (hdiv : ∀ k : ℤ, k ≠ 0 → ∀ x : V, ∃ y : V, k • y = x) : ¬ Module.Projective ℤ V := by
  intro hP
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hP
  have hsv : s v ≠ 0 := fun h => hv (by
    have := LinearMap.congr_fun hs v
    simpa [h] using this.symm)
  obtain ⟨i, hi⟩ : ∃ i, s v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hsv (Finsupp.ext h)
  obtain ⟨y, hy⟩ := hdiv (2 * s v i) (mul_ne_zero two_ne_zero hi) v
  have h1 : 2 * s v i * s y i = s v i := by
    have := congrArg (fun w => s w i) hy
    simpa [map_zsmul] using this
  have h2 : s v i * (2 * s y i - 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h | h
  · exact hi h
  · omega

theorem isUnit_intCast (k : ℤ) (hk : k ≠ 0) : IsUnit ((k : R_66ᵐᵒᵖ)) := by
  have h1 : IsUnit (algebraMap ℚ R_66 (k : ℚ)) :=
    (IsUnit.mk0 _ (by exact_mod_cast hk)).map (algebraMap ℚ R_66)
  rw [map_intCast] at h1
  have h2 := h1.op
  rwa [MulOpposite.op_intCast] at h2

/-- `N = S/M` is torsion-free over `ℤ`. -/
theorem eq_zero_of_zsmul_eq_zero (prm : R_126.Param) {k : ℤ} (hk : k ≠ 0) {n : R_126N prm}
    (h : k • n = 0) : n = 0 := by
  obtain ⟨u, hu⟩ := isUnit_intCast k hk
  have h' : (u : R_66ᵐᵒᵖ) • n = 0 := by rw [hu, Int.cast_smul_eq_zsmul, h]
  have := congrArg (fun x => (u⁻¹ : (R_66ᵐᵒᵖ)ˣ) • x) h'
  simpa [Units.smul_def, smul_smul] using this

/-- `N = S/M` is divisible over `ℤ`, inside any `Sᵐᵒᵖ`-submodule... more precisely `k • u⁻¹ n = n`. -/
theorem exists_zsmul_eq (prm : R_126.Param) {k : ℤ} (hk : k ≠ 0) :
    ∃ u : (R_66ᵐᵒᵖ)ˣ, (u : R_66ᵐᵒᵖ) = k ∧ ∀ n : R_126N prm, k • ((u⁻¹ : (R_66ᵐᵒᵖ)ˣ) • n) = n := by
  obtain ⟨u, hu⟩ := isUnit_intCast k hk
  refine ⟨u, hu, fun n => ?_⟩
  rw [← Int.cast_smul_eq_zsmul R_66ᵐᵒᵖ, ← hu, Units.smul_def, smul_smul, Units.mul_inv, one_smul]

/-- The `ℤ`-central element `k⁻¹ ∈ Sᵐᵒᵖ` commutes with everything. -/
theorem units_inv_intCast_comm {k : ℤ} (u : (R_66ᵐᵒᵖ)ˣ) (hu : (u : R_66ᵐᵒᵖ) = k)
    (a : R_66ᵐᵒᵖ) : a * ((u⁻¹ : (R_66ᵐᵒᵖ)ˣ) : R_66ᵐᵒᵖ) = ((u⁻¹ : (R_66ᵐᵒᵖ)ˣ) : R_66ᵐᵒᵖ) * a := by
  have hc : a * (u : R_66ᵐᵒᵖ) = (u : R_66ᵐᵒᵖ) * a := by rw [hu]; exact (Int.cast_commute k a).symm
  calc a * ((u⁻¹ : (R_66ᵐᵒᵖ)ˣ) : R_66ᵐᵒᵖ)
      = ((u⁻¹ : (R_66ᵐᵒᵖ)ˣ) : R_66ᵐᵒᵖ) * ((u : R_66ᵐᵒᵖ) * a) *
          ((u⁻¹ : (R_66ᵐᵒᵖ)ˣ) : R_66ᵐᵒᵖ) := by simp [← mul_assoc]
    _ = ((u⁻¹ : (R_66ᵐᵒᵖ)ˣ) : R_66ᵐᵒᵖ) * a := by rw [← hc]; simp [mul_assoc]

/-- A nonzero `m ∈ M` (as an element of `S`). -/
theorem exists_mem_M (prm : R_126.Param) : ∃ m : R_66ᵐᵒᵖ, m ∈ prm.M ∧ m ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot (R_126.M_ne_bot prm)

theorem mk_one_ne_zero (prm : R_126.Param) :
    (Submodule.Quotient.mk 1 : R_126N prm) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  exact fun h => (R_126M_isMaximal prm).ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)

/-- `l.gl.dim [[ℤ, S/M], [0, S]] = 3`. -/
theorem tri_globalDimension_eq (prm : R_126.Param) :
    globalDimension.{0} (Triangular ℤ R_66 (R_126N prm)) = 3 := by
  have hZ : ∀ I : Ideal ℤ, Module.Projective ℤ I :=
    fun I => projective_ideal_of_isPrincipalIdealRing I
  have hA : ∀ X : ModuleCat.{0} ℤ, HasProjectiveDimensionLT X 2 := fun X =>
    (globalDimension_le_iff ℤ 1).mp (by simpa using (globalDimension_le_one_iff ℤ).mpr hZ) X
  have hS : ∀ J : Ideal (ℤ × R_66), Module.Projective (ℤ × R_66) J :=
    GlobalDimNonReduced.P_70_left_prod (A := ℤ) (B := R_66) hZ R_66_isLeftHereditary
  refine le_antisymm (TriGlDim.globalDimension_le_three hA hS) ?_
  have : IsDomain R_66 := R_66_isDomain
  obtain ⟨m, hmM, hm0⟩ := exists_mem_M prm
  refine TriGlDim.three_le_globalDimension_of_not_projective (A := ℤ) (B := R_66)
    (N := R_126N prm) (β := m.unop)
    (fun b hb => (mul_eq_zero.mp hb).resolve_right (by simpa using hm0)) ?_
  let V := TriGlDim.killed ℤ R_66 (R_126N prm) m.unop
  have hmemV : ∀ x : TriBimod ℤ R_66 (R_126N prm),
      x ∈ V ↔ (m : R_66ᵐᵒᵖ) • (show R_126N prm from x) = 0 := fun x => Iff.rfl
  have hv : (TriBimod.of (Submodule.Quotient.mk 1 : R_126N prm)) ∈ V := by
    rw [hmemV]
    change m • (Submodule.Quotient.mk 1 : R_126N prm) = 0
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
    exact hmM
  refine not_projective_int_of_divisible (v := (⟨_, hv⟩ : V))
    (fun h => mk_one_ne_zero prm (congrArg (fun y : V => TriBimod.val y.val) h)) ?_
  intro k hk x
  obtain ⟨u, hu, hku⟩ := exists_zsmul_eq prm hk
  refine ⟨⟨TriBimod.of ((u⁻¹ : (R_66ᵐᵒᵖ)ˣ) • (show R_126N prm from x.val)), ?_⟩, ?_⟩
  · rw [hmemV]
    change m • ((u⁻¹ : (R_66ᵐᵒᵖ)ˣ) • (show R_126N prm from x.val)) = 0
    rw [Units.smul_def, smul_smul, units_inv_intCast_comm u hu, ← smul_smul,
      show m • (show R_126N prm from x.val) = 0 from x.property, smul_zero]
  · exact Subtype.ext (hku _)

end R_126

open R_126 R_126 in
/-- **DART's `DIM_000004` for `RING_000126`, left: `3`.** -/
@[dart_ring_fact]
theorem R_126_globalDimension_eq (prm : R_126.Param) :
    globalDimension.{0} (R_126 prm) = 3 := by
  rw [globalDimension_eq_of_ringEquiv (toTri prm)]
  exact tri_globalDimension_eq prm

namespace R_126

/-- `ℤ` acting on `S/M` "on the right" (it is central). -/
@[instance_reducible]
noncomputable def intOpModule (prm : R_126.Param) : Module ℤᵐᵒᵖ (R_126N prm) :=
  Module.compHom (R_126N prm) (RingEquiv.toOpposite ℤ).symm.toRingHom

end R_126

attribute [local instance] R_126.intOpModule

namespace R_126

open CategoryTheory R_126

instance (prm : R_126.Param) : SMulCommClass R_66ᵐᵒᵖ ℤᵐᵒᵖ (R_126N prm) where
  smul_comm a b x := by
    change a • (b.unop • x) = b.unop • (a • x)
    exact (smul_comm b.unop a x).symm

/-- `R_126ᵐᵒᵖ ≅ [[Sᵐᵒᵖ, S/M], [0, ℤ]]`. -/
noncomputable def opTri (prm : R_126.Param) :
    (Triangular ℤ R_66 (R_126N prm))ᵐᵒᵖ ≃+* Triangular R_66ᵐᵒᵖ ℤ (R_126N prm) :=
  TriangularOp.opEquiv (RingEquiv.refl R_66ᵐᵒᵖ) (RingEquiv.toOpposite ℤ)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- `l.gl.dim [[Sᵐᵒᵖ, S/M], [0, ℤ]] = 2`. -/
theorem triOp_globalDimension_eq (prm : R_126.Param) :
    globalDimension.{0} (Triangular R_66ᵐᵒᵖ ℤ (R_126N prm)) = 2 := by
  have h66 : globalDimension.{0} R_66ᵐᵒᵖ ≤ 1 :=
    (globalDimension_le_one_iff R_66ᵐᵒᵖ).mpr P_70_right_R_66
  have hA1 : ∀ X : ModuleCat.{0} R_66ᵐᵒᵖ, HasProjectiveDimensionLT X 2 := fun X =>
    (globalDimension_le_iff R_66ᵐᵒᵖ 1).mp (by simpa using h66) X
  refine le_antisymm ?_ ?_
  · refine (TriGlDim.globalDimension_le_of_principal (A := R_66ᵐᵒᵖ) (B := ℤ)
      (N := R_126N prm) 1 (fun X => haveI := hA1 X; hasProjectiveDimensionLT_of_ge _ 2 3 (by norm_num))
      (fun β => hA1 _) (fun Y => IsPrincipalIdealRing.principal Y)
      (fun β hβ b hb => (mul_eq_zero.mp hb).resolve_right hβ)
      (fun β hβ n hn => eq_zero_of_zsmul_eq_zero prm hβ hn)).trans ?_
    norm_num
  · refine TriGlDim.two_le_globalDimension_of_not_projective fun hP => ?_
    have : IsDomain R_66 := R_66_isDomain
    obtain ⟨m, hmM, hm0⟩ := exists_mem_M prm
    refine mk_one_ne_zero prm (TriGlDim.eq_zero_of_smul_eq_zero_of_projective hm0 ?_)
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
    exact hmM

end R_126

open R_126 R_126 in
/-- **DART's `DIM_000004` for `RING_000126`, right: `2`.** -/
@[dart_ring_fact]
theorem R_126_globalDimension_op_eq (prm : R_126.Param) :
    globalDimension.{0} (R_126 prm)ᵐᵒᵖ = 2 := by
  rw [globalDimension_eq_of_ringEquiv (RingEquiv.op (toTri prm)),
    globalDimension_eq_of_ringEquiv (opTri prm)]
  exact triOp_globalDimension_eq prm

/-- **DART's `DIM_000005` for `RING_000126`: `2`.**  `R_126` is right Noetherian, so its weak
global dimension is its right global dimension. -/
@[dart_ring_fact]
theorem R_126_weakGlobalDim_op_eq (prm : R_126.Param) :
    weakGlobalDim (R_126 prm)ᵐᵒᵖ = 2 := by
  have : IsNoetherianRing (R_126 prm)ᵐᵒᵖ := P_64_right_R_126 prm
  rw [← globalDimension_eq_weakGlobalDim, R_126_globalDimension_op_eq]

section
open R_126 in
/-- **DART's `DIM_000006` for `RING_000126`**, right: uniform dimension `2`, for every maximal
right ideal `M` of the Weyl algebra. -/
@[dart_ring_fact]
theorem R_126_udim_op_eq (prm : R_126.Param) : udim (R_126 prm)ᵐᵒᵖ (R_126 prm)ᵐᵒᵖ = 2 := by
  rw [udim_ringEquiv (RingEquiv.op (toTri prm))]
  exact UDC.Tri.udim_op_eq_two (A := ℤ) (B := R_66) (N := R_126N prm) isUniform_S_op
    (isUniform_N prm) fun a ha => int_smul_ne_zero prm ha
end

end DartLean
