module

public import DartLean.RingProperties.P_13.Def
public import DartLean.Slop.Regular.StableRange
public import DartLean.Slop.Regular.GoodearlBergmanRegular
public import DartLean.Slop.Rings.R_81.Def

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000081` is unit-regular

Goodearl, *Von Neumann Regular Rings* (Pitman 1979), Example 5.12, pp. 54–56: the ring
`Q = R + J ⊆ End_F(K)` is unit-regular.  Goodearl goes through his Lemma 4.15; the argument
formalized here is a direct one that uses the same two ingredients (units of `Q` with every
nonzero value of `ψ`, and the finite-dimensionality of `J`), but no idempotent calculus:

1. **Every nonzero `a ∈ K` is `ψ` of a unit of `Q`** (Goodearl's "claim").  Write
   `a = tᵏ · a₀` with `k = ord a` and `ord a₀ = 0`.  Multiplication by a monomial `tᵏ` is an
   automorphism of `K` that lies in `Q` (it differs from `mulSplit tᵏ ∈ R` by a map with range in
   the finite-dimensional window `t^{-|k|}T ∩ span{tⁱ | i < |k|}`, killing `T`), and `mulSplit` is
   multiplicative on `T = F[[t]]`, so `mulSplit a₀` is a unit with inverse `mulSplit a₀⁻¹`.
2. **An element `x ∈ Q` with `x − c` in `J` (`c ∈ {0, 1}`) is unit-regular in `Q`.**  Choose a
   finite-dimensional `M ⊇ range (x − c)` and a complement `D` of `M` with
   `tᴺT ⊆ D ⊆ ker (x − c)`.  Then `x = x|_M ⊕ c`; a unit `u₀` of the finite-dimensional
   `End_F(M)` with `x|_M u₀ x|_M = x|_M` (`isUnitRegular_moduleEnd`) extends by the identity on
   `D` to a unit `u = u₀ ⊕ 1` with `u − 1 ∈ J`, and `x u x = x`.
3. For `x ∈ Q`: if `ψ x = 0` then `x ∈ J` (case `c = 0`); otherwise pick a unit `w` with
   `ψ w = ψ x`, so `ψ (x w⁻¹) = 1`, i.e. `x w⁻¹ − 1 ∈ J` (case `c = 1`), and a unit that works for
   `x w⁻¹` times `w⁻¹` works for `x`.
-/

namespace R_81

open GoodearlBergman

variable {F : Type u} [Field F]

/-! ## Step 1: every nonzero value of `ψ` is attained by a unit of `Q` -/

theorem mulLin_mul (a b : K F) : mulLin a * mulLin b = mulLin (a * b) :=
  LinearMap.ext fun z => by simp only [mul_apply_eq_comp, mulLin_apply, mul_assoc]

theorem mulLin_one : mulLin (1 : K F) = 1 :=
  LinearMap.ext fun z => by simp only [mulLin_apply, one_mul, one_apply_eq_self]

theorem isR2At_mulLin (b : K F) : IsR2At (mulLin b) b 1 :=
  ⟨one_pos, fun _ _ => rfl, fun y => by rw [mulLin_apply, sub_self]; exact Submodule.zero_mem _⟩

/-- An element of `R₂` with `ψ = a` lies in `Q` as soon as it differs from `mulSplit a` by a map of
finite rank. -/
theorem mem_Qsub_of_isR2At {x : E F} {a : K F} {n : ℤ} (hx : IsR2At x a n)
    (hfd : FiniteDimensional F (LinearMap.range (x - mulSplit F a))) : x ∈ Qsub F := by
  obtain ⟨hn, h1, -⟩ := hx
  obtain ⟨hm, h2, -⟩ := mulSplit_isR2At (F := F) a
  have hJ : IsJ (x - mulSplit F a) := by
    refine ⟨hfd, max n (max 1 (-a.order)), by omega, fun y hy => ?_⟩
    rw [LinearMap.sub_apply, h1 y (Tge_antitone (le_max_left _ _) hy),
      h2 y (Tge_antitone (le_max_right _ _) hy), sub_self]
  exact ⟨mulSplit F a, mulSplit_mem_Rsub a, _, hJ, by abel⟩

theorem single_mul_mem_Tlt {w : K F} {c : ℤ} (k : ℤ) (hw : w ∈ Tlt F c) :
    HahnSeries.single k (1 : F) * w ∈ Tlt F (c + k) := by
  intro i hi
  rw [show i = (i - k) + k by ring, HahnSeries.coeff_single_mul_add, one_mul]
  exact hw _ (by omega)

/-- Multiplication by a monomial `tᵏ` lies in `Q`: it differs from `mulSplit tᵏ` by a map with
range in the window `[-|k|, |k|)`. -/
theorem mulLin_single_mem_Qsub (k : ℤ) : mulLin (HahnSeries.single k (1 : F)) ∈ Qsub F := by
  set b : K F := HahnSeries.single k 1 with hb
  refine mem_Qsub_of_isR2At (isR2At_mulLin b) ?_
  have hle : LinearMap.range (mulLin b - mulSplit F b) ≤ Tge F (-|k|) ⊓ Tlt F |k| := by
    rintro _ ⟨z, rfl⟩
    have hrw : (mulLin b - mulSplit F b) z
        = (b * projV F z - projV F (b * projV F z)) + projV F (b * (z - projV F z)) := by
      rw [LinearMap.sub_apply, mulLin_apply, mulSplit_apply,
        show b * z = b * (z - projV F z) + b * projV F z by ring]
      ring
    rw [hrw]
    have hpz : projV F z ∈ Tlt F 0 := trunc_mem_Tlt 0 z
    have hb1 : b * projV F z ∈ Tlt F |k| :=
      Tlt_monotone (by rw [zero_add]; exact le_abs_self k) (single_mul_mem_Tlt k hpz)
    have hb2 : b * (z - projV F z) ∈ Tge F (-|k|) :=
      Tge_antitone (by have := neg_abs_le k; omega)
        (mul_mem_Tge (single_mem_Tge k) (sub_projV_mem_T z))
    refine ⟨Submodule.add_mem _ (Tge_antitone (by simp) (sub_projV_mem_T _))
      (projV_mem_Tge hb2), Submodule.add_mem _ (Submodule.sub_mem _ hb1
        (Tlt_monotone (abs_nonneg k) (trunc_mem_Tlt 0 _)))
        (Tlt_monotone (abs_nonneg k) (trunc_mem_Tlt 0 _))⟩
  have := finiteDimensional_Tge_inf_Tlt (F := F) (-|k|) |k|
  exact Submodule.finiteDimensional_of_le hle

theorem mulSplit_apply_of_mem_T {a : K F} (ha : a ∈ Tge F 0) (z : K F) :
    mulSplit F a z = a * (z - projV F z) + projV F (a * projV F z) := by
  have h : a * (z - projV F z) ∈ Tge F 0 := by
    simpa using mul_mem_Tge ha (sub_projV_mem_T z)
  rw [mulSplit_apply, projV_eq_zero_of_mem_T h, sub_zero]

/-- `mulSplit` is multiplicative on `T = F[[t]]`. -/
theorem mulSplit_mul {a b : K F} (ha : a ∈ Tge F 0) (hb : b ∈ Tge F 0) :
    mulSplit F a * mulSplit F b = mulSplit F (a * b) := by
  have hab : a * b ∈ Tge F 0 := by simpa using mul_mem_Tge ha hb
  refine LinearMap.ext fun z => ?_
  rw [mul_apply_eq_comp, mulSplit_apply_of_mem_T hb, mulSplit_apply_of_mem_T ha,
    mulSplit_apply_of_mem_T hab]
  have hbT : b * (z - projV F z) ∈ Tge F 0 := by
    simpa using mul_mem_Tge hb (sub_projV_mem_T z)
  have haT : a * (b * projV F z - projV F (b * projV F z)) ∈ Tge F 0 := by
    simpa using mul_mem_Tge ha (sub_projV_mem_T (b * projV F z))
  have hpw : projV F (b * (z - projV F z) + projV F (b * projV F z))
      = projV F (b * projV F z) := by
    rw [map_add, projV_eq_zero_of_mem_T hbT, projV_eq_self_of_mem_V (projV_mem_V _), zero_add]
  have hsplit : a * b * projV F z = a * projV F (b * projV F z)
      + a * (b * projV F z - projV F (b * projV F z)) := by ring
  have hpab : projV F (a * b * projV F z) = projV F (a * projV F (b * projV F z)) := by
    rw [hsplit, map_add, projV_eq_zero_of_mem_T haT, add_zero]
  rw [hpw, hpab]
  ring

theorem mulSplit_one : mulSplit F (1 : K F) = 1 := by
  refine LinearMap.ext fun z => ?_
  rw [mulSplit_apply_of_mem_T one_mem_T, one_mul, one_mul,
    projV_eq_self_of_mem_V (projV_mem_V _), one_apply_eq_self]
  ring

/-- **Step 1** (Goodearl's claim, p. 55): every nonzero `a ∈ K` is `ψ` of a unit of `Q`. -/
theorem exists_unit_psiQ {a : K F} (ha : a ≠ 0) : ∃ w : (↥(Qsub F))ˣ, psiQ F w = a := by
  set k : ℤ := a.order with hk
  set a₀ : K F := HahnSeries.single (-k) 1 * a with ha₀
  have ha₀T : a₀ ∈ Tge F 0 := by
    have := mul_mem_Tge (single_mem_Tge (F := F) (-k)) (self_mem_Tge_order a)
    rwa [← hk, neg_add_cancel] at this
  have ha₀ne : a₀ ≠ 0 := mul_ne_zero (by simp) ha
  have h0 : a₀.orderTop = 0 := by
    rw [ha₀, HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero,
      orderTop_eq_order ha, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
  have h1 : a₀⁻¹.orderTop = 0 := by
    have := congrArg HahnSeries.orderTop (mul_inv_cancel₀ ha₀ne)
    rwa [HahnSeries.orderTop_mul, h0, zero_add, HahnSeries.orderTop_one] at this
  have ha₀iT : a₀⁻¹ ∈ Tge F 0 := mem_Tge_iff_orderTop.mpr (by rw [h1]; rfl)
  let wm : (↥(Qsub F))ˣ :=
    { val := ⟨mulLin (HahnSeries.single k 1), mulLin_single_mem_Qsub k⟩
      inv := ⟨mulLin (HahnSeries.single (-k) 1), mulLin_single_mem_Qsub (-k)⟩
      val_inv := Subtype.ext (by
        change mulLin _ * mulLin _ = (1 : E F)
        rw [mulLin_mul, HahnSeries.single_mul_single, add_neg_cancel, one_mul,
          HahnSeries.single_zero_one, mulLin_one])
      inv_val := Subtype.ext (by
        change mulLin _ * mulLin _ = (1 : E F)
        rw [mulLin_mul, HahnSeries.single_mul_single, neg_add_cancel, one_mul,
          HahnSeries.single_zero_one, mulLin_one]) }
  let ws : (↥(Qsub F))ˣ :=
    { val := ⟨mulSplit F a₀, Rsub_le_Qsub (mulSplit_mem_Rsub a₀)⟩
      inv := ⟨mulSplit F a₀⁻¹, Rsub_le_Qsub (mulSplit_mem_Rsub a₀⁻¹)⟩
      val_inv := Subtype.ext (by
        change mulSplit F _ * mulSplit F _ = (1 : E F)
        rw [mulSplit_mul ha₀T ha₀iT, mul_inv_cancel₀ ha₀ne, mulSplit_one])
      inv_val := Subtype.ext (by
        change mulSplit F _ * mulSplit F _ = (1 : E F)
        rw [mulSplit_mul ha₀iT ha₀T, inv_mul_cancel₀ ha₀ne, mulSplit_one]) }
  refine ⟨wm * ws, ?_⟩
  rw [Units.val_mul, map_mul]
  change psi (mulLin (HahnSeries.single k 1)) * psi (mulSplit F a₀) = a
  rw [psi_eq (isR2At_mulLin _), psi_mulSplit, ha₀, ← mul_assoc, HahnSeries.single_mul_single,
    add_neg_cancel, one_mul, HahnSeries.single_zero_one, one_mul]

/-! ## Step 2: the finite-dimensional reduction -/

/-- A variant of `exists_end_eq_id_on_of_disjoint` that also records that the endomorphism takes
values in `U`. -/
theorem exists_proj_of_disjoint {U D : Submodule F (K F)} (h : Disjoint U D) :
    ∃ π : E F, (∀ u ∈ U, π u = u) ∧ (∀ d ∈ D, π d = 0) ∧ ∀ y, π y ∈ U := by
  set m : U →ₗ[F] (K F ⧸ D) := D.mkQ ∘ₗ U.subtype with hm
  have hker : LinearMap.ker m = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨y, hy⟩ hzero
    have : y ∈ D := by
      have : D.mkQ y = 0 := hzero
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    exact Subtype.ext (h.le_bot ⟨hy, this⟩)
  obtain ⟨L, hL⟩ := m.exists_leftInverse_of_injective hker
  refine ⟨U.subtype ∘ₗ L ∘ₗ D.mkQ, fun y hy => ?_, fun d hd => ?_, fun y => ?_⟩
  · have : L (m ⟨y, hy⟩) = ⟨y, hy⟩ := LinearMap.congr_fun hL ⟨y, hy⟩
    simpa [hm] using congrArg (Subtype.val) this
  · have : D.mkQ d = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hd
    simp [this]
  · simp

/-- **The splitting.**  For `j ∈ J` there are a finite-dimensional `M ⊇ range j` and a complement
`D` of `M` with `tᴺT ⊆ D ⊆ ker j` for some `N > 0`. -/
theorem exists_split {j : E F} (hj : IsJ j) :
    ∃ (M D : Submodule F (K F)) (N : ℤ), FiniteDimensional F M ∧ IsCompl M D ∧
      LinearMap.range j ≤ M ∧ D ≤ LinearMap.ker j ∧ 0 < N ∧ Tge F N ≤ D := by
  obtain ⟨hfd, n, hn, hkill⟩ := hj
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker j)
  have hCfd : FiniteDimensional F C :=
    LinearEquiv.finiteDimensional
      ((Submodule.quotientEquivOfIsCompl (LinearMap.ker j) C hC).symm ≪≫ₗ j.quotKerEquivRange).symm
  set M : Submodule F (K F) := LinearMap.range j ⊔ C with hM
  have hMfd : FiniteDimensional F M := Submodule.finiteDimensional_sup _ _
  obtain ⟨N₀, hN₀, hdisj₀⟩ := exists_Tge_disjoint M
  set N : ℤ := max N₀ n with hN
  have hTL : Tge F N ≤ LinearMap.ker j := fun y hy =>
    LinearMap.mem_ker.mpr (hkill y (Tge_antitone (le_max_right _ _) hy))
  set Z : Submodule F (K F) := M ⊓ LinearMap.ker j with hZ
  have hZT : Disjoint Z (Tge F N) :=
    Disjoint.mono inf_le_left (Tge_antitone (le_max_left _ _)) hdisj₀
  obtain ⟨π, hπZ, hπT, hπmem⟩ := exists_proj_of_disjoint hZT
  have hππ : ∀ y, π (π y) = π y := fun y => hπZ _ (hπmem y)
  set D : Submodule F (K F) := LinearMap.ker j ⊓ LinearMap.ker π with hD
  refine ⟨M, D, N, hMfd, ⟨?_, ?_⟩, le_sup_left, inf_le_left, by omega,
    le_inf hTL fun y hy => LinearMap.mem_ker.mpr (hπT y hy)⟩
  · rw [Submodule.disjoint_def]
    intro z hzM hzD
    have hz : z ∈ Z := ⟨hzM, hzD.1⟩
    rw [← hπZ z hz]
    exact LinearMap.mem_ker.mp hzD.2
  · rw [codisjoint_iff, eq_top_iff]
    intro z _
    have hz : z ∈ LinearMap.ker j ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨l, hl, c, hc, rfl⟩ := Submodule.mem_sup.mp hz
    have hπl : π l ∈ Z := hπmem l
    have hrw : l + c = (c + π l) + (l - π l) := by abel
    rw [hrw]
    refine Submodule.add_mem_sup (Submodule.add_mem _ (Submodule.mem_sup_right hc) hπl.1) ?_
    refine ⟨Submodule.sub_mem _ hl hπl.2, ?_⟩
    change π (l - π l) = 0
    rw [map_sub, hππ, sub_self]

section Ext

variable {M D : Submodule F (K F)} (h : IsCompl M D)

/-- `g ⊕ a` on `K = M ⊕ D`: `g` on `M`, the scalar `a` on `D`. -/
noncomputable def ext2 (g : Module.End F M) (a : F) : E F :=
  M.subtype ∘ₗ g ∘ₗ M.projectionOnto D h + a • (1 - M.projection D h)

theorem ext2_apply (g : Module.End F M) (a : F) (z : K F) :
    ext2 h g a z = (g (M.projectionOnto D h z) : K F) + a • (z - M.projection D h z) := by
  simp [ext2]

theorem ext2_mul (g g' : Module.End F M) (a a' : F) :
    ext2 h g a * ext2 h g' a' = ext2 h (g * g') (a * a') := by
  refine LinearMap.ext fun z => ?_
  have h1 : ∀ w : M, M.projectionOnto D h (w : K F) = w :=
    fun w => Submodule.projectionOnto_apply_left h w
  have h2 : ∀ y : K F, M.projectionOnto D h (y - M.projection D h y) = 0 := fun y =>
    (Submodule.projectionOnto_apply_eq_zero_iff h).mpr (Submodule.sub_projection_mem h y)
  have h3 : ∀ w : M, M.projection D h (w : K F) = w := fun w =>
    (Submodule.projection_eq_self_iff h _).mpr w.property
  have h4 : ∀ y : K F, M.projection D h (y - M.projection D h y) = 0 := fun y => by
    rw [Submodule.projection_apply, h2]; rfl
  rw [mul_apply_eq_comp, ext2_apply, ext2_apply, ext2_apply, map_add, map_smul, h1, h2,
    smul_zero, add_zero, map_add, map_smul, h3, h4, smul_zero, add_zero]
  simp only [mul_apply_eq_comp, mul_smul]
  abel_nf

theorem ext2_one : ext2 h 1 1 = 1 := by
  refine LinearMap.ext fun z => ?_
  rw [ext2_apply, one_smul, one_apply_eq_self, one_apply_eq_self,
    Submodule.coe_projectionOnto_apply]
  abel

theorem isJ_ext2_sub_one [FiniteDimensional F M] {N : ℤ} (hN : 0 < N) (hND : Tge F N ≤ D)
    (g : Module.End F M) : IsJ (ext2 h g 1 - 1) := by
  refine ⟨?_, N, hN, fun y hy => ?_⟩
  · have hle : LinearMap.range (ext2 h g 1 - 1) ≤ M := by
      rintro _ ⟨z, rfl⟩
      rw [LinearMap.sub_apply, ext2_apply, one_smul, one_apply_eq_self]
      have : (g (M.projectionOnto D h z) : K F) + (z - M.projection D h z) - z
          = (g (M.projectionOnto D h z) : K F) - M.projection D h z := by abel
      rw [this]
      exact Submodule.sub_mem _ (g _).property (Submodule.projection_apply_mem h z)
    exact Submodule.finiteDimensional_of_le hle
  · have hyD : y ∈ D := hND hy
    have h0 : M.projectionOnto D h y = 0 :=
      (Submodule.projectionOnto_apply_eq_zero_iff h).mpr hyD
    have h0' : M.projection D h y = 0 := by rw [Submodule.projection_apply, h0]; rfl
    rw [LinearMap.sub_apply, ext2_apply, h0, h0', map_zero, one_smul, one_apply_eq_self]
    simp

end Ext

/-- **Step 2.** If `x − c ∈ J` for an idempotent scalar `c`, there is an automorphism `u` of `K`
with `u − 1`, `u⁻¹ − 1 ∈ J` and `x u x = x`. -/
theorem exists_unit_of_isJ_sub {x : E F} {c : F} (hc : c * c = c) (hj : IsJ (x - c • 1)) :
    ∃ u v : E F, u * v = 1 ∧ v * u = 1 ∧ IsJ (u - 1) ∧ IsJ (v - 1) ∧ x * u * x = x := by
  obtain ⟨M, D, N, hMfd, h, hrange, hker, hN, hND⟩ := exists_split hj
  have hxM : ∀ m ∈ M, x m ∈ M := by
    intro m hm
    have : x m = (x - c • 1) m + c • m := by simp
    rw [this]
    exact Submodule.add_mem _ (hrange (LinearMap.mem_range_self _ m)) (Submodule.smul_mem _ _ hm)
  have hxD : ∀ d ∈ D, x d = c • d := by
    intro d hd
    have h0 : (x - c • 1) d = 0 := hker hd
    simpa [sub_eq_zero] using h0
  set x₀ : Module.End F M := x.restrict hxM with hx₀
  obtain ⟨u₀, hu₀⟩ := isUnitRegular_moduleEnd F M x₀
  have hx : x = ext2 h x₀ c := by
    refine LinearMap.ext fun z => ?_
    rw [ext2_apply]
    have hz : z = M.projection D h z + (z - M.projection D h z) := by abel
    conv_lhs => rw [hz, map_add]
    rw [hxD _ (Submodule.sub_projection_mem h z)]
    rfl
  refine ⟨ext2 h (u₀ : Module.End F M) 1, ext2 h (↑u₀⁻¹ : Module.End F M) 1, ?_, ?_,
    isJ_ext2_sub_one h hN hND _, isJ_ext2_sub_one h hN hND _, ?_⟩
  · rw [ext2_mul, Units.mul_inv, one_mul, ext2_one]
  · rw [ext2_mul, Units.inv_mul, one_mul, ext2_one]
  · rw [hx, ext2_mul, ext2_mul, ← hu₀, mul_one, hc]

/-! ## Step 3: unit-regularity of `Q` -/

theorem exists_unit_of_isJ_sub_Qsub (y : ↥(Qsub F)) {c : F} (hc : c * c = c)
    (hj : IsJ ((y : E F) - c • 1)) : ∃ u : (↥(Qsub F))ˣ, y = y * u * y := by
  obtain ⟨u, v, huv, hvu, hu, hv, hxux⟩ := exists_unit_of_isJ_sub hc hj
  have memu : u ∈ Qsub F := by
    simpa using add_mem (one_mem (Qsub F)) (mem_Qsub_of_isJ hu)
  have memv : v ∈ Qsub F := by
    simpa using add_mem (one_mem (Qsub F)) (mem_Qsub_of_isJ hv)
  exact ⟨⟨⟨u, memu⟩, ⟨v, memv⟩, Subtype.ext huv, Subtype.ext hvu⟩, Subtype.ext hxux.symm⟩

variable (F) in
/-- **Goodearl, Example 5.12: `Q = R + J` is unit-regular.** -/
theorem isUnitRegular_Qsub : ∀ y : ↥(Qsub F), ∃ u : (↥(Qsub F))ˣ, y = y * u * y := by
  intro y
  by_cases h0 : psiQ F y = 0
  · exact exists_unit_of_isJ_sub_Qsub y (c := 0) (by simp)
      (by simpa using isJ_of_mem_Qsub_of_psi_eq_zero y.property h0)
  · obtain ⟨w, hw⟩ := exists_unit_psiQ h0
    set y' : ↥(Qsub F) := y * ↑w⁻¹ with hy'
    have hpsi : psiQ F (y' - 1) = 0 := by
      rw [map_sub, map_mul, map_units_inv, hw, mul_inv_cancel₀ h0, map_one, sub_self]
    have hJ : IsJ ((y' : E F) - (1 : F) • 1) := by
      simpa using isJ_of_mem_Qsub_of_psi_eq_zero (y' - 1).property hpsi
    obtain ⟨u, hu⟩ := exists_unit_of_isJ_sub_Qsub y' (one_mul 1) hJ
    refine ⟨w⁻¹ * u, ?_⟩
    calc y = y' * ↑w := by simp [hy', mul_assoc]
      _ = (y' * ↑u * y') * ↑w := by rw [← hu]
      _ = y * ↑(w⁻¹ * u) * y := by
        simp only [hy', Units.val_mul, mul_assoc, Units.inv_mul, mul_one]

end R_81

/-- **`PROP_000013` ("unit regular") holds for `RING_000081`** — the fact the ring is named for:
Goodearl, *Von Neumann Regular Rings*, Example 5.12, pp. 54–56, *"There exists a unit-regular
ring `Q` with a regular subring `R` which is not unit-regular."*  Proof:
`R_81.isUnitRegular_Qsub` (see the module docstring for the route). -/
@[dart_ring_property]
theorem P_13_R_81 (prm : R_81.Param.{u}) : P_13 (R_81 prm) :=
  R_81.isUnitRegular_Qsub (F_81 prm)

end DartLean
