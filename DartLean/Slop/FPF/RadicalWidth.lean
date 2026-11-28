module

public import DartLean.Slop.ChainConditions.GoldieDimension
public import DartLean.Slop.FPF.BiregularTop
public import DartLean.Slop.FPF.FPFRegularSelfInjective
public import DartLean.Slop.FPF.FPFQuotientDenoms
public import DartLean.Slop.Radicals.JacobsonIdempotent
public import DartLean.Slop.Regular.MatrixSemiregular
public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.Slop.RingProperties.P_79.Meta

/-! # Defect idempotents and finite uniform dimension of the radical

In the left-module orientation, all shifts of a one-sided inverse defect give
independent submodules of the left Jacobson radical. Finite width forces the
radical to kill the defect ideal on the left, supplying idempotent lifts over
that ideal.
-/

@[expose] public section

namespace DartLean.FPFRadicalWidth

open FPFRegular MulOpposite

universe u

variable {R : Type u} [Ring R]

local notation "J" => Ring.jacobson R
local notation "π" => Ideal.Quotient.mk (Ring.jacobson R)

/-- A two-sided ideal of finite left uniform dimension kills any inverse-pair defect
whose right multiplication image lands in that ideal. -/
theorem mul_defect_eq_zero_of_mem {I : Ideal R} [I.IsTwoSided]
    (hwidth : HasFiniteUniformDimension R I) {x y a : R} (hxy : x * y = 1)
    (ha : a * (1 - y * x) ∈ I) : a * (1 - y * x) = 0 := by
  classical
  let E := shiftIdem x y
  let f (n : ℕ) : Submodule R I :=
    LinearMap.ker ((LinearMap.mulRight R (1 - E n)).comp I.subtype)
  have hmem (n : ℕ) (b : I) : b ∈ f n ↔ (b : R) * E n = b := by
    change _ * (1 - E n) = 0 ↔ _
    change (b : R) * (1 - E n) = 0 ↔ _
    rw [mul_sub, mul_one, sub_eq_zero, eq_comm]
  by_contra hne
  apply hwidth
  refine ⟨f, fun n => ?_, fun n => ?_⟩
  · let b : I := ⟨a * (1 - y * x) * x ^ n, I.mul_mem_right _ ha⟩
    have hb : b ∈ f n := (hmem n b).2 (by
      change a * (1 - y * x) * x ^ n * shiftIdem x y n = a * (1 - y * x) * x ^ n
      unfold shiftIdem
      rw [show a * (1 - y * x) * x ^ n * (y ^ n * (1 - y * x) * x ^ n) =
        a * (1 - y * x) * (x ^ n * y ^ n) * (1 - y * x) * x ^ n by noncomm_ring,
        pow_mul_pow_eq_one _ hxy, mul_one, mul_assoc a, (one_sub_mul_idem hxy).eq])
    have hb0 : b ≠ 0 := by
      intro hb0
      have hz : a * (1 - y * x) * x ^ n = 0 := congrArg Subtype.val hb0
      apply hne
      calc
        a * (1 - y * x) = a * (1 - y * x) * (x ^ n * y ^ n) := by
          rw [pow_mul_pow_eq_one _ hxy, mul_one]
        _ = 0 := by rw [← mul_assoc, hz, zero_mul]
    intro hbot
    apply hb0
    simpa [hbot] using hb
  · rw [disjoint_iff_inf_le]
    intro b hb
    have hkill : (⨆ k ≠ n, f k) ≤
        LinearMap.ker ((LinearMap.mulRight R (E n)).comp I.subtype) := by
      refine iSup₂_le fun k hkn j hj => LinearMap.mem_ker.mpr ?_
      change (j : R) * E n = 0
      rw [← (hmem k j).mp hj, mul_assoc, shiftIdem_mul_shiftIdem hxy hkn, mul_zero]
    have hz := LinearMap.mem_ker.mp (hkill hb.2)
    change (b : R) * E n = 0 at hz
    rw [(hmem n b).mp hb.1] at hz
    have hb0 : b = 0 := Subtype.ext hz
    simp [hb0]

/-- Finite left uniform dimension of the radical forces it to annihilate inverse-pair defects. -/
theorem mul_defect_eq_zero (hwidth : HasFiniteUniformDimension R (J : Ideal R))
    {x y : R} (hxy : x * y = 1) (a : R) (ha : a ∈ J) : a * (1 - y * x) = 0 :=
  mul_defect_eq_zero_of_mem hwidth hxy ((Ring.jacobson R).mul_mem_right _ ha)

/-- The right-width form of radical annihilation for an inverse-pair defect. -/
theorem defect_mul_eq_zero
    (hwidth : HasFiniteUniformDimension Rᵐᵒᵖ (Ring.jacobson Rᵐᵒᵖ : Ideal Rᵐᵒᵖ))
    {x y : R} (hxy : x * y = 1) (a : R) (ha : a ∈ J) : (1 - y * x) * a = 0 := by
  have hxy' : op y * op x = 1 := by rw [← op_mul, hxy, op_one]
  have ha' : op a ∈ Ring.jacobson Rᵐᵒᵖ :=
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr ha
  have hz := congrArg unop (mul_defect_eq_zero hwidth hxy' (op a) ha')
  simpa [unop_mul] using hz

/-- An inverse pair in the Jacobson top lifts to an inverse pair in the ring. -/
theorem exists_lifts_mul_eq_one {a b : R ⧸ J} (hab : a * b = 1) :
    ∃ x y : R, π x = a ∧ π y = b ∧ x * y = 1 := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective b
  have hJ : 1 - x * y ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hx, hy, hab, sub_self]
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_mem_jacobson hJ
  rw [sub_sub_cancel] at hu
  have huπ : π (u : R) = 1 := by rw [hu, map_mul, hx, hy, hab]
  have hinv : π (↑u⁻¹ : R) = 1 := by
    have h := congrArg π (Units.inv_mul u)
    rwa [map_mul, huπ, mul_one, map_one] at h
  refine ⟨(↑u⁻¹ : R) * x, y, by rw [map_mul, hinv, hx, one_mul], hy, ?_⟩
  rw [mul_assoc, ← hu, Units.inv_mul]

/-- An idempotent in the generated top ideal has an idempotent lift in the original
generated ideal whenever the radical annihilates its generator. -/
theorem exists_idempotent_lift_in_Igen {e : R} (he : ∀ j ∈ J, j * e = 0)
    {q : R ⧸ J} (hq : IsIdempotentElem q) (hqI : q ∈ FPFBireg.Igen (π e)) :
    ∃ p ∈ FPFBireg.Igen e, IsIdempotentElem p ∧ π p = q ∧ ∀ j ∈ J, j * p = 0 := by
  obtain ⟨a, ha, haπ⟩ := FPFBireg.exists_preimage_Igen e hqI
  have hkill_gen {a : R} (ha : a ∈ FPFBireg.Igen e) : ∀ j ∈ J, j * a = 0 := by
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, rfl⟩ := hz
      intro j hj
      rw [← mul_assoc, he j hj, zero_mul]
    | zero => intro j _; rw [mul_zero]
    | add z w _ _ hz hw =>
      intro j hj
      rw [mul_add, hz j hj, hw j hj, zero_add]
    | smul b z _ hz =>
      intro j hj
      rw [smul_eq_mul, ← mul_assoc, hz _ ((Ring.jacobson R).mul_mem_right _ hj)]
  have hkill := hkill_gen ha
  have hJ : a * a - a ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, haπ, hq.eq, sub_self]
  have hcube : a * a * a = a * a := by
    have hz := hkill _ hJ
    rw [sub_mul, sub_eq_zero] at hz
    exact hz
  refine ⟨a * a, (FPFBireg.Igen e).smul_mem a ha, ?_, ?_, ?_⟩
  · change a * a * (a * a) = a * a
    rw [← mul_assoc, hcube, hcube]
  · rw [map_mul, haπ, hq.eq]
  · intro j hj
    rw [← mul_assoc, hkill j hj, zero_mul]

/-- Finite radical width supplies relative lifting on the top ideal generated by
any inverse-pair defect. -/
theorem exists_idempotent_lift_in_defect_ideal (hwidth : HasFiniteUniformDimension R (J : Ideal R))
    {x y : R} (hxy : x * y = 1)
    {q : R ⧸ J} (hq : IsIdempotentElem q) (hqI : q ∈ FPFBireg.Igen (π (1 - y * x))) :
    ∃ p ∈ FPFBireg.Igen (1 - y * x), IsIdempotentElem p ∧ π p = q ∧ ∀ j ∈ J, j * p = 0 :=
  exists_idempotent_lift_in_Igen (mul_defect_eq_zero hwidth hxy) hq hqI

/-- A central idempotent in the defect ideal lifts to an idempotent killed by the radical
on the left. The corner-directed cross term also vanishes in the original ring. -/
theorem exists_lift_of_central_in_Igen {e : R} (he : ∀ j ∈ J, j * e = 0)
    {c : R ⧸ J} (hc : IsIdempotentElem c) (hcI : c ∈ FPFBireg.Igen (π e))
    (hcomm : ∀ z : R ⧸ J, Commute c z) :
    ∃ p : R, IsIdempotentElem p ∧ π p = c ∧ (∀ j ∈ J, j * p = 0) ∧
      ∀ r : R, (1 - p) * r * p = 0 := by
  obtain ⟨p, -, hp, hpπ, hJ⟩ := exists_idempotent_lift_in_Igen he hc hcI
  refine ⟨p, hp, hpπ, hJ, fun r => ?_⟩
  have hz : (1 - p) * r * p ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul, map_sub, map_one, hpπ,
      mul_assoc, ← (hcomm (π r)).eq, ← mul_assoc, sub_mul, one_mul, hc.eq, sub_self, zero_mul]
  have h := hJ _ hz
  rwa [mul_assoc ((1 - p) * r), hp.eq] at h

/-- Finite radical width supplies the annihilation needed to extract a central corner. -/
theorem exists_lift_of_central_in_defect_ideal (hwidth : HasFiniteUniformDimension R (J : Ideal R))
    {x y : R} (hxy : x * y = 1)
    {c : R ⧸ J} (hc : IsIdempotentElem c) (hcI : c ∈ FPFBireg.Igen (π (1 - y * x)))
    (hcomm : ∀ z : R ⧸ J, Commute c z) :
    ∃ p : R, IsIdempotentElem p ∧ π p = c ∧ (∀ j ∈ J, j * p = 0) ∧
      ∀ r : R, (1 - p) * r * p = 0 :=
  exists_lift_of_central_in_Igen (mul_defect_eq_zero hwidth hxy) hc hcI hcomm

/-- If the radical kills an idempotent on the left, its corner is already
isomorphic to the corresponding corner of the Jacobson top. -/
noncomputable def cornerEquivQuotientCorner {p : R} (hp : IsIdempotentElem p)
    (hJ : ∀ j ∈ J, j * p = 0) : hp.Corner ≃+* (hp.map π).Corner :=
  RingEquiv.ofBijective (Corner.quotHom hp) ⟨by
    intro x y hxy
    apply Subtype.ext
    have hxyπ : π x.val = π y.val := congrArg Subtype.val hxy
    have hmem : x.val - y.val ∈ J := Ideal.Quotient.eq.mp hxyπ
    apply sub_eq_zero.mp
    have h := hJ _ hmem
    rwa [sub_mul, Corner.val_mul hp x, Corner.val_mul hp y] at h,
    Corner.quotHom_surjective hp⟩

private theorem proj_val_eq_mul {p : R} (hp : IsIdempotentElem p)
    (hcross : ∀ r : R, (1 - p) * r * p = 0) (r : R) :
    (Corner.proj hp r).val = r * p := by
  have h := hcross r
  rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h
  exact h.symm

/-- The corner projection is multiplicative when the indicated cross term vanishes. -/
def cornerProjection {p : R} (hp : IsIdempotentElem p)
    (hcross : ∀ r : R, (1 - p) * r * p = 0) : R →+* hp.Corner where
  toFun := Corner.proj hp
  map_zero' := Corner.proj_zero hp
  map_add' := Corner.proj_add hp
  map_one' := Subtype.ext (by rw [proj_val_eq_mul hp hcross, one_mul]; rfl)
  map_mul' a b := Subtype.ext (by
    change (Corner.proj hp (a * b)).val = (Corner.proj hp a).val * (Corner.proj hp b).val
    rw [proj_val_eq_mul hp hcross, proj_val_eq_mul hp hcross a, proj_val_eq_mul hp hcross b]
    have hb := proj_val_eq_mul hp hcross b
    rw [Corner.proj_val, mul_assoc] at hb
    rw [mul_assoc a, mul_assoc a, hb])

/-- Left FPF descends to the corner with this one-sided vanishing cross term. -/
theorem left_fpf_corner_of_cross_eq_zero (hfpf : P_79.left R) {p : R}
    (hp : IsIdempotentElem p) (hcross : ∀ r : R, (1 - p) * r * p = 0) :
    P_79.left hp.Corner := by
  classical
  let C := hp.Corner
  let ρ : R →+* C := cornerProjection hp hcross
  have hval (r : R) : (ρ r).val = r * p := proj_val_eq_mul hp hcross r
  have hsection (c : C) : ρ c.val = c := Corner.proj_apply_val hp c
  have hcompl : ρ (1 - p) = 0 := Subtype.ext (by rw [hval, sub_mul, one_mul, hp.eq, sub_self]; rfl)
  change ∀ (M : Type u) [AddCommGroup M] [Module C M], Module.Finite C M → FaithfulSMul C M →
    ∃ (n : ℕ) (f : (Fin n → M) →ₗ[C] C), Function.Surjective f
  intro M _ _ hfin hfaith
  let : Module R M := Module.compHom M ρ
  have hsmul (r : R) (m : M) : r • m = ρ r • m := rfl
  have hfinR : Module.Finite R M := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := C) (M := M)
    have hspan (z : M) (hz : z ∈ Submodule.span C (s : Set M)) :
        z ∈ Submodule.span R (s : Set M) := by
      induction hz using Submodule.span_induction with
      | mem z hz => exact Submodule.subset_span hz
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul c z _ hz =>
        rw [← hsection c, ← hsmul]
        exact Submodule.smul_mem _ _ hz
    rw [Module.finite_def]
    exact ⟨s, eq_top_iff.mpr fun z _ => hspan z (hs ▸ Submodule.mem_top)⟩
  let L : Ideal R := Ideal.span {1 - p}
  let z : L := ⟨1 - p, Ideal.mem_span_singleton_self _⟩
  have hfinL : Module.Finite R L := Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton _)
  have hfaithR : FaithfulSMul R (M × L) := ⟨fun {a b} hab => by
    have haρb : ρ a = ρ b := hfaith.eq_of_smul_eq_smul fun m => by
      have h := congrArg Prod.fst (hab (m, 0))
      change a • m = b • m at h
      simpa only [hsmul] using h
    have hap : a * p = b * p := by simpa only [hval] using congrArg Subtype.val haρb
    have haq : a * (1 - p) = b * (1 - p) :=
      congrArg (fun v : M × L => (v.2 : R)) (hab (0, z))
    rw [mul_sub, mul_sub, mul_one, mul_one, hap] at haq
    exact sub_left_inj.mp haq⟩
  obtain ⟨n, f, hf⟩ := hfpf (M × L) inferInstance hfaithR
  let iM : (Fin n → M) →ₗ[R] (Fin n → M × L) :=
    LinearMap.pi fun i => (LinearMap.inl R M L).comp (LinearMap.proj i)
  let ψ : (Fin n → M) →ₗ[C] C :=
    { toFun := fun v => ρ (f (iM v))
      map_add' := fun a b => by rw [map_add, map_add, map_add]
      map_smul' := fun c v => by
        have hcv : c • v = (c.val : R) • v := funext fun j => by
          change c • v j = c.val • v j
          rw [hsmul, hsection]
        change ρ (f (iM (c • v))) = c * ρ (f (iM v))
        rw [hcv, map_smul, map_smul, smul_eq_mul, map_mul, hsection] }
  obtain ⟨v, hv⟩ := hf 1
  have hkill (i : Fin n) (l : L) :
      ρ (f (LinearMap.single R (fun _ => M × L) i (0, l))) = 0 := by
    have hfix : (1 - p) • z = z := Subtype.ext hp.one_sub.eq
    have hvec : (1 - p) • LinearMap.single R (fun _ => M × L) i (0, z) =
        LinearMap.single R (fun _ => M × L) i (0, z) := by
      rw [← map_smul, Prod.smul_mk, smul_zero, hfix]
    have hz : ρ (f (LinearMap.single R (fun _ => M × L) i (0, z))) = 0 := by
      conv_lhs => rw [← hvec, map_smul, smul_eq_mul, map_mul, hcompl, zero_mul]
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp l.property
    have hl : r • z = l := Subtype.ext hr
    rw [← hl, ← smul_zero r, ← Prod.smul_mk, map_smul, map_smul, smul_eq_mul, map_mul, hz, mul_zero]
  have hvdecomp : iM (fun j => (v j).1) +
      ∑ i, LinearMap.single R (fun _ => M × L) i (0, (v i).2) = v := by
    change (fun j => ((v j).1, 0)) + ∑ i, Pi.single i (0, (v i).2) = v
    rw [Finset.univ_sum_single]
    ext j <;> simp
  have hψ : ψ (fun i => (v i).1) = 1 := by
    have h := congrArg (fun w => ρ (f w)) hvdecomp
    rw [hv, map_one, map_add, map_add, map_sum, map_sum,
      Finset.sum_eq_zero (fun i _ => hkill i (v i).2), add_zero] at h
    exact h
  exact ⟨n, ψ, fun c => ⟨c • (fun i => (v i).1), by rw [map_smul, hψ, smul_eq_mul, mul_one]⟩⟩

/-- A regular Jacobson top is directly finite for a left FPF ring if the radical
annihilates every defect on the left. -/
theorem isDedekindFiniteMonoid_top_of_annihilation (hreg : IsVonNeumannRegular (R ⧸ J))
    (hfpf : P_79.left R) (hkill : ∀ x y : R, x * y = 1 → ∀ j ∈ J, j * (1 - y * x) = 0) :
    IsDedekindFiniteMonoid (R ⧸ J) := by
  refine ⟨fun {a b} hab => ?_⟩
  by_contra hba
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_lifts_mul_eq_one hab
  let e := 1 - y * x
  have he : IsIdempotentElem e := one_sub_mul_idem hxy
  have heπ : π e = 1 - b * a := by simp [e, hx, hy]
  have h0 : π e ≠ 0 := by rw [heπ]; exact sub_ne_zero.mpr (Ne.symm hba)
  obtain ⟨c, hcI, hc, hcomm, hec⟩ :=
    FPFBiregularTop.exists_central_support_left_of_lift hreg hfpf
      (he.map π) (fun q hqI hq => by
        obtain ⟨p, -, hp, hπ, -⟩ := exists_idempotent_lift_in_Igen (hkill x y hxy) hq hqI
        exact ⟨p, hp, hπ⟩)
  obtain ⟨p, hp, hpπ, hJ, hcross⟩ :=
    exists_lift_of_central_in_Igen (hkill x y hxy) hc hcI hcomm
  let E := cornerEquivQuotientCorner hp hJ
  have hregTop : IsVonNeumannRegular (hp.map π).Corner :=
    Corner.isVonNeumannRegular (hp.map π) hreg
  have hregP : IsVonNeumannRegular hp.Corner := P_14.well_defined E.symm hregTop
  have hfpfP := left_fpf_corner_of_cross_eq_zero hfpf hp hcross
  have hinj := FPFQuot.P_80_left_of_P_14_of_P_79_left' hregP hfpfP
  have hdfP := FPFRegular.isDedekindFiniteMonoid hfpfP hregP hinj
  have hdfQ : IsDedekindFiniteMonoid (hp.map π).Corner := ⟨fun {a b} hab => by
    have hab' : E.symm a * E.symm b = 1 := by rw [← map_mul, hab, map_one]
    apply E.symm.injective
    rw [map_mul, map_one]
    exact hdfP.mul_eq_one_symm hab'⟩
  have hdfC : IsDedekindFiniteMonoid hc.Corner := by
    cases hpπ
    exact hdfQ
  have hcrossC (z : R ⧸ J) : (1 - c) * z * c = 0 := by
    rw [mul_assoc, ← (hcomm z).eq, ← mul_assoc, sub_mul, one_mul, hc.eq, sub_self, zero_mul]
  let ρ := cornerProjection hc hcrossC
  have hρab : ρ a * ρ b = 1 := by rw [← map_mul, hab, map_one]
  have hρba : ρ b * ρ a = 1 := hdfC.mul_eq_one_symm hρab
  have hz : ρ (π e) = 0 := by rw [heπ, map_sub, map_one, map_mul, hρba, sub_self]
  apply h0
  have h := congrArg Subtype.val hz
  rwa [show (ρ (π e)).val = π e * c from proj_val_eq_mul hc hcrossC _, hec] at h

/-- A regular top is directly finite for a left FPF ring with finite left radical width. -/
theorem isDedekindFiniteMonoid_top_of_left (hreg : IsVonNeumannRegular (R ⧸ J))
    (hfpf : P_79.left R) (hwidth : HasFiniteUniformDimension R (J : Ideal R)) :
    IsDedekindFiniteMonoid (R ⧸ J) :=
  isDedekindFiniteMonoid_top_of_annihilation hreg hfpf (fun _ _ => mul_defect_eq_zero hwidth)

/-- Finite left uniform dimension of an ideal is preserved by finite matrix extension. -/
theorem finiteUniformDimension_matrix_ideal {I : Ideal R}
    (hwidth : HasFiniteUniformDimension R I) (n : ℕ) :
    HasFiniteUniformDimension (Matrix (Fin n) (Fin n) R) (I.matrix (Fin n)) := by
  classical
  let S := Matrix (Fin n) (Fin n) R
  let K := I.matrix (Fin n)
  let ρ : R →+* S := Matrix.scalar (Fin n)
  let : Module R K := Module.compHom K ρ
  have hentries (x : K) (i j : Fin n) : (x.val i j) ∈ I := by
    have hx : x.val ∈ I.matrix (Fin n) := x.property
    rw [Ideal.mem_matrix] at hx
    exact hx i j
  let E : K ≃ₗ[R] (Fin n → Fin n → I) :=
    { toFun := fun x i j => ⟨x.val i j, hentries x i j⟩
      invFun := fun f =>
        let A : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => (f i j).val
        ⟨A, by
          change A ∈ I.matrix (Fin n)
          rw [Ideal.mem_matrix]
          exact fun i j => (f i j).property⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun f => funext fun i => funext fun j => Subtype.ext rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => funext fun i => funext fun j => Subtype.ext (by
        change (Matrix.scalar (Fin n) a * x.val) i j = a * x.val i j
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          simp [Matrix.scalar_apply, hki.symm]
        · simp) }
  have hwidthR : HasFiniteUniformDimension R K :=
    hasFiniteUniformDimension_congr E.symm
      (hasFiniteUniformDimension_pi_fin (hasFiniteUniformDimension_pi_fin hwidth n) n)
  intro h
  obtain ⟨F, hnz, hind⟩ := h
  let restrict (L : Submodule S K) : Submodule R K :=
    { carrier := L
      zero_mem' := L.zero_mem
      add_mem' := L.add_mem
      smul_mem' := fun a _ hz => L.smul_mem (ρ a) hz }
  refine hwidthR ⟨fun i => restrict (F i), fun i hbot => hnz i ?_, fun i => ?_⟩
  · ext x
    change x ∈ restrict (F i) ↔ x ∈ (⊥ : Submodule S K)
    simp [hbot]
  · rw [disjoint_iff_inf_le]
    intro x hx
    have hle : (⨆ j ≠ i, restrict (F j)) ≤ restrict (⨆ j ≠ i, F j) :=
      iSup₂_le fun j hji => fun _ hz => (le_iSup₂ (f := fun j (_ : j ≠ i) => F j) j hji) hz
    exact (hind i).le_bot ⟨hx.1, hle hx.2⟩

/-- Finite left uniform dimension of the radical is preserved by finite matrix rings. -/
theorem finiteUniformDimension_matrix_radical
    (hwidth : HasFiniteUniformDimension R (J : Ideal R)) (n : ℕ) :
    HasFiniteUniformDimension (Matrix (Fin n) (Fin n) R)
      (Ring.jacobson (Matrix (Fin n) (Fin n) R) : Ideal (Matrix (Fin n) (Fin n) R)) := by
  rw [ring_jacobson_matrix]
  exact finiteUniformDimension_matrix_ideal hwidth n

/-- A left FPF ring with regular Jacobson top is stably finite if each matrix radical
annihilates the defects of its inverse pairs on the left. -/
theorem isStablyFiniteRing_of_matrix_annihilation (hreg : IsVonNeumannRegular (R ⧸ J))
    (hfpf : P_79.left R)
    (hkill : ∀ n : ℕ, ∀ x y : Matrix (Fin n) (Fin n) R,
      x * y = 1 → ∀ j ∈ Ring.jacobson (Matrix (Fin n) (Fin n) R), j * (1 - y * x) = 0) :
    IsStablyFiniteRing R := by
  refine ⟨fun n => ?_⟩
  cases n with
  | zero => exact ⟨fun _ => Subsingleton.elim _ _⟩
  | succ n =>
    let S := Matrix (Fin (n + 1)) (Fin (n + 1)) R
    have hdf : IsDedekindFiniteMonoid (S ⧸ Ring.jacobson S) :=
      isDedekindFiniteMonoid_top_of_annihilation (isVonNeumannRegular_quot_matrix hreg)
        (MP_2_P_79 (n + 1) (Nat.succ_pos n) hfpf)
        (hkill (n + 1))
    let πS := Ideal.Quotient.mk (Ring.jacobson S)
    refine ⟨fun {a b} hab => eq_one_of_isIdempotentElem_of_sub_one_mem_jacobson ?_ ?_⟩
    · change b * a * (b * a) = b * a
      rw [mul_assoc, ← mul_assoc a, hab, one_mul]
    · have hc : πS a * πS b = 1 := by rw [← map_mul, hab, map_one]
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one,
        hdf.mul_eq_one_symm hc, sub_self]

/-- A left FPF ring with regular Jacobson top and finite left radical width is stably finite. -/
theorem isStablyFiniteRing_of_left (hreg : IsVonNeumannRegular (R ⧸ J))
    (hfpf : P_79.left R) (hwidth : HasFiniteUniformDimension R (J : Ideal R)) :
    IsStablyFiniteRing R :=
  isStablyFiniteRing_of_matrix_annihilation hreg hfpf
    (fun n _ _ => mul_defect_eq_zero (finiteUniformDimension_matrix_radical hwidth n))

/-- A right FPF ring with regular Jacobson top and finite right radical width is stably finite. -/
theorem isStablyFiniteRing_of_right (hreg : IsVonNeumannRegular (R ⧸ J)) (hfpf : P_79.right R)
    (hwidth : HasFiniteUniformDimension Rᵐᵒᵖ (Ring.jacobson Rᵐᵒᵖ : Ideal Rᵐᵒᵖ)) :
    IsStablyFiniteRing R :=
  (P_42.symmetric_iff (R := R)).mpr (isStablyFiniteRing_of_left (P_31.symmetric hreg) hfpf hwidth)

end DartLean.FPFRadicalWidth
