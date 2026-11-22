module

public import DartLean.Slop.Duo.DuoINLocal
public import TauCeti.RingTheory.LocalRing.Residue
public import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
public import DartLean.RingProperties.P_23.Def

@[expose] public section

/-! # Local left duo right IN rings: `J / J²` is finite-dimensional

Let `R` be local, left duo, right IN with a right Kasch element `s₀`
(`s₀ ≠ 0`, `s₀ J = 0`).  Write `K = Rᵐᵒᵖ ⧸ J(Rᵐᵒᵖ)` (the residue division ring, acting on the
right) and `U = J / J2` as a `K`-module (`DuoIN.U`).

* `DuoIN.theta`: `θ : M → U* = (U →ₗ[K] K)`, `θ(a)(x̄) = a x` read in `S = s₀ R ≅ K`; it is
  semilinear for left multiplication (`DuoIN.theta_mul`), has kernel `S` (`DuoIN.theta_eq_zero`)
  and is **onto** (`DuoIN.theta_surjective`, via `DuoIN.exists_mem_M_mul_ne_zero` and right IN).
* `DuoIN.exists_nonunit_iff`: every "hyperplane" of `M` above `S` cut out by a
  functional on `U*` is `M ∩ r(w)` for some `w ∈ J`, by right duality.
* `DuoIN.finite_U`: `U` is finite-dimensional over `K`.  Otherwise Erdős–Kaplansky gives a basis
  `ι` of `U*` with `#ι = #U* ≥ #U`, while `A ↦ w_A` embeds `Set ι` into `U`: Cantor.
-/

universe u

-- These quotient instances need a commutative base and only slow down failing searches here.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring Ideal.Quotient.commRing

namespace DartLean

namespace DuoIN

open MulOpposite Cardinal

variable {R : Type u} [Ring R] [IsLocalRing R]

/-- The opposite of a local ring is local. -/
scoped instance isLocalRing_op : IsLocalRing Rᵐᵒᵖ := P_23.symmetric ‹IsLocalRing R›

variable (R) in
/-- The residue division ring, acting on the right: `K = Rᵐᵒᵖ ⧸ J(Rᵐᵒᵖ)`. -/
abbrev K : Type u := Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ

private noncomputable local instance instDivisionRingK : DivisionRing (K R) := inferInstance

theorem mem_jac_op {z : Rᵐᵒᵖ} : z ∈ Ring.jacobson Rᵐᵒᵖ ↔ ¬ IsUnit z.unop := by
  rw [TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit, isUnit_unop]

theorem mk_eq_zero_iff {z : Rᵐᵒᵖ} : Ideal.Quotient.mk (Ring.jacobson Rᵐᵒᵖ) z = 0 ↔ ¬ IsUnit z.unop := by
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_jac_op]

omit [IsLocalRing R] in
theorem smul_K (c : Rᵐᵒᵖ) (k : K R) : c • k = Ideal.Quotient.mk _ c * k := by
  induction k using Submodule.Quotient.induction_on with
  | H x => rfl

variable (R) in
/-- `J2` inside `J`, as an `Rᵐᵒᵖ`-submodule of `J(Rᵐᵒᵖ)`. -/
def J2' : Submodule Rᵐᵒᵖ (Ring.jacobson Rᵐᵒᵖ) :=
  Submodule.comap (Ring.jacobson Rᵐᵒᵖ).subtype (J2op (R := R))

variable (R) in
/-- The layer `U = J / J²`, as a right module (an `Rᵐᵒᵖ`-module). -/
abbrev U : Type u := Ring.jacobson Rᵐᵒᵖ ⧸ J2' R

theorem isTorsionBySet_U : Module.IsTorsionBySet Rᵐᵒᵖ (U R) (Ring.jacobson Rᵐᵒᵖ) := by
  intro u a
  induction u using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    change (a.val * x.val).unop ∈ J2 R
    rw [unop_mul]
    exact mul_mem_J2 (mem_jac_op.mp x.property) (mem_jac_op.mp a.property)

noncomputable instance moduleU : Module (K R) (U R) := isTorsionBySet_U.module

theorem mk_smul_U (c : Rᵐᵒᵖ) (u : U R) : (Ideal.Quotient.mk _ c : K R) • u = c • u := rfl

/-! ### The coordinate on `S = s₀ R` -/

open Classical in
/-- The `K`-coordinate of `z ∈ s₀ R`: `coord s₀ (s₀ t) = [t]`. -/
noncomputable def coord (s₀ z : R) : K R :=
  if h : ∃ t : R, z = s₀ * t then Ideal.Quotient.mk _ (op h.choose) else 0

theorem coord_mul {s₀ : R} (hs0 : s₀ ≠ 0) (t : R) :
    coord s₀ (s₀ * t) = Ideal.Quotient.mk _ (op t) := by
  unfold coord
  split_ifs with h
  swap
  · exact absurd ⟨t, rfl⟩ h
  rw [Ideal.Quotient.eq, mem_jac_op]
  intro hu
  have h' := h.choose_spec
  have : s₀ * (h.choose - t) = 0 := by rw [mul_sub, ← h', sub_self]
  exact hs0 ((by simpa using hu : IsUnit (h.choose - t)).mul_left_eq_zero.mp this)

theorem coord_zero {s₀ : R} (hs0 : s₀ ≠ 0) : coord s₀ 0 = 0 := by
  rw [← mul_zero s₀, coord_mul hs0]; simp

theorem coord_eq_zero_iff {s₀ : R} (hs0 : s₀ ≠ 0) (hsJ : ∀ j : R, ¬ IsUnit j → s₀ * j = 0)
    (t : R) : coord s₀ (s₀ * t) = 0 ↔ s₀ * t = 0 := by
  rw [coord_mul hs0, mk_eq_zero_iff, unop_op]
  refine ⟨hsJ t, fun h hu => hs0 (hu.mul_left_eq_zero.mp h)⟩

/-- `S = l(J) ⊆ s₀ R`, by right uniformity. -/
theorem exists_eq_s0_mul (h106 : P_106.right R) {s₀ : R} (hs0 : s₀ ≠ 0) {z : R}
    (hz : ∀ j : R, ¬ IsUnit j → z * j = 0) : ∃ t : R, z = s₀ * t := by
  by_cases hz0 : z = 0
  · exact ⟨0, by rw [hz0, mul_zero]⟩
  have hne : ∀ v : R, v ≠ 0 → Ideal.span ({op v} : Set Rᵐᵒᵖ) ≠ ⊥ := fun v hv hc =>
    hv (op_injective (by simpa using Ideal.span_singleton_eq_bot.mp hc))
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (inf_ne_bot_of_isLocalRing h106 (hne s₀ hs0) (hne z hz0))
  obtain ⟨r₁, hr₁⟩ := mem_span_op.mp (Submodule.mem_inf.mp hw).1
  obtain ⟨r₂, hr₂⟩ := mem_span_op.mp (Submodule.mem_inf.mp hw).2
  have hu : IsUnit r₂ := by
    by_contra hn
    exact hw0 (unop_injective (by rw [hr₂, hz r₂ hn]; rfl))
  obtain ⟨v, rfl⟩ := hu
  refine ⟨r₁ * ↑v⁻¹, ?_⟩
  calc z = z * ↑v * ↑v⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = s₀ * (r₁ * ↑v⁻¹) := by rw [← hr₂, hr₁, mul_assoc]

/-! ### The setting and the map `θ` -/

variable (R) in
/-- The standing hypotheses: local, left duo, right IN, with a right Kasch element `s₀`. -/
structure Setting where
  s₀ : R
  hs0 : s₀ ≠ 0
  hsJ : ∀ j : R, ¬ IsUnit j → s₀ * j = 0
  h84 : P_84.left R
  h106 : P_106.right R

namespace Setting

variable (σ : Setting R)

include σ in
theorem h91 : P_91.right R := rightDual_of_kasch σ.h84 σ.h106 ⟨σ.s₀, σ.hs0, σ.hsJ⟩

include σ in
theorem h84r : P_84.right R := rightDuo_of_rightDual σ.h84 σ.h91

omit [IsLocalRing R] in
theorem s0_mem_M : σ.s₀ ∈ M R := mem_M_of_kasch σ.hsJ

theorem exists_eq (ha : a ∈ M R) {x : R} (hx : ¬ IsUnit x) : ∃ t : R, a * x = σ.s₀ * t :=
  exists_eq_s0_mul σ.h106 σ.hs0 fun j hj => ha x j hx hj

omit [IsLocalRing R] in
/-- Every residue class is a twist: for `k ∈ Kᵐᵒᵖ` there are `r, t` with `r s₀ = s₀ t` and
`k = [t]`. -/
theorem exists_twist (k : (K R)ᵐᵒᵖ) :
    ∃ r t : R, r * σ.s₀ = σ.s₀ * t ∧ op (Ideal.Quotient.mk _ (op t) : K R) = k := by
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective k.unop
  obtain ⟨r, hr⟩ := duoL σ.h84 σ.s₀ z.unop
  exact ⟨r, z.unop, hr.symm, by rw [op_unop, hz, op_unop]⟩

/-- `x ↦ [a x]` on `J`, for `a ∈ M`. -/
noncomputable def thetaJ (a : R) (ha : a ∈ M R) : Ring.jacobson Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] K R where
  toFun x := coord σ.s₀ (a * x.val.unop)
  map_add' x y := by
    obtain ⟨t, ht⟩ := σ.exists_eq ha (mem_jac_op.mp x.property)
    obtain ⟨t', ht'⟩ := σ.exists_eq ha (mem_jac_op.mp y.property)
    simp only [Submodule.coe_add, unop_add, mul_add]
    rw [ht, ht', ← mul_add, coord_mul σ.hs0, coord_mul σ.hs0, coord_mul σ.hs0, op_add, map_add]
  map_smul' c x := by
    obtain ⟨t, ht⟩ := σ.exists_eq ha (mem_jac_op.mp x.property)
    simp only [SetLike.val_smul, smul_eq_mul, unop_mul, RingHom.id_apply]
    rw [← mul_assoc, ht, mul_assoc, coord_mul σ.hs0, coord_mul σ.hs0, smul_K, op_mul, op_unop,
      map_mul]

/-- The `K`-linear functional `θ(a) : U → K`, for `a ∈ M`. -/
noncomputable def thetaK (a : R) (ha : a ∈ M R) : U R →ₗ[K R] K R where
  toFun := (J2' R).liftQ (σ.thetaJ a ha) fun x hx => by
    change coord σ.s₀ (a * x.val.unop) = 0
    rw [show a * x.val.unop = 0 from hx a ha, coord_zero σ.hs0]
  map_add' := map_add _
  map_smul' k u := by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective k
    rw [mk_smul_U, map_smul, smul_K, RingHom.id_apply, smul_eq_mul]

/-- `θ : M → U*`, extended by `0` off `M`. -/
noncomputable def theta (a : R) : U R →ₗ[K R] K R := by
  classical
  exact if ha : a ∈ M R then σ.thetaK a ha else 0

theorem theta_apply {a : R} (ha : a ∈ M R) (x : Ring.jacobson Rᵐᵒᵖ) :
    σ.theta a (Submodule.Quotient.mk x) = coord σ.s₀ (a * x.val.unop) := by
  simp only [theta, ha, dite_true]
  rfl

theorem theta_eq_zero_iff {a : R} (ha : a ∈ M R) :
    σ.theta a = 0 ↔ ∀ j : R, ¬ IsUnit j → a * j = 0 := by
  constructor
  · intro h j hj
    have := LinearMap.congr_fun h (Submodule.Quotient.mk ⟨op j, mem_jac_op.mpr (by simpa using hj)⟩)
    rw [σ.theta_apply ha, LinearMap.zero_apply] at this
    obtain ⟨t, ht⟩ := σ.exists_eq ha hj
    simp only [unop_op] at this
    rw [ht] at this ⊢
    exact (coord_eq_zero_iff σ.hs0 σ.hsJ t).mp this
  · intro h
    refine LinearMap.ext fun u => ?_
    induction u using Submodule.Quotient.induction_on with
    | H x =>
      rw [LinearMap.zero_apply]
      erw [σ.theta_apply ha]
      rw [h _ (mem_jac_op.mp x.property), coord_zero σ.hs0]

theorem theta_mul {a : R} (ha : a ∈ M R) {r t : R} (hr : r * σ.s₀ = σ.s₀ * t) :
    σ.theta (r * a) = op (Ideal.Quotient.mk _ (op t) : K R) • σ.theta a := by
  refine LinearMap.ext fun u => ?_
  induction u using Submodule.Quotient.induction_on with
  | H x =>
    rw [LinearMap.smul_apply]
    erw [σ.theta_apply (mul_mem_M_left r ha), σ.theta_apply ha]
    obtain ⟨t', ht'⟩ := σ.exists_eq ha (mem_jac_op.mp x.property)
    rw [mul_assoc, ht', ← mul_assoc, hr, mul_assoc, coord_mul σ.hs0, coord_mul σ.hs0,
      op_smul_eq_mul, op_mul, map_mul]

theorem theta_sub {a b : R} (ha : a ∈ M R) (hb : b ∈ M R) :
    σ.theta (a - b) = σ.theta a - σ.theta b := by
  refine LinearMap.ext fun u => ?_
  induction u using Submodule.Quotient.induction_on with
  | H x =>
    rw [LinearMap.sub_apply]
    erw [σ.theta_apply (sub_mem_M ha hb), σ.theta_apply ha, σ.theta_apply hb]
    obtain ⟨t, ht⟩ := σ.exists_eq ha (mem_jac_op.mp x.property)
    obtain ⟨t', ht'⟩ := σ.exists_eq hb (mem_jac_op.mp x.property)
    rw [sub_mul, ht, ht', ← mul_sub, coord_mul σ.hs0, coord_mul σ.hs0, coord_mul σ.hs0, op_sub,
      map_sub]

/-- Linear algebra: if `ker f ⊆ ker g` and `f u ≠ 0` then `g = op λ • f`. -/
theorem eq_smul_of_ker_le {f g : U R →ₗ[K R] K R} {u : U R} (hu : f u ≠ 0)
    (hfg : ∀ w, f w = 0 → g w = 0) : g = op ((f u)⁻¹ * g u) • f := by
  refine LinearMap.ext fun w => ?_
  rw [LinearMap.smul_apply, op_smul_eq_mul]
  have h0 : f (w - (f w * (f u)⁻¹) • u) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hu, mul_one, sub_self]
  have := hfg _ h0
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
  rw [this, mul_assoc]

theorem mk_eq_zero_of_J2 {y : Rᵐᵒᵖ} (hy : y ∈ Ring.jacobson Rᵐᵒᵖ) (hy2 : y.unop ∈ J2 R) :
    (Submodule.Quotient.mk ⟨y, hy⟩ : U R) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr hy2

/-- **`θ` is onto.**  For `φ ≠ 0` pick `x̄` with `φ x̄ ≠ 0` and `a ∈ M` with
`a x ≠ 0` (`exists_mem_M_mul_ne_zero`).  Right IN for `T₁ = xR + J2` and `T₂ = ` preimage of `ker φ` (whose meet is
`J2`) splits `a = b + c` with `b x = 0` and `c T₂ = 0`; then `θ(c)` and `φ` have the same kernel,
so `φ = θ(r c)` for a suitable twist `r`. -/
theorem theta_surjective (φ : U R →ₗ[K R] K R) : ∃ a ∈ M R, σ.theta a = φ := by
  by_cases hφ : φ = 0
  · refine ⟨0, zero_mem_M, ?_⟩
    rw [hφ]
    exact (σ.theta_eq_zero_iff zero_mem_M).mpr fun j _ => zero_mul j
  obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ (LinearMap.ext h)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have hxJ2 : x.val.unop ∉ J2 R := fun hx => hu (by
    rw [(Submodule.Quotient.mk_eq_zero _).mpr (show x ∈ J2' R from hx), map_zero])
  obtain ⟨a, haM, hax⟩ := exists_mem_M_mul_ne_zero σ.h84 σ.h106 σ.h91 hxJ2
  let T₂ : Ideal Rᵐᵒᵖ :=
    { carrier := {y | ∃ h : y ∈ Ring.jacobson Rᵐᵒᵖ, φ (Submodule.Quotient.mk ⟨y, h⟩) = 0}
      add_mem' := by
        rintro y y' ⟨h, hy⟩ ⟨h', hy'⟩
        refine ⟨add_mem h h', ?_⟩
        have : (Submodule.Quotient.mk (⟨y + y', add_mem h h'⟩ : Ring.jacobson Rᵐᵒᵖ) : U R) =
            Submodule.Quotient.mk ⟨y, h⟩ + Submodule.Quotient.mk ⟨y', h'⟩ := rfl
        rw [this, map_add, hy, hy', add_zero]
      zero_mem' := ⟨zero_mem _, by
        have : (Submodule.Quotient.mk (⟨0, zero_mem _⟩ : Ring.jacobson Rᵐᵒᵖ) : U R) = 0 := rfl
        rw [this, map_zero]⟩
      smul_mem' := by
        rintro c y ⟨h, hy⟩
        refine ⟨Submodule.smul_mem _ c h, ?_⟩
        have : (Submodule.Quotient.mk (⟨c • y, Submodule.smul_mem _ c h⟩ :
            Ring.jacobson Rᵐᵒᵖ) : U R) =
            (Ideal.Quotient.mk _ c : K R) • Submodule.Quotient.mk ⟨y, h⟩ := rfl
        rw [this, map_smul, hy, smul_zero] }
  have hmeet : ∀ z ∈ (Ideal.span {x.val} ⊔ J2op) ⊓ T₂, z.unop ∈ J2 R := by
    intro z hz
    obtain ⟨hz1, ⟨hzJ, hzφ⟩⟩ := Submodule.mem_inf.mp hz
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hz1
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    have hqJ : q ∈ Ring.jacobson Rᵐᵒᵖ :=
      mem_jac_op.mpr (nonunit_of_mem_J2 σ.hs0 σ.hsJ (mem_J2op.mp hq))
    have hsplit : (Submodule.Quotient.mk ⟨c * x.val + q, hzJ⟩ : U R) =
        (Ideal.Quotient.mk _ c : K R) • Submodule.Quotient.mk x +
          Submodule.Quotient.mk ⟨q, hqJ⟩ := rfl
    rw [hsplit, mk_eq_zero_of_J2 hqJ (mem_J2op.mp hq), add_zero, map_smul, smul_eq_mul,
      mul_eq_zero] at hzφ
    have hc : ¬ IsUnit c.unop := mk_eq_zero_iff.mp (hzφ.resolve_right hu)
    rw [unop_add, unop_mul]
    exact add_mem_J2 (mul_mem_J2 (mem_jac_op.mp x.property) hc) (mem_J2op.mp hq)
  obtain ⟨b, c, hb, hc, rfl⟩ := rightIN σ.h106 (Ideal.span {x.val} ⊔ J2op) T₂ a fun z hz =>
    hmeet z hz a haM
  have hbx : b * x.val.unop = 0 :=
    hb x.val (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _))
  have hcM : c ∈ M R := mem_M_of_forall_J2 fun y hy => by
    have hyJ : op y ∈ Ring.jacobson Rᵐᵒᵖ := mem_jac_op.mpr (nonunit_of_mem_J2 σ.hs0 σ.hsJ hy)
    simpa using hc (op y) ⟨hyJ, by rw [mk_eq_zero_of_J2 hyJ hy, map_zero]⟩
  have hcx : c * x.val.unop ≠ 0 := by rwa [add_mul, hbx, zero_add] at hax
  have hker : ∀ w, φ w = 0 → σ.theta c w = 0 := by
    intro w hw
    induction w using Submodule.Quotient.induction_on with
    | H y =>
      erw [σ.theta_apply hcM]
      rw [hc y.val ⟨y.property, hw⟩, coord_zero σ.hs0]
  have hcu : σ.theta c (Submodule.Quotient.mk x) ≠ 0 := by
    erw [σ.theta_apply hcM]
    obtain ⟨t, ht⟩ := σ.exists_eq hcM (mem_jac_op.mp x.property)
    rw [ht, Ne, coord_eq_zero_iff σ.hs0 σ.hsJ, ← ht]
    exact hcx
  have heq := eq_smul_of_ker_le hu hker
  set l := (φ (Submodule.Quotient.mk x))⁻¹ * σ.theta c (Submodule.Quotient.mk x) with hl
  have hl0 : l ≠ 0 := mul_ne_zero (inv_ne_zero hu) hcu
  obtain ⟨r, t, hrt, ht⟩ := σ.exists_twist (op l⁻¹)
  refine ⟨r * c, mul_mem_M_left r hcM, ?_⟩
  rw [σ.theta_mul hcM hrt, ht, heq, smul_smul, ← op_mul, mul_inv_cancel₀ hl0, op_one, one_smul]

theorem theta_zero : σ.theta 0 = 0 :=
  (σ.theta_eq_zero_iff zero_mem_M).mpr fun j _ => zero_mul j

theorem theta_add {a b : R} (ha : a ∈ M R) (hb : b ∈ M R) :
    σ.theta (a + b) = σ.theta a + σ.theta b := by
  have hnb : σ.theta (-b) = -σ.theta b := by
    rw [← zero_sub, σ.theta_sub zero_mem_M hb, σ.theta_zero, zero_sub]
  rw [← sub_neg_eq_add, σ.theta_sub ha (neg_mem_M hb), hnb, sub_neg_eq_add]

/-- A nonzero functional `ψ` on `U*` cuts out `M ∩ r(w)` for a nonunit `w`.
`X = {m ∈ M | ψ(θ m) = 0}` is a right ideal (left duo + semilinearity of `θ`), so by right
duality some `w ∈ l(X)` has `w m₀ ≠ 0` for `m₀ ∉ X`; and `M = X + R m₀`-type splitting shows
`w m = 0 ⟹ m ∈ X`. -/
theorem exists_nonunit_iff (ψ : (U R →ₗ[K R] K R) →ₗ[(K R)ᵐᵒᵖ] (K R)ᵐᵒᵖ) (hψ : ψ ≠ 0) :
    ∃ w : R, ¬ IsUnit w ∧ ∀ m ∈ M R, (ψ (σ.theta m) = 0 ↔ w * m = 0) := by
  have hsmul : ∀ z ∈ M R, ψ (σ.theta z) = 0 → ∀ c : R, ψ (σ.theta (z * c)) = 0 := by
    intro z hz hψz c
    obtain ⟨c', hc'⟩ := duoL σ.h84 z c
    obtain ⟨t, ht⟩ := DartLean.DuoBezoutFPF.rightDuo_elem σ.h84r σ.s₀ c'
    rw [hc', σ.theta_mul hz ht, map_smul, hψz, smul_zero]
  let X : Ideal Rᵐᵒᵖ :=
    { carrier := {z | z.unop ∈ M R ∧ ψ (σ.theta z.unop) = 0}
      add_mem' := by
        rintro y y' ⟨h, hy⟩ ⟨h', hy'⟩
        refine ⟨add_mem_M h h', ?_⟩
        rw [unop_add, σ.theta_add h h', map_add, hy, hy', add_zero]
      zero_mem' := ⟨zero_mem_M, by rw [unop_zero, σ.theta_zero, map_zero]⟩
      smul_mem' := by
        rintro c z ⟨h, hz⟩
        refine ⟨by rw [smul_eq_mul, unop_mul]; exact mul_mem_M_right h _, ?_⟩
        rw [smul_eq_mul, unop_mul]
        exact hsmul _ h hz _ }
  obtain ⟨v, hv⟩ : ∃ v, ψ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hψ (LinearMap.ext h)
  obtain ⟨m₀, hm₀, rfl⟩ := σ.theta_surjective v
  have hm₀X : op m₀ ∉ X := fun h => hv h.2
  rw [← SetLike.mem_coe, ← σ.h91 X] at hm₀X
  simp only [Set.mem_ofPred_eq, not_forall] at hm₀X
  obtain ⟨y, hyX, hy⟩ := hm₀X
  have hwX : ∀ m ∈ M R, ψ (σ.theta m) = 0 → y.unop * m = 0 := fun m hm hψm => by
    simpa using congrArg unop (hyX (op m) ⟨hm, hψm⟩)
  have hwm₀ : y.unop * m₀ ≠ 0 := fun h => hy (by apply unop_injective; simpa using h)
  have hs0X : ψ (σ.theta σ.s₀) = 0 := by
    rw [(σ.theta_eq_zero_iff σ.s0_mem_M).mpr σ.hsJ, map_zero]
  refine ⟨y.unop, fun hu => σ.hs0 (hu.mul_right_eq_zero.mp (hwX _ σ.s0_mem_M hs0X)), fun m hm =>
    ⟨hwX m hm, fun hwm => ?_⟩⟩
  by_contra hne
  obtain ⟨r, t, hrt, hct⟩ := σ.exists_twist (ψ (σ.theta m₀) * (ψ (σ.theta m))⁻¹)
  have hx : m₀ - r * m ∈ M R := sub_mem_M hm₀ (mul_mem_M_left r hm)
  have hψx : ψ (σ.theta (m₀ - r * m)) = 0 := by
    rw [σ.theta_sub hm₀ (mul_mem_M_left r hm), σ.theta_mul hm hrt, hct, map_sub, map_smul,
      smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one, sub_self]
  have h1 := hwX _ hx hψx
  obtain ⟨r'', hr''⟩ := duoL σ.h84 y.unop r
  rw [mul_sub, ← mul_assoc, hr'', mul_assoc, hwm, mul_zero, sub_zero] at h1
  exact hwm₀ h1

include σ in
/-- **`U = J / J²` is finite-dimensional.**  If not, Erdős–Kaplansky gives a
basis `b : ι → U*` with `#ι = #U* ≥ #U`.  For `∅ ≠ A ⊆ ι` let `φ_A = ∑_{i ∈ A} b_i^*` and
`w_A` as in `exists_nonunit_iff`; then `A ↦ [w_A] ∈ U` is injective (`J2 · M = 0`), so
`#(Set ι) ≤ #U ≤ #ι`, contradicting Cantor. -/
theorem finite_U : Module.Finite (K R) (U R) := by
  classical
  by_contra hfin
  have h : ℵ₀ ≤ Module.rank (K R) (U R) := by
    rw [← not_lt, Module.rank_lt_aleph0_iff]; exact hfin
  have hEK := rank_dual_eq_card_dual_of_aleph0_le_rank' h
  let b := Module.Free.chooseBasis (K R)ᵐᵒᵖ (U R →ₗ[K R] K R)
  set ι := Module.Free.ChooseBasisIndex (K R)ᵐᵒᵖ (U R →ₗ[K R] K R)
  have hι : #ι = #(U R →ₗ[K R] K R) := by rw [← hEK, ← b.mk_eq_rank'']
  let φ : Set ι → ((U R →ₗ[K R] K R) →ₗ[(K R)ᵐᵒᵖ] (K R)ᵐᵒᵖ) := fun A =>
    (Finsupp.linearCombination (K R)ᵐᵒᵖ
      (fun i => if i ∈ A then (1 : (K R)ᵐᵒᵖ) else 0)) ∘ₗ b.repr.toLinearMap
  have hφb : ∀ A i, φ A (b i) = if i ∈ A then 1 else 0 := by
    intro A i
    simp [φ]
  have hsep : ∀ A B : Set ι, (∀ m ∈ M R, (φ A (σ.theta m) = 0 ↔ φ B (σ.theta m) = 0)) →
      A = B := by
    intro A B hAB
    have hv : ∀ v, φ A v = 0 ↔ φ B v = 0 := fun v => by
      obtain ⟨m, hm, rfl⟩ := σ.theta_surjective v
      exact hAB m hm
    ext i
    have := hv (b i)
    rw [hφb, hφb] at this
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B
    · exact iff_of_true hA hB
    · simp only [hA, hB, ↓reduceIte, one_ne_zero] at this
      exact (this.mpr trivial).elim
    · simp only [hA, hB, ↓reduceIte, one_ne_zero] at this
      exact (this.mp trivial).elim
    · exact iff_of_false hA hB
  have hne : ∀ A : Set ι, A.Nonempty → φ A ≠ 0 := fun A ⟨i, hi⟩ hc => by
    have := hφb A i
    simp only [hc, hi, LinearMap.zero_apply] at this
    exact one_ne_zero this.symm
  choose w hwU hw using fun (A : Set ι) (hA : A.Nonempty) => σ.exists_nonunit_iff (φ A) (hne A hA)
  have hwJ : ∀ A hA, op (w A hA) ∈ Ring.jacobson Rᵐᵒᵖ := fun A hA =>
    mem_jac_op.mpr (by simpa using hwU A hA)
  let F : Set ι → U R := fun A =>
    if hA : A.Nonempty then Submodule.Quotient.mk ⟨op (w A hA), hwJ A hA⟩ else 0
  have hzero : ∀ A hA, (Submodule.Quotient.mk ⟨op (w A hA), hwJ A hA⟩ : U R) ≠ 0 := by
    intro A hA h0
    have h2 : w A hA ∈ J2 R := (Submodule.Quotient.mk_eq_zero _).mp h0
    obtain ⟨i, hi⟩ := hA
    obtain ⟨m, hm, hmv⟩ := σ.theta_surjective (b i)
    have := (hw A ⟨i, hi⟩ m hm).mpr (mul_eq_zero_of_mem_J2 σ.h84 σ.h84r σ.h91 h2 hm)
    rw [hmv, hφb] at this
    simp only [hi] at this
    exact one_ne_zero this
  have hF : Function.Injective F := by
    intro A B hAB
    by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty <;>
      simp only [F, hA, hB, dite_true, dite_false] at hAB
    · have h2 : w A hA - w B hB ∈ J2 R := by
        exact (Submodule.Quotient.eq _).mp hAB
      refine hsep A B fun m hm => ?_
      have := mul_eq_zero_of_mem_J2 σ.h84 σ.h84r σ.h91 h2 hm
      rw [sub_mul, sub_eq_zero] at this
      rw [hw A hA m hm, hw B hB m hm, this]
    · exact absurd hAB (hzero A hA)
    · exact absurd hAB.symm (hzero B hB)
    · rw [Set.not_nonempty_iff_eq_empty.mp hA, Set.not_nonempty_iff_eq_empty.mp hB]
  have h1 : #(Set ι) ≤ #(U R) := Cardinal.mk_le_of_injective hF
  let c := Module.Free.chooseBasis (K R) (U R)
  have h2 : #(U R) ≤ #(U R →ₗ[K R] K R) := by
    rw [c.repr.toEquiv.cardinal_eq, ((c.constr (K R)ᵐᵒᵖ (M' := K R)).toEquiv.cardinal_eq).symm]
    exact Cardinal.mk_le_of_injective DFunLike.coe_injective
  have h3 := h1.trans (h2.trans hι.symm.le)
  rw [Cardinal.mk_set] at h3
  exact (Cardinal.cantor _).not_ge h3

end Setting

end DuoIN

end DartLean
