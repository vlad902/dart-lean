module

public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.RingProperties.P_75.Meta
public import Mathlib.RingTheory.Idempotents
public import DartLean.Slop.Annihilators.FiniteLocalRing

@[expose] public section

universe u

namespace DartLean

/-! # Minimal one-sided ideals of two-sided V rings are finite-dimensional

The main result, in the form needed for `T_100539`.  Let `S` be a
semiprime ring that is a V ring on both sides, and let `S f` (`f` idempotent) be a minimal left
ideal, with division ring `D = f S f`.  Then `f S` is finite-dimensional over `D`.

The proof is a **double-dual** argument that needs no Erdős–Kaplansky:

* (`VRingDual.exists_eq_mul_of_baer`) *every left-`D`-linear `ψ : f S → D` is `a ↦ a x` for some
  `x ∈ S f`*.  The left `S`-module `T` of such `ψ` (with `(s ψ)(a) = ψ (a s)`) contains `S f`
  via `x ↦ (a ↦ a x)` as an **essential** submodule (`a₀ ψ = (a ↦ a ψ(a₀))`), and `S f` is
  injective (simple over a left V ring), so it is all of `T`.  Applied to `Sᵐᵒᵖ`: every
  right-`D`-linear `φ : S f → D` is `x ↦ a x` for some `a ∈ f S`.
* (`VRingDual.DualPair.finite`) a left vector space `V` paired with `W` so that `W = V*` and
  `V = W*` (both via the pairing) is finite-dimensional: with a basis `(bᵢ)` of `V`, `W ↠ D^ι`;
  a functional on `D^ι` vanishing on `D^(ι)` but not on `1` is `β(·, v)` for some `v`, whose
  coordinates all vanish, so `v = 0` — impossible when `ι` is infinite.

`VRingDual.false_of_seq` packages the consequence used by `T_100539`: such a ring has no infinite
family `wₙ ∈ f S \ 0` with `wₙ Eₘ = δₙₘ wₙ`. -/

namespace VRingDual

open MulOpposite

/-! ### V rings pass to factor rings along any surjection -/

/-- **`P_75` descends along a surjective ring homomorphism** (the proof of `MP_4_P_75`, for an
arbitrary surjection). -/
theorem P_75_left_of_surjective {R S : Type u} [Ring R] [Ring S] (π : R →+* S)
    (hπ : Function.Surjective π) (h : P_75.left R) : P_75.left S := by
  dsimp [P_75, RingProperty.left] at h ⊢
  intro M _ _
  let _ : Module R M := Module.compHom M π
  let e := compHomSubmoduleOrderIsoOfSurjective π hπ M
  have hR : sInf {N : Submodule R M | IsCoatom N} = ⊥ := h M
  rw [Submodule.eq_bot_iff] at hR ⊢
  intro x hx
  refine hR x ?_
  rw [Submodule.mem_sInf] at hx ⊢
  intro N hN
  have hmem : x ∈ e N := hx (e N) (e.isCoatom_iff N |>.mpr hN)
  exact (mem_compHomSubmoduleOrderIsoOfSurjective π hπ M N x).mp hmem

/-- The right-handed version: `P_75.right` descends along a surjection. -/
theorem P_75_right_of_surjective {R S : Type u} [Ring R] [Ring S] (π : R →+* S)
    (hπ : Function.Surjective π) (h : P_75.right R) : P_75.right S :=
  P_75_left_of_surjective (RingHom.op π)
    (fun s => ⟨op (hπ s.unop).choose, by simp [(hπ s.unop).choose_spec]⟩) h

/-! ### The abstract double-dual lemma -/

/-- **A vector space that is the dual of its dual (via a pairing) is finite-dimensional.**
`V` is a left `D`-space, `W` an additive group with a right "action" `act` of `D`, and
`β : W → V →ₗ[D] D` a pairing, right-`D`-linear in `W`.  If every functional on `V` is `β w`
(`h1`) and every right-linear `ψ : W → D` is `β (·) v` (`h2`), then `V` is finite. -/
theorem DualPair.finite {D V W : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]
    [AddCommGroup W] (act : W → D → W) (β : W → V →ₗ[D] D)
    (hβadd : ∀ w w' v, β (w + w') v = β w v + β w' v)
    (hβact : ∀ w d v, β (act w d) v = β w v * d)
    (h1 : ∀ φ : V →ₗ[D] D, ∃ w, β w = φ)
    (h2 : ∀ ψ : W → D, (∀ w w', ψ (w + w') = ψ w + ψ w') → (∀ w d, ψ (act w d) = ψ w * d) →
      ∃ v, ∀ w, ψ w = β w v) :
    Module.Finite D V := by
  classical
  by_contra hfin
  set ι := Module.Basis.ofVectorSpaceIndex D V
  let b : Module.Basis ι D V := Module.Basis.ofVectorSpace D V
  have hinf : Infinite ι := by
    by_contra hι
    rw [not_infinite_iff_finite] at hι
    exact hfin (Module.Finite.of_basis b)
  -- `Φ : W → D^ι`, `w ↦ (β w bᵢ)ᵢ`, as a map into the left `Dᵐᵒᵖ`-module `ι → Dᵐᵒᵖ`
  let Φ : W → ι → Dᵐᵒᵖ := fun w i => op (β w (b i))
  have hΦadd : ∀ w w', Φ (w + w') = Φ w + Φ w' := fun w w' => by
    funext i; simp [Φ, hβadd]
  have hΦact : ∀ w d, Φ (act w d) = op d • Φ w := fun w d => by
    funext i; simp [Φ, hβact]
  have hΦsurj : Function.Surjective Φ := by
    intro c
    obtain ⟨w, hw⟩ := h1 (b.constr ℕ fun i => unop (c i))
    exact ⟨w, funext fun i => by simp [Φ, hw]⟩
  -- the finitely supported functions, and a functional killing them but not `1`
  let F : Submodule Dᵐᵒᵖ (ι → Dᵐᵒᵖ) := LinearMap.range (Finsupp.lcoeFun)
  have h1F : (1 : ι → Dᵐᵒᵖ) ∉ F := by
    rintro ⟨g, hg⟩
    have hsupp : ∀ i, i ∈ g.support := fun i => by
      rw [Finsupp.mem_support_iff]
      have : g i = 1 := congrFun hg i
      rw [this]; exact one_ne_zero
    exact (Set.infinite_univ (α := ι)) (g.support.finite_toSet.subset fun i _ => hsupp i)
  have hq : F.mkQ 1 ≠ 0 := by
    rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact h1F
  let bQ := Module.Basis.ofVectorSpace Dᵐᵒᵖ ((ι → Dᵐᵒᵖ) ⧸ F)
  obtain ⟨j, hj⟩ : ∃ j, bQ.repr (F.mkQ 1) j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hq (bQ.repr.injective (by ext j; rw [hcon j, map_zero, Finsupp.zero_apply]))
  let Λ : (ι → Dᵐᵒᵖ) →ₗ[Dᵐᵒᵖ] Dᵐᵒᵖ := (bQ.coord j).comp F.mkQ
  have hΛ1 : Λ 1 ≠ 0 := by simpa [Λ] using hj
  have hΛF : ∀ g ∈ F, Λ g = 0 := fun g hg => by
    simp [Λ, (Submodule.Quotient.mk_eq_zero F).mpr hg]
  -- `ψ = Λ ∘ Φ` is right-linear, hence `β (·) v`
  obtain ⟨v, hv⟩ := h2 (fun w => unop (Λ (Φ w)))
    (fun w w' => by simp [hΦadd])
    (fun w d => by simp [hΦact])
  -- every coordinate of `v` vanishes
  have hcoord : ∀ i, b.coord i v = 0 := by
    intro i
    obtain ⟨wi, hwi⟩ := h1 (b.coord i)
    have hΦwi : Φ wi ∈ F := by
      refine ⟨Finsupp.single i 1, funext fun k => ?_⟩
      simp only [Φ, hwi, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.lcoeFun_apply]
      rw [Finsupp.single_apply, Finsupp.single_apply]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik, Ne.symm hik]
    have := hv wi
    rw [hΛF _ hΦwi, unop_zero, hwi] at this
    exact this.symm
  have hv0 : v = 0 := b.forall_coord_eq_zero_iff.mp hcoord
  apply hΛ1
  obtain ⟨w, hw⟩ := hΦsurj 1
  rw [← hw, ← op_unop (Λ (Φ w)), hv w, hv0, map_zero, op_zero]

/-! ### Left-linear functionals on `f S` are right multiplications by elements of `S f` -/

section Represent

variable {S : Type u} [Ring S] (f : S)

/-- The additive maps `ψ : S → S` with `ψ (f s) = ψ s`, `ψ (f t f s) = f t f ψ s` and values in
`S f`: the left-`fSf`-linear maps `f S → S f`, extended to `S` through `s ↦ f s`. -/
def funSub : AddSubgroup (S →+ S) where
  carrier := {φ | (∀ s, φ (f * s) = φ s) ∧ (∀ t s, φ (f * t * f * s) = f * t * f * φ s) ∧
    ∀ s, φ s * f = φ s}
  add_mem' := fun {a b} ha hb => ⟨fun s => by simp [ha.1 s, hb.1 s],
    fun t s => by simp [ha.2.1 t s, hb.2.1 t s, mul_add],
    fun s => by simp [add_mul, ha.2.2 s, hb.2.2 s]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ _ => by simp, fun _ => by simp⟩
  neg_mem' := fun {a} ha => ⟨fun s => by simp [ha.1 s], fun t s => by simp [ha.2.1 t s],
    fun s => by simp [ha.2.2 s]⟩

/-- `t ∈ S` acts on `funSub f` by `(t • φ)(s) = φ (s t)`. -/
def funSmul (t : S) (φ : funSub f) : funSub f :=
  ⟨φ.val.comp (AddMonoidHom.mulRight t),
    fun s => by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulRight]
      rw [mul_assoc, φ.property.1],
    fun t' s => by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulRight]
      rw [show f * t' * f * s * t = f * t' * f * (s * t) by simp only [mul_assoc], φ.property.2.1],
    fun s => by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulRight]
      exact φ.property.2.2 _⟩

instance : Module S (funSub f) where
  smul := funSmul f
  one_smul φ := Subtype.ext (AddMonoidHom.ext fun s => by
    change φ.val (s * 1) = φ.val s; rw [mul_one])
  mul_smul a b φ := Subtype.ext (AddMonoidHom.ext fun s => by
    change φ.val (s * (a * b)) = φ.val (s * a * b); rw [mul_assoc])
  smul_zero a := Subtype.ext (AddMonoidHom.ext fun s => rfl)
  smul_add a φ ψ := Subtype.ext (AddMonoidHom.ext fun s => rfl)
  add_smul a b φ := Subtype.ext (AddMonoidHom.ext fun s => by
    change φ.val (s * (a + b)) = φ.val (s * a) + φ.val (s * b); rw [mul_add, map_add])
  zero_smul φ := Subtype.ext (AddMonoidHom.ext fun s => by
    change φ.val (s * 0) = 0; rw [mul_zero, map_zero])

theorem funSub_smul_apply (t : S) (φ : funSub f) (s : S) :
    (t • φ).val s = φ.val (s * t) := rfl

variable {f}

theorem mem_span_of_mul_eq {x : S} (hx : x * f = x) : x ∈ Ideal.span {f} :=
  Submodule.mem_span_singleton.mpr ⟨x, by rw [smul_eq_mul, hx]⟩

/-- The embedding `S f → funSub f`, `x ↦ (s ↦ f s x)`. -/
def theta (hf : IsIdempotentElem f) : (Ideal.span {f} : Ideal S) →ₗ[S] funSub f where
  toFun x := ⟨(AddMonoidHom.mulRight (x : S)).comp (AddMonoidHom.mulLeft f),
    fun s => by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulRight,
        AddMonoidHom.coe_mulLeft]
      rw [← mul_assoc, hf.eq],
    fun t s => by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulRight,
        AddMonoidHom.coe_mulLeft]
      rw [show f * (f * t * f * s) * x = (f * f) * t * f * s * x by simp only [mul_assoc],
        show f * t * f * (f * s * x) = f * t * (f * f) * s * x by simp only [mul_assoc], hf.eq],
    fun s => by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulRight,
        AddMonoidHom.coe_mulLeft]
      rw [mul_assoc, (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp x.property]⟩
  map_add' x y := Subtype.ext (AddMonoidHom.ext fun s => by simp [mul_add])
  map_smul' c x := Subtype.ext (AddMonoidHom.ext fun s => by
    change f * s * (c * x) = f * (s * c) * x
    simp only [mul_assoc])

theorem theta_apply (hf : IsIdempotentElem f) (x : (Ideal.span {f} : Ideal S)) (s : S) :
    (theta hf x).val s = f * s * x := rfl

/-- **Every left-`fSf`-linear functional on `f S` is `a ↦ a x` with `x ∈ S f`**, when `S f` is a
minimal left ideal satisfying Baer's criterion. -/
theorem exists_eq_mul_of_baer (hf : IsIdempotentElem f) (hatom : IsAtom (Ideal.span {f} : Ideal S))
    (hB : Module.Baer S (Ideal.span {f} : Ideal S)) (ψ : S →+ S)
    (h1 : ∀ s, ψ (f * s) = ψ s) (h2 : ∀ t s, ψ (f * t * f * s) = f * t * f * ψ s)
    (h3 : ∀ s, ψ s * f = ψ s) : ∃ x, x * f = x ∧ ∀ s, ψ s = f * s * x := by
  set L : Ideal S := Ideal.span {f}
  have hf0 : f ≠ 0 := fun h => hatom.1 (by
    rw [show L = Ideal.span {f} from rfl, h, Ideal.span_singleton_eq_bot])
  have hθinj : Function.Injective (theta hf) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    have hzero : ∀ s, f * s * (x : S) = 0 := fun s => by
      have := congrArg (fun φ : funSub f => φ.val s) (LinearMap.mem_ker.mp hx)
      simpa [theta_apply] using this
    have hxS : (x : S) ≠ 0 := fun h => hx0 (Subtype.ext h)
    have hle : Ideal.span {(x : S)} ≤ L := (Ideal.span_singleton_le_iff_mem _).mpr x.property
    have heq : Ideal.span {(x : S)} = L := ((hatom.le_iff).mp hle).resolve_left
      (by rw [Ideal.span_singleton_eq_bot]; exact hxS)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (heq ▸ Submodule.mem_span_singleton_self f : f ∈ Ideal.span {(x : S)})
    rw [smul_eq_mul] at hc
    apply hf0
    rw [← hf.eq]
    nth_rewrite 2 [← hc]
    rw [← mul_assoc, hzero c]
  obtain ⟨r, hr⟩ := hB.extension_property (theta hf) hθinj LinearMap.id
  have hrθ : ∀ x, r (theta hf x) = x := fun x => LinearMap.congr_fun hr x
  -- essentiality: `r φ = 0` forces `φ = 0`
  have hess : ∀ φ : funSub f, r φ = 0 → φ = 0 := by
    intro φ hφ
    by_contra hne
    obtain ⟨s₀, hs₀⟩ : ∃ s₀, φ.val s₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (Subtype.ext (AddMonoidHom.ext fun s => by simpa using hcon s))
    set d₀ := φ.val s₀ with hd₀
    have hfd : f * d₀ = d₀ := by
      have := φ.property.2.1 1 s₀
      simp only [mul_one] at this
      rw [hf.eq, φ.property.1] at this
      rw [hd₀]; exact this.symm
    have hd₀L : d₀ ∈ L := mem_span_of_mul_eq (φ.property.2.2 s₀)
    have hsm : (f * s₀) • φ = theta hf ⟨d₀, hd₀L⟩ := by
      refine Subtype.ext (AddMonoidHom.ext fun s => ?_)
      rw [funSub_smul_apply, theta_apply, ← φ.property.1, show f * (s * (f * s₀)) = f * s * f * s₀ by
        simp only [mul_assoc], φ.property.2.1, ← hd₀, mul_assoc (f * s), hfd]
    have := hrθ ⟨d₀, hd₀L⟩
    rw [← hsm, map_smul, hφ, smul_zero] at this
    exact hs₀ (congrArg Subtype.val this).symm
  let φψ : funSub f := ⟨ψ, h1, h2, h3⟩
  set x := r φψ
  have hφψ : φψ = theta hf x := by
    have := hess (φψ - theta hf x) (by rw [map_sub, hrθ, sub_self])
    exact sub_eq_zero.mp this
  refine ⟨x, (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp x.property, fun s => ?_⟩
  have := congrArg (fun φ : funSub f => φ.val s) hφψ
  simpa [theta_apply, φψ] using this

end Represent

/-! ### The corner `f S f`, the left `D`-space `f S`, and the pairing with `S f` -/

section Pairing

variable {S : Type u} [Ring S] {f : S}

theorem corner_mem (hf : IsIdempotentElem f) {x : S} (h1 : f * x = x) (h2 : x * f = x) :
    x ∈ Subsemigroup.corner f :=
  (Subsemigroup.mem_corner_iff hf).mpr ⟨h1, h2⟩

/-- `f S`, as an additive subgroup of `S`. -/
def leftSub (f : S) : AddSubgroup S where
  carrier := {a | f * a = a}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [mul_add, ha, hb]
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simp only [Set.mem_ofPred_eq] at ha ⊢; rw [mul_neg, ha]

/-- `f S` as a type, indexed by the idempotency proof so that it can carry the `fSf`-action. -/
def LeftPart (_hf : IsIdempotentElem f) : Type u := leftSub f

instance (hf : IsIdempotentElem f) : AddCommGroup (LeftPart hf) :=
  inferInstanceAs (AddCommGroup (leftSub f))

/-- The left `f S f`-module structure on `f S`. -/
instance (hf : IsIdempotentElem f) : Module hf.Corner (LeftPart hf) where
  smul d a := (⟨d.val * (a : leftSub f).val, by
    change f * (d.val * _) = d.val * _
    rw [← mul_assoc, Corner.mul_val hf d]⟩ : leftSub f)
  one_smul a := Subtype.ext ((a : leftSub f).property)
  mul_smul d d' a := Subtype.ext (mul_assoc d.val d'.val (a : leftSub f).val)
  smul_zero d := Subtype.ext (mul_zero d.val)
  smul_add d a b := Subtype.ext (mul_add d.val (a : leftSub f).val (b : leftSub f).val)
  add_smul d d' a := Subtype.ext (add_mul d.val d'.val (a : leftSub f).val)
  zero_smul a := Subtype.ext (zero_mul (a : leftSub f).val)

/-- The underlying element of `S`. -/
def LeftPart.val {hf : IsIdempotentElem f} (a : LeftPart hf) : S := Subtype.val (a : leftSub f)

theorem LeftPart.mul_val {hf : IsIdempotentElem f} (a : LeftPart hf) : f * a.val = a.val :=
  (a : leftSub f).property

/-- Build an element of `f S`. -/
def LeftPart.mk (hf : IsIdempotentElem f) (a : S) (ha : f * a = a) : LeftPart hf :=
  (⟨a, ha⟩ : leftSub f)

@[simp] theorem LeftPart.val_mk (hf : IsIdempotentElem f) (a : S) (ha : f * a = a) :
    (LeftPart.mk hf a ha).val = a := rfl

theorem LeftPart.ext {hf : IsIdempotentElem f} {a b : LeftPart hf} (h : a.val = b.val) : a = b :=
  Subtype.ext h

@[simp] theorem LeftPart.val_add {hf : IsIdempotentElem f} (a b : LeftPart hf) :
    (a + b).val = a.val + b.val := rfl

@[simp] theorem LeftPart.val_smul {hf : IsIdempotentElem f} (d : hf.Corner) (a : LeftPart hf) :
    (d • a).val = d.val * a.val := rfl

/-- The right action of `D = f S f` on `S f`. -/
def act (hf : IsIdempotentElem f) (w : (Ideal.span {f} : Ideal S)) (d : hf.Corner) :
    (Ideal.span {f} : Ideal S) :=
  ⟨w.val * d.val, mem_span_of_mul_eq (by rw [mul_assoc, Corner.val_mul hf d])⟩

/-- The pairing `f S × S f → f S f`, `(a, w) ↦ a w`, as a left `D`-linear functional in `a`. -/
def pair (hf : IsIdempotentElem f) (w : (Ideal.span {f} : Ideal S)) :
    LeftPart hf →ₗ[hf.Corner] hf.Corner where
  toFun a := ⟨a.val * w.val, corner_mem hf (by rw [← mul_assoc, a.mul_val])
    (by rw [mul_assoc, (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp w.property])⟩
  map_add' a b := Subtype.ext (by
    change (a + b).val * w.val = a.val * w.val + b.val * w.val
    rw [LeftPart.val_add, add_mul])
  map_smul' d a := Subtype.ext (by
    change d.val * a.val * w.val = d.val * (a.val * w.val)
    rw [mul_assoc])

@[simp] theorem pair_apply_val (hf : IsIdempotentElem f) (w : (Ideal.span {f} : Ideal S))
    (a : LeftPart hf) : (pair hf w a).val = a.val * w.val := rfl

/-- `S f` minimal: every nonzero `d ∈ f S f` has a left inverse in `f S f`. -/
theorem exists_mul_eq_one (hf : IsIdempotentElem f) (hatom : IsAtom (Ideal.span {f} : Ideal S))
    (d : hf.Corner) (hd : d ≠ 0) : ∃ d' : hf.Corner, d' * d = 1 := by
  have hdS : d.val ≠ 0 := fun h => hd (Subtype.ext h)
  have hle : Ideal.span {d.val} ≤ Ideal.span {f} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (mem_span_of_mul_eq (Corner.val_mul hf d))
  have heq := ((hatom.le_iff).mp hle).resolve_left (by rw [Ideal.span_singleton_eq_bot]; exact hdS)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (heq ▸ Submodule.mem_span_singleton_self f : f ∈ Ideal.span {d.val})
  rw [smul_eq_mul] at hc
  refine ⟨⟨f * c * f, corner_mem hf (by rw [← mul_assoc, ← mul_assoc, hf.eq])
    (by rw [mul_assoc, hf.eq])⟩, Subtype.ext ?_⟩
  change f * c * f * d.val = f
  rw [mul_assoc (f * c), Corner.mul_val hf d, mul_assoc, hc, hf.eq]

/-- `S f` minimal: `f S f` is a division ring. -/
theorem isUnit_or_eq_zero (hf : IsIdempotentElem f) (hatom : IsAtom (Ideal.span {f} : Ideal S))
    (d : hf.Corner) : IsUnit d ∨ d = 0 := by
  by_cases hd : d = 0
  · exact Or.inr hd
  left
  have hf0 : f ≠ 0 := fun h => hatom.1 (by rw [h, Ideal.span_singleton_eq_bot])
  have := DartLean.FiniteLocalRing.corner_nontrivial hf hf0
  obtain ⟨d', hd'⟩ := exists_mul_eq_one hf hatom d hd
  have hd'0 : d' ≠ 0 := fun h => one_ne_zero (by rw [← hd', h, zero_mul])
  obtain ⟨d'', hd''⟩ := exists_mul_eq_one hf hatom d' hd'0
  have hdd : d'' = d := by rw [← mul_one d'', ← hd', ← mul_assoc, hd'', one_mul]
  rw [hdd] at hd''
  exact ⟨⟨d, d', hd'', hd'⟩, rfl⟩

/-- **(R2) Left `D`-linear functionals on `f S` come from `S f`** (left V). -/
theorem exists_pair_eq (hf : IsIdempotentElem f) (hatom : IsAtom (Ideal.span {f} : Ideal S))
    (hB : Module.Baer S (Ideal.span {f} : Ideal S)) (φ : LeftPart hf →ₗ[hf.Corner] hf.Corner) :
    ∃ w, pair hf w = φ := by
  have hfs : ∀ s : S, f * (f * s) = f * s := fun s => by rw [← mul_assoc, hf.eq]
  have hff := hfs
  let ψ : S →+ S :=
    { toFun := fun s => (φ (LeftPart.mk hf (f * s) (hfs s))).val
      map_zero' := by
        rw [show LeftPart.mk hf (f * 0) (hfs 0) = 0 from LeftPart.ext (by simp; rfl), map_zero]
        rfl
      map_add' := fun s t => by
        rw [show LeftPart.mk hf (f * (s + t)) (hfs _) = LeftPart.mk hf (f * s) (hfs s) +
          LeftPart.mk hf (f * t) (hfs t) from LeftPart.ext (by simp [mul_add]), map_add]
        rfl }
  have hψ : ∀ s, ψ s = (φ (LeftPart.mk hf (f * s) (hfs s))).val := fun s => rfl
  obtain ⟨x, hxf, hx⟩ := exists_eq_mul_of_baer hf hatom hB ψ
    (fun s => by
      rw [hψ, hψ]
      congr 2
      exact LeftPart.ext (by simp [hfs]))
    (fun t s => by
      rw [hψ, hψ]
      let d : hf.Corner := ⟨f * t * f, corner_mem hf (by rw [← mul_assoc, ← mul_assoc, hf.eq])
        (by rw [mul_assoc, hf.eq])⟩
      have : LeftPart.mk hf (f * (f * t * f * s)) (hfs _) = d • LeftPart.mk hf (f * s) (hfs s) :=
        LeftPart.ext (by
          change f * (f * t * f * s) = (f * t * f) * (f * s)
          simp only [mul_assoc, hff])
      rw [this, map_smul]
      rfl)
    (fun s => Corner.val_mul hf _)
  refine ⟨⟨x, mem_span_of_mul_eq hxf⟩, LinearMap.ext fun a => Subtype.ext ?_⟩
  rw [pair_apply_val]
  have ha : LeftPart.mk hf (f * a.val) (hfs _) = a := LeftPart.ext (by simp [a.mul_val])
  have := hx a.val
  rw [hψ, ha, a.mul_val] at this
  exact this.symm

open MulOpposite in
/-- **(R1) Right `D`-linear functionals on `S f` come from `f S`** (right V, via `Sᵐᵒᵖ`). -/
theorem exists_forall_eq_pair (hf : IsIdempotentElem f)
    (hatom' : IsAtom (Ideal.span {op f} : Ideal Sᵐᵒᵖ))
    (hB' : Module.Baer Sᵐᵒᵖ (Ideal.span {op f} : Ideal Sᵐᵒᵖ))
    (ψ : (Ideal.span {f} : Ideal S) → hf.Corner) (hadd : ∀ w w', ψ (w + w') = ψ w + ψ w')
    (hact : ∀ w d, ψ (act hf w d) = ψ w * d) : ∃ v, ∀ w, ψ w = pair hf w v := by
  have hf' : IsIdempotentElem (op f) := by
    change op f * op f = op f; rw [← op_mul, hf.eq]
  have hff : ∀ s : S, f * (f * s) = f * s := fun s => by rw [← mul_assoc, hf.eq]
  have hmem : ∀ s : S, s * f ∈ (Ideal.span {f} : Ideal S) := fun s =>
    mem_span_of_mul_eq (by rw [mul_assoc, hf.eq])
  let ψ' : Sᵐᵒᵖ →+ Sᵐᵒᵖ :=
    { toFun := fun s' => op (ψ ⟨unop s' * f, hmem _⟩).val
      map_zero' := by
        rw [show (⟨unop (0 : Sᵐᵒᵖ) * f, hmem _⟩ : (Ideal.span {f} : Ideal S)) = 0 from
          Subtype.ext (by simp)]
        have : ψ 0 = 0 := by
          have h0 := hadd 0 0; rw [add_zero] at h0; simpa using h0
        rw [this]; rfl
      map_add' := fun s t => by
        rw [show (⟨unop (s + t) * f, hmem _⟩ : (Ideal.span {f} : Ideal S)) =
          ⟨unop s * f, hmem _⟩ + ⟨unop t * f, hmem _⟩ from Subtype.ext (by simp [add_mul]),
          hadd]
        rfl }
  have hψ' : ∀ s', ψ' s' = op (ψ ⟨unop s' * f, hmem _⟩).val := fun _ => rfl
  obtain ⟨x', hx'f, hx'⟩ := exists_eq_mul_of_baer hf' hatom' hB' ψ'
    (fun s => by
      rw [hψ', hψ']
      congr 3
      exact Subtype.ext (by simp [mul_assoc, hf.eq]))
    (fun t s => by
      rw [hψ', hψ']
      let d : hf.Corner := ⟨f * unop t * f, corner_mem hf
        (by rw [← mul_assoc, ← mul_assoc, hf.eq]) (by rw [mul_assoc, hf.eq])⟩
      have : (⟨unop (op f * t * op f * s) * f, hmem _⟩ : (Ideal.span {f} : Ideal S)) =
          act hf ⟨unop s * f, hmem _⟩ d := Subtype.ext (by
        change unop (op f * t * op f * s) * f = unop s * f * (f * unop t * f)
        simp only [unop_mul, unop_op, mul_assoc, hf.eq, hff])
      rw [this, hact]
      change op ((ψ _).val * (f * unop t * f)) = _
      rw [op_mul, op_mul, op_mul, op_unop]
      simp only [mul_assoc])
    (fun s => by
      rw [hψ', ← op_mul, Corner.mul_val hf])
  refine ⟨LeftPart.mk hf (unop x') (by
    have := congrArg unop hx'f; rwa [unop_mul, unop_op] at this), fun w => Subtype.ext ?_⟩
  rw [pair_apply_val, LeftPart.val_mk]
  have := congrArg unop (hx' (op w.val))
  rw [hψ', unop_op, unop_mul, unop_mul, unop_op, unop_op] at this
  rw [show (⟨w.val * f, hmem _⟩ : (Ideal.span {f} : Ideal S)) = w from
    Subtype.ext ((TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp w.property)] at this
  rw [this, (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp w.property]

end Pairing

/-! ### The finite-dimensionality consequence -/

section Main

variable {S : Type u} [Ring S] {f : S}

/-- `LeftPart.val` as an additive map. -/
def LeftPart.valHom (hf : IsIdempotentElem f) : LeftPart hf →+ S := (leftSub f).subtype

theorem LeftPart.valHom_apply (hf : IsIdempotentElem f) (a : LeftPart hf) :
    LeftPart.valHom hf a = a.val := rfl

open MulOpposite in
/-- In a semiprime ring, `S f` minimal forces `f S` minimal: `Sᵐᵒᵖ (op f)` is an atom. -/
theorem isAtom_span_op (hf : IsIdempotentElem f) (hatom : IsAtom (Ideal.span {f} : Ideal S))
    (hsemi : ∀ a : S, (∀ r, a * r * a = 0) → a = 0) :
    IsAtom (Ideal.span {op f} : Ideal Sᵐᵒᵖ) := by
  have hf0 : f ≠ 0 := fun h => hatom.1 (by rw [h, Ideal.span_singleton_eq_bot])
  refine ⟨by rw [Ne, Ideal.span_singleton_eq_bot]; exact fun h => hf0 (by simpa using congrArg unop h), fun J hJ => ?_⟩
  by_contra hJ0
  obtain ⟨a', ha'J, ha'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hJ.le ha'J)
  rw [smul_eq_mul] at hc
  have hfa : f * unop a' = unop a' := by
    rw [← hc, unop_mul, unop_op, ← mul_assoc, hf.eq]
  have ha0 : unop a' ≠ 0 := fun h => ha'0 (by rw [← op_unop a', h, op_zero])
  obtain ⟨s, hs⟩ : ∃ s, unop a' * s * f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine ha0 (hsemi _ fun r => ?_)
    calc unop a' * r * unop a' = unop a' * r * f * unop a' := by
          rw [mul_assoc (unop a' * r) f, hfa]
      _ = 0 := by rw [hcon r, zero_mul]
  let d : hf.Corner := ⟨unop a' * s * f, corner_mem hf
    (by rw [← mul_assoc, ← mul_assoc, hfa]) (by rw [mul_assoc, hf.eq])⟩
  obtain ⟨u, hu⟩ := (isUnit_or_eq_zero hf hatom d).resolve_right
    (fun h => hs (congrArg Subtype.val h))
  have hdu : d * ↑u⁻¹ = 1 := by rw [← hu]; exact u.mul_inv
  obtain ⟨z, hz⟩ : ∃ z : S, unop a' * s * f * z = f :=
    ⟨(↑u⁻¹ : hf.Corner).val, congrArg Subtype.val hdu⟩
  have hfeq : unop a' * (s * f * z) = f := by simpa only [mul_assoc] using hz
  apply hJ.ne
  refine le_antisymm hJ.le ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  have : op f = op (s * f * z) * a' := by
    conv_rhs => rw [← op_unop a', ← op_mul, hfeq]
  rw [SetLike.mem_coe, this]
  exact J.mul_mem_left _ ha'J

/-- Consequence.  In a semiprime ring that is a V ring on both sides, with `S f` a
minimal left ideal (`f` idempotent), there is no infinite family `wₙ ∈ f S \ 0` with
`wₙ Eₘ = δₙₘ wₙ`: such a family is `f S f`-linearly independent in the finite-dimensional
`f S` (`DualPair.finite`, with `exists_pair_eq` and `exists_forall_eq_pair`). -/
theorem false_of_seq (hL : P_75.left S) (hR : P_75.right S)
    (hsemi : ∀ a : S, (∀ r, a * r * a = 0) → a = 0) (hf : IsIdempotentElem f)
    (hatom : IsAtom (Ideal.span {f} : Ideal S)) (E w : ℕ → S) (hfw : ∀ n, f * w n = w n)
    (hwE : ∀ n m, n ≠ m → w n * E m = 0) (hwE' : ∀ n, w n * E n = w n) (hw0 : ∀ n, w n ≠ 0) :
    False := by
  classical
  have hf0 : f ≠ 0 := fun h => hatom.1 (by rw [h, Ideal.span_singleton_eq_bot])
  have := DartLean.FiniteLocalRing.corner_nontrivial hf hf0
  let _ : DivisionRing hf.Corner := DivisionRing.ofIsUnitOrEqZero (isUnit_or_eq_zero hf hatom)
  have hatom' := isAtom_span_op hf hatom hsemi
  have : IsSimpleModule S (Ideal.span {f} : Ideal S) := isSimpleModule_iff_isAtom.mpr hatom
  have hB : Module.Baer S (Ideal.span {f} : Ideal S) := P75.baer_of_simple hL
  have : IsSimpleModule Sᵐᵒᵖ (Ideal.span {MulOpposite.op f} : Ideal Sᵐᵒᵖ) :=
    isSimpleModule_iff_isAtom.mpr hatom'
  have hB' : Module.Baer Sᵐᵒᵖ (Ideal.span {MulOpposite.op f} : Ideal Sᵐᵒᵖ) :=
    P75.baer_of_simple hR
  have hfin : Module.Finite hf.Corner (LeftPart hf) :=
    DualPair.finite (act hf) (pair hf)
      (fun w w' a => Subtype.ext (by
        change a.val * (w.val + w'.val) = a.val * w.val + a.val * w'.val; rw [mul_add]))
      (fun w d a => Subtype.ext (by
        change a.val * (w.val * d.val) = a.val * w.val * d.val; rw [mul_assoc]))
      (exists_pair_eq hf hatom hB)
      (fun ψ hadd hact => exists_forall_eq_pair hf hatom' hB' ψ hadd hact)
  let v : ℕ → LeftPart hf := fun n => LeftPart.mk hf (w n) (hfw n)
  have hli : LinearIndependent hf.Corner v := by
    rw [linearIndependent_iff']
    intro t g hsum i hi
    by_contra hgi
    have h := congrArg (fun z : LeftPart hf => LeftPart.valHom hf z * E i) hsum
    simp only [map_sum, LeftPart.valHom_apply, LeftPart.val_smul, Finset.sum_mul] at h
    rw [Finset.sum_eq_single i (fun j _ hji => by
        simp only [v, LeftPart.val_mk]; rw [mul_assoc, hwE j i hji, mul_zero])
      (fun h' => absurd hi h')] at h
    simp only [v, LeftPart.val_mk, mul_assoc, hwE'] at h
    have hinv := congrArg Subtype.val (inv_mul_cancel₀ (G₀ := hf.Corner) hgi)
    change ((g i)⁻¹).val * (g i).val = f at hinv
    apply hw0 i
    rw [← hfw i, ← hinv, mul_assoc, h]
    change ((g i)⁻¹).val * (0 * E i) = 0
    rw [zero_mul, mul_zero]
  exact Module.Finite.not_linearIndependent_of_infinite v hli

end Main

end VRingDual

end DartLean
