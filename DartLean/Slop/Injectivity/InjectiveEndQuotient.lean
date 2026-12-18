module

public import DartLean.Slop.CSContinuous.QuasiContinuousNonIBN
public import DartLean.Slop.CSContinuous.QuasiContinuousNonsingularHull
public import DartLean.Slop.Injectivity.InjectiveDirectlyFiniteStablyFinite
public import DartLean.Slop.Regular.GoodearlPrimitive
public import DartLean.Slop.Regular.GoodearlBergmanRegular
public import DartLean.Slop.Regular.InternalCancellation

@[expose] public section

/-! # The endomorphism quotient of an injective module

The ideal of endomorphisms with essential kernel is the Jacobson radical.
The quotient is regular and right CS. A maximal independent family of injective
images with projections in a given right ideal determines its essential closure.
-/

namespace DartLean.InjectiveEndQuotient

open MulOpposite QCNonsingular

universe u

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]

local notation "A" => Module.End R E
local notation "Δ" => QCNonIBN.singularIdeal R E
local notation "Q" => (A ⧸ Δ)
local notation "π" => Ideal.Quotient.mk Δ

theorem regular (hE : Module.Injective R E) : IsVonNeumannRegular Q := by
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, hg⟩ := QCNonIBN.exists_sub_mem hE f
  exact ⟨π g, by rw [← map_mul, ← map_mul, Ideal.Quotient.eq]; exact hg⟩

theorem singular_eq_jacobson (hE : Module.Injective R E) : Δ = Ring.jacobson A := by
  have h := Ideal.comap_jacobson_of_surjective (f := π)
    Ideal.Quotient.mk_surjective (K := (⊥ : Ideal Q))
  rw [Ideal.jacobson_bot, jacobson_eq_bot_of_isVonNeumannRegular (regular hE),
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h
  exact le_antisymm (fun a ha => InjectiveStablyFinite.mem_jacobson_of_isEssential_ker hE ha)
    (h.symm ▸ (Ideal.jacobson_bot.symm.trans_le (Ideal.jacobson_mono bot_le)))

private theorem project_idempotent {D C : Submodule R E} (h : IsCompl D C) :
    IsIdempotentElem (proj h) := by
  ext x
  change proj h (proj h x) = proj h x
  exact proj_of_mem h (proj_mem h x)

private theorem project_range {D C : Submodule R E} (h : IsCompl D C) :
    LinearMap.range (proj h) = D := by
  refine le_antisymm ?_ fun x hx => ⟨x, proj_of_mem h hx⟩
  rintro _ ⟨x, rfl⟩
  exact proj_mem h x

private theorem idem_apply_of_mem_range {p : A} (hp : IsIdempotentElem p)
    {x : E} (hx : x ∈ LinearMap.range p) : p x = x := by
  obtain ⟨y, rfl⟩ := hx
  exact congrArg (fun f : A => f y) hp.eq

/-- A nonzero projection remains nonzero modulo the ideal of essential kernels. -/
theorem nonzero_of_proj {p : A} (hp : IsIdempotentElem p)
    (hne : LinearMap.range p ≠ ⊥) : π p ≠ 0 := by
  intro hpz
  have hk := (QCNonIBN.mem_singularIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hpz)) _ hne
  apply hk
  rw [eq_bot_iff]
  intro x hx
  have hx0 : p x = 0 := hx.1
  rw [idem_apply_of_mem_range hp hx.2] at hx0
  exact hx0

/-- If an idempotent in the endomorphism quotient is represented by `f`, its
essential kernel for `f²-f` splits into the zero and fixed parts of `f`.
The projection onto an injective hull of the fixed part agrees there with `f`. -/
theorem lift_idempotent (hE : Module.Injective R E) (f : A)
    (hf : IsIdempotentElem (π f)) :
    ∃ p : A, IsIdempotentElem p ∧ π p = π f := by
  let K := LinearMap.ker (f * f - f)
  have hK : IsEssential K := QCNonIBN.mem_singularIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_sub, map_mul, hf.eq, sub_self]))
  let B := LinearMap.ker (1 - f)
  obtain ⟨D, hBD, _, ⟨C, hDC⟩, _⟩ := exists_isCompl_isEssentialIn_of_injective hE B
  let p₀ := proj hDC
  have hdis : Disjoint D (LinearMap.ker f) := by
    rw [disjoint_iff]
    by_contra h
    have hzero := hBD.2 _ inf_le_left h
    apply hzero
    rw [eq_bot_iff]
    intro x hx
    have hfix : x - f x = 0 := hx.1
    have hx0 : f x = 0 := hx.2.2
    simpa [hx0] using hfix
  have hinj : Function.Injective (f.domRestrict D) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (Submodule.disjoint_def.mp hdis x x.property hx)
  obtain ⟨s, hs⟩ := hE.out (f.domRestrict D) hinj D.subtype
  let p := p₀ ∘ₗ s ∘ₗ f
  have hfixD (x : E) (hx : x ∈ D) : p x = x := by
    change p₀ (s (f x)) = x
    have hsx : s (f x) = x := hs ⟨x, hx⟩
    rw [hsx]
    exact proj_of_mem hDC hx
  refine ⟨p, ?_, Ideal.Quotient.eq.mpr (QCNonIBN.mem_singularIdeal.mpr (hK.mono ?_))⟩
  · ext x
    change p (p x) = p x
    exact hfixD _ (proj_mem hDC _)
  · intro x hx
    change p x - f x = 0
    have hfx : f (f x) = f x := sub_eq_zero.mp hx
    have hxB : f x ∈ B := by change f x - f (f x) = 0; rw [hfx, sub_self]
    have hsf : s (f x) = f x := by simpa only [LinearMap.domRestrict_apply,
      Submodule.subtype_apply, hfx] using hs ⟨f x, hBD.le hxB⟩
    change p₀ (s (f x)) - f x = 0
    rw [hsf, proj_of_mem hDC (hBD.le hxB), sub_self]

private theorem exists_injective_disjoint (hE : Module.Injective R E)
    {B : Submodule R E} (hB : ¬ IsEssential B) :
    ∃ D : Submodule R E, D ≠ ⊥ ∧ Module.Injective R D ∧ Disjoint D B := by
  classical
  obtain ⟨X, hX⟩ := not_forall.mp hB
  obtain ⟨hX0, hBX⟩ := not_imp.mp hX
  obtain ⟨D, hXD, _, _, hD⟩ := exists_isCompl_isEssentialIn_of_injective hE X
  have hd : D ≠ ⊥ := fun hz => hX0 (le_bot_iff.mp (hz ▸ hXD.le))
  refine ⟨D, hd, hD, disjoint_iff.mpr ?_⟩
  by_contra hn
  apply hXD.2 _ inf_le_left hn
  exact le_bot_iff.mp (le_trans (inf_le_inf_left X inf_le_right) (by rw [inf_comm, not_not.mp hBX]))

private theorem factors_of_range_le {f g : A} {D : Submodule R E}
    (hf : Function.Injective (f.domRestrict D))
    (hg : LinearMap.range g ≤ LinearMap.range (f.domRestrict D)) :
    ∃ a : A, g = f * a := by
  let e := LinearEquiv.ofInjective (f.domRestrict D) hf
  let a := D.subtype ∘ₗ e.symm.toLinearMap ∘ₗ g.codRestrict _ (fun x => hg ⟨x, rfl⟩)
  refine ⟨a, ?_⟩
  ext x
  exact (congrArg Subtype.val (e.apply_symm_apply ⟨g x, hg ⟨x, rfl⟩⟩)).symm

private theorem injective_domRestrict_of_disjoint {D : Submodule R E} {f : A}
    (h : Disjoint D (LinearMap.ker f)) : Function.Injective (f.domRestrict D) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  exact Subtype.ext (Submodule.disjoint_def.mp h x x.property hx)

private theorem range_domRestrict_ne_bot {D : Submodule R E} {f : A}
    (hD : D ≠ ⊥) (hf : Function.Injective (f.domRestrict D)) :
    LinearMap.range (f.domRestrict D) ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hD
  intro hz
  have h : (f.domRestrict D) ⟨x, hx⟩ ∈ LinearMap.range (f.domRestrict D) := ⟨_, rfl⟩
  rw [hz, Submodule.mem_bot, ← map_zero (f.domRestrict D)] at h
  exact hx0 (congrArg Subtype.val (hf h))

private theorem mem_span_op_iff {p a : Q} (hp : IsIdempotentElem p) :
    op a ∈ (Ideal.span {op p} : Ideal Qᵐᵒᵖ) ↔ p * a = a := by
  have hpo : IsIdempotentElem (op p) := by
    change op p * op p = op p
    rw [← op_mul, hp.eq]
  exact (TauCeti.mem_span_singleton_iff_mul_eq_self hpo).trans
    ⟨fun h => congrArg unop h, fun h => op_injective.eq_iff.mpr h⟩

private theorem finite_sum_in_ideal (hE : Module.Injective R E) (L : Ideal Qᵐᵒᵖ)
    {F : Set (Submodule R E)} (hF : sSupIndep F)
    (hproj : ∀ D ∈ F, ∃ p : A, IsIdempotentElem p ∧ LinearMap.range p = D ∧ op (π p) ∈ L)
    (s : Finset (Submodule R E)) (hs : ↑s ⊆ F) :
    ∃ b : A, op (π b) ∈ L ∧ ∀ x ∈ ⨆ D ∈ s, D, b x = x := by
  classical
  have hpick (D : F) : ∃ p : A, op (π p) ∈ L ∧
      (∀ x ∈ (D : Submodule R E), p x = x) ∧
      ∀ x ∈ sSup (F \ {(D : Submodule R E)}), p x = 0 := by
    obtain ⟨p, hp, hr, hm⟩ := hproj _ D.property
    let B := sSup (F \ {(D : Submodule R E)})
    have hDinj : Module.Injective R (D : Submodule R E) := by
      rw [← hr]
      exact injective_of_isCompl hE (LinearMap.IsIdempotentElem.isCompl hp)
    have hinj : Function.Injective (D.val.subtype.coprod B.subtype) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨d, b⟩ h
      simp only [LinearMap.coprod_apply, Submodule.coe_subtype] at h
      have hdb : (d : E) ∈ B := by
        rw [show (d : E) = -(b : E) from eq_neg_of_add_eq_zero_left h]
        exact neg_mem b.property
      have hd0 : (d : E) = 0 := Submodule.disjoint_def.mp (show Disjoint D.val B from hF D.property) d d.property hdb
      have hb0 : (b : E) = 0 := by simpa [hd0] using h
      exact Prod.ext (Subtype.ext hd0) (Subtype.ext hb0)
    obtain ⟨g, hg⟩ := hDinj.out (D.val.subtype.coprod B.subtype) hinj
      (LinearMap.fst R D.val B)
    let a : A := D.val.subtype ∘ₗ g
    have hpa : p * a = a := by
      ext x
      exact idem_apply_of_mem_range hp (hr ▸ (g x).property)
    refine ⟨a, ?_, ?_, ?_⟩
    · rw [← hpa, map_mul, op_mul]
      exact L.mul_mem_left _ hm
    · intro x hx
      simpa [a] using congrArg Subtype.val (hg (⟨x, hx⟩, 0))
    · intro x hx
      simpa [a] using congrArg Subtype.val (hg (0, ⟨x, hx⟩))
  choose b hb hfix hzero using hpick
  let i (d : s) : F := ⟨d.val, hs d.property⟩
  let a : A := ∑ d : s, b (i d)
  refine ⟨a, ?_, ?_⟩
  · change opAddEquiv (π (∑ d : s, b (i d))) ∈ L
    rw [map_sum, map_sum]
    exact L.sum_mem (fun d _ => hb (i d))
  · have hle : (⨆ D ∈ s, D) ≤ LinearMap.ker (a - 1) := by
      refine iSup₂_le fun D hD x hx => ?_
      let d : s := ⟨D, hD⟩
      have ha : a x = x := by
        change (∑ d : s, b (i d)) x = x
        rw [LinearMap.sum_apply, Finset.sum_eq_single d]
        · exact hfix (i d) x hx
        · intro d' _ hne
          have hh : D ∈ F \ {(i d' : Submodule R E)} := by
            refine ⟨hs hD, ?_⟩
            intro he
            apply hne
            exact Subtype.ext (Set.mem_singleton_iff.mp he).symm
          exact hzero (i d') x (le_sSup hh hx)
        · simp
      change a x - x = 0
      exact sub_eq_zero.mpr ha
    intro x hx
    exact sub_eq_zero.mp (hle hx)

/-- The endomorphism ring modulo its essential-kernel ideal is right CS. -/
theorem isCSRing_op (hE : Module.Injective R E) : IsCSRing Qᵐᵒᵖ := by
  classical
  intro L
  let Good : Set (Submodule R E) := {D | D ≠ ⊥ ∧
    ∃ p : A, IsIdempotentElem p ∧ LinearMap.range p = D ∧ op (π p) ∈ L}
  obtain ⟨F, hF⟩ := zorn_subset {F : Set (Submodule R E) | F ⊆ Good ∧ sSupIndep F} (by
    intro c hcS hc
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun t ht => (hcS ht).1, ?_⟩,
      fun t ht => Set.subset_sUnion_of_mem ht⟩
    exact iSupIndep_sUnion_of_directed hc.directedOn fun t ht => (hcS ht).2)
  obtain ⟨hFG, hind⟩ := hF.prop
  obtain ⟨D, hess, _, ⟨D', hD⟩, _⟩ := exists_isCompl_isEssentialIn_of_injective hE (sSup F)
  let p := proj hD
  have hp := project_idempotent hD
  have hπp := hp.map π
  have hop : IsIdempotentElem (op (π p)) := by
    change op (π p) * op (π p) = op (π p)
    rw [← op_mul, hπp.eq]
  let J := (Ideal.span {op (π p)} : Ideal Qᵐᵒᵖ)
  refine ⟨J, ⟨_, IsIdempotentElem.isCompl_span_singleton_one_sub hop⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (unop x)
    have hx' : op (π f) = x := congrArg op hf
    rw [← hx', mem_span_op_iff hπp, ← map_mul]
    by_contra hn
    let g := f - p * f
    have hg : ¬ IsEssential (LinearMap.ker g) := fun hk =>
      hn (Ideal.Quotient.eq.mpr (QCNonIBN.mem_singularIdeal.mpr
        (show IsEssential (LinearMap.ker (p * f - f)) from hk.mono fun y hy => by
          change p (f y) - f y = 0
          exact sub_eq_zero.mpr (sub_eq_zero.mp hy).symm)))
    obtain ⟨U, hU, hUi, hUg⟩ := exists_injective_disjoint hE hg
    have hfU : Function.Injective (f.domRestrict U) :=
      injective_domRestrict_of_disjoint (hUg.mono_right (fun y hy => by
        change f y - p (f y) = 0
        have hy' : f y = 0 := hy
        rw [hy', map_zero, sub_self]))
    let V := LinearMap.range (f.domRestrict U)
    have hV := range_domRestrict_ne_bot hU hfU
    have hVi : Module.Injective R V := injective_of_linearEquiv (LinearEquiv.ofInjective _ hfU) hUi
    have hVD : Disjoint V D := by
      rw [Submodule.disjoint_def]
      rintro z ⟨y, rfl⟩ hy
      have hgy : (y : E) ∈ LinearMap.ker g := by
        change f y - p (f y) = 0
        have hpy : p (f y) = f y := proj_of_mem hD hy
        rw [hpy, sub_self]
      have hy0 := Submodule.disjoint_def.mp hUg y y.property hgy
      change f (y : E) = 0
      rw [hy0, map_zero]
    obtain ⟨V', hVV'⟩ := exists_isCompl_of_injective hVi
    obtain ⟨a, ha⟩ := factors_of_range_le hfU (show LinearMap.range (proj hVV') ≤ V by
      rw [project_range])
    have hgood : V ∈ Good := ⟨hV, proj hVV', project_idempotent hVV', project_range hVV',
      by rw [ha, map_mul, op_mul, hx']; exact L.mul_mem_left _ hx⟩
    have hdis := hVD.mono_right hess.le
    have hnot : V ∉ F := fun hm => hV (hdis.eq_bot_of_le (le_sSup hm))
    apply hnot
    apply hF.2 ?_ (Set.subset_insert _ _) (Set.mem_insert _ _)
    exact ⟨Set.insert_subset hgood hFG,
      GoodearlPrimitive.sSupIndep_insert_of_disjoint hind hnot hdis⟩
  · intro K hK hK0 hdisj
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff K).mp hK0
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (unop x)
    have hax : op (π a) = x := congrArg op ha
    let f := p * a
    have hπf : π f = π a := by
      rw [map_mul]
      exact (mem_span_op_iff hπp).mp (hax ▸ hK hx)
    have hfK : op (π f) ∈ K := by rw [hπf, hax]; exact hx
    have hf : ¬ IsEssential (LinearMap.ker f) := by
      intro h
      have hz : π f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (QCNonIBN.mem_singularIdeal.mpr h)
      exact hx0 (by rw [← hax, ← hπf, hz, op_zero])
    obtain ⟨V, hV, hVi, hVf⟩ := exists_injective_disjoint hE hf
    have hfV := injective_domRestrict_of_disjoint hVf
    let W := LinearMap.range (f.domRestrict V)
    have hW : W ≠ ⊥ := range_domRestrict_ne_bot hV hfV
    have hWD : W ≤ D := by
      rintro _ ⟨y, rfl⟩
      exact proj_mem hD (a y)
    obtain ⟨z, ⟨hzF, hzW⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp (hess.2 W hWD hW)
    obtain ⟨s, hs, hzs⟩ := Submodule.mem_sSup_iff_exists_finset.mp hzF
    obtain ⟨b, hb, hbf⟩ := finite_sum_in_ideal hE L hind (fun U hU => (hFG hU).2) s hs
    obtain ⟨y, hy⟩ := hzW
    let N : Submodule R V := (LinearMap.ker (b * f - f)).comap V.subtype
    have hyN : y ∈ N := by
      change b (f y) - f y = 0
      change f y = z at hy
      rw [hy, hbf z hzs, sub_self]
    have hy0 : y ≠ 0 := fun h => hz0 (by rw [← hy, h, map_zero])
    obtain ⟨C, hNC, _, _, hCi⟩ := exists_isCompl_isEssentialIn_of_injective hVi N
    let j := V.subtype ∘ₗ C.subtype
    have hj : Function.Injective j := V.subtype_injective.comp C.subtype_injective
    obtain ⟨r, hr⟩ := hCi.out j hj (LinearMap.id : C →ₗ[R] C)
    let g : A := j ∘ₗ r
    let k : A := f * g
    have hkK : op (π k) ∈ K := by
      rw [map_mul, op_mul]
      exact K.smul_mem _ hfK
    have hbk : π (b * k) = π k := by
      refine Ideal.Quotient.eq.mpr (QCNonIBN.mem_singularIdeal.mpr
        ((essential_comap r hNC.isEssential_comap_subtype).mono ?_))
      intro u hu
      change b (f (j (r u))) - f (j (r u)) = 0
      exact hu
    have hkL : op (π k) ∈ L := by
      rw [← hbk, map_mul, op_mul]
      exact L.mul_mem_left _ hb
    have hk0 : π k ≠ 0 := by
      intro hk
      have hker := QCNonIBN.mem_singularIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hk)
      have hj0 : LinearMap.range j ≠ ⊥ := by
        intro hjbot
        have hz : j ⟨y, hNC.le hyN⟩ ∈ LinearMap.range j := ⟨_, rfl⟩
        rw [hjbot, Submodule.mem_bot] at hz
        exact hy0 (congrArg Subtype.val (hj (hz.trans (map_zero j).symm)))
      apply hker _ hj0
      rw [eq_bot_iff]
      rintro _ ⟨hu, v, rfl⟩
      have hrv : r (j v) = v := hr v
      have hkv : f (j (r (j v))) = 0 := hu
      rw [hrv] at hkv
      have hv0 : (v : V) = 0 := hfV (hkv.trans (map_zero (f.domRestrict V)).symm)
      exact (Submodule.mem_bot R).mpr (congrArg Subtype.val hv0)
    exact hk0 (op_injective (by
      have hm : op (π k) ∈ L ⊓ K := ⟨hkL, hkK⟩
      rw [hdisj] at hm
      exact hm))

/-! ## Injective hulls inside the range of an idempotent -/

/-- Take an injective hull inside the range of `d` and extend its projection by zero on the
kernel of `d`. -/
theorem exists_subprojection (hE : Module.Injective R E) {d : Module.End R E}
    (hd : IsIdempotentElem d) {P : Submodule R E} (hP : P ≤ LinearMap.range d) :
    ∃ p : Module.End R E, IsIdempotentElem p ∧ d * p = p ∧ p * d = p ∧
      IsEssentialIn P (LinearMap.range p) := by
  let D := LinearMap.range d
  have hD : Module.Injective R D := injective_of_isCompl hE (LinearMap.IsIdempotentElem.isCompl hd)
  obtain ⟨S, hPS, _, ⟨C, hSC⟩, _⟩ :=
    exists_isCompl_isEssentialIn_of_injective hD (P.comap D.subtype)
  let q := S.projection C hSC
  let p : Module.End R E := D.subtype ∘ₗ q ∘ₗ d.rangeRestrict
  have hdq (x : D) : d.rangeRestrict (x : E) = x :=
    Subtype.ext ((LinearMap.IsIdempotentElem.mem_range_iff hd).mp x.property)
  have hrange : LinearMap.range p = S.map D.subtype := by
    change LinearMap.range (D.subtype ∘ₗ q ∘ₗ d.rangeRestrict) = _
    rw [LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_eq_top.mpr
      d.surjective_rangeRestrict, Submodule.map_top, Submodule.range_projection]
  have hpfix {x : E} (hx : x ∈ LinearMap.range p) : p x = x := by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp (hrange ▸ hx)
    change (q (d.rangeRestrict y) : E) = y
    rw [hdq, Submodule.projection_apply_of_mem_left hSC hy]
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · ext x
    exact hpfix (LinearMap.mem_range_self p x)
  · ext x
    change d (p x) = p x
    apply (LinearMap.IsIdempotentElem.mem_range_iff hd).mp
    have hx := LinearMap.mem_range_self p x
    rw [hrange] at hx
    exact Submodule.map_subtype_le _ _ hx
  · ext x
    change (q (d.rangeRestrict (d x)) : E) = q (d.rangeRestrict x)
    rw [show d.rangeRestrict (d x) = d.rangeRestrict x from hdq (d.rangeRestrict x)]
  · rw [hrange]
    have h := InternalCancellation.isEssentialIn_map_of_injective D.subtype D.injective_subtype hPS
    change P ≤ D at hP
    simpa [Submodule.map_comap_subtype, inf_eq_right.mpr hP] using h

end DartLean.InjectiveEndQuotient
