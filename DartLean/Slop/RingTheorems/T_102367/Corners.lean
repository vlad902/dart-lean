module

public import DartLean.Slop.CSContinuous.QuasiContinuousNonIBN
public import DartLean.Slop.Injectivity.InjectiveEndQuotient
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

/-! # Two quotients of a quasi-continuous ring

Let `R` be left quasi-continuous and `R = D ⊕ P` the decomposition of Mohamed–Müller, *Continuous
and Discrete Modules* (LMS Lecture Notes 147, 1990), §2.5: `D` is square free, `P` is
quasi-injective, and they are orthogonal (`QCTypes.exists_decomp`). Orthogonality gives the ring
maps `QCNonIBN.ψ` from `R` to the endomorphism rings of the hulls of `D` and `P` modulo their
radicals.

* `P_12_target`, `exists_lift_idem`: at `D` the target is strongly regular and all its idempotents
  come from `R`.
* `relInj_top`: `R` itself is `P`-injective, so maps from `P` to the hull of `R` land in `R`. Hence
  `x b ∈ R s` for `x ∈ P` when `s` has no left annihilator and `R` is Dedekind finite
  (`exists_mul_eq`).
* `ψ_eq_zero`: at `P` the map kills every two-sided ideal without nonzero idempotents.
* `isUnit_ψ`, `eq_zero_of_isUnit_ψ`: the two maps detect zero left annihilators. -/

namespace DartLean.QCCrossedOre

open MulOpposite QuasiContIC QCTypes
open QCNonIBN hiding singularIdeal

universe u

variable {R : Type u} [Ring R] {D P : Submodule R R}

/-- The complement `D` is the kernel of right multiplication by an element `e` that is the
identity on `P`. -/
theorem exists_projection (hc : IsCompl D P) : ∃ e ∈ P, 1 - e ∈ D ∧ (∀ x ∈ P, x * e = x) ∧
    ∀ x ∈ D, x * e = 0 := by
  obtain ⟨d, hd, e, he, h1⟩ := Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top (x := (1 : R)))
  have hd' : d = 1 - e := eq_sub_of_add_eq h1
  have hx (x : R) : x = x * d + x * e := by rw [← mul_add, h1, mul_one]
  refine ⟨e, he, hd' ▸ hd, fun x hxP => ?_, fun x hxD => ?_⟩
  · have h0 : x - x * e = 0 := hc.disjoint.le_bot
      ⟨by rw [sub_eq_of_eq_add (hx x)]; exact D.smul_mem x hd, P.sub_mem hxP (P.smul_mem x he)⟩
    exact (sub_eq_zero.mp h0).symm
  · refine hc.disjoint.le_bot ⟨?_, P.smul_mem x he⟩
    rw [← sub_eq_of_eq_add' (hx x)]
    exact D.sub_mem hxD (D.smul_mem x hd)

/-- The projection onto `P` along `D` is right multiplication by `e`. -/
theorem coe_projectionOnto (hc : IsCompl P D) {e : R} (he : e ∈ P) (he' : 1 - e ∈ D) (r : R) :
    (P.projectionOnto D hc r : R) = r * e := by
  rw [Submodule.coe_projectionOnto_apply]
  have h1 : P.projection D hc 1 = e := by
    rw [← add_sub_cancel e 1, map_add, Submodule.projection_apply_of_mem_left hc he,
      (Submodule.projection_apply_eq_zero_iff hc).mpr he', add_zero]
  conv_lhs => rw [← mul_one r, ← smul_eq_mul, map_smul, h1, smul_eq_mul]

theorem orth_symm (h : Orth D P) : Orth P D := fun U V hU hV ⟨f⟩ =>
  eq_bot_of_equiv_bot f (h V U hV hU ⟨f.symm⟩)

local notation "Δ" => QCNonIBN.singularIdeal

section Hull

variable (hc : IsCompl D P) {E : Type u} [AddCommGroup E] [Module R E] {ι : D →ₗ[R] E}
  (hι : IsInjectiveHull ι) (horth : Orth D P)

include hι in
theorem P_12_target (hsq : SqFree D) : P_12 (Module.End R E ⧸ Δ R E)ᵐᵒᵖ :=
  (P_12.symmetric_iff _).mp (P_12_quot hι.injective_module (noShift_of_hull hsq hι))

/-- Every idempotent of the target at the square-free summand comes from `R`. -/
theorem exists_lift_idem (hQC : IsQC R R)
    (ε : (Module.End R E ⧸ Δ R E)ᵐᵒᵖ) (hε : IsIdempotentElem ε) :
    ∃ t, ψ hc hι horth t = ε := by
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective ε.unop
  obtain ⟨p, hp, hpf⟩ := InjectiveEndQuotient.lift_idempotent hι.injective_module f
    (by rw [hf]; exact congrArg unop hε.eq)
  have hcompl := isCompl_comap_of_isCompl (isQC_sub hQC hc) ι hι.injective_map
    hι.essential_range (LinearMap.IsIdempotentElem.isCompl hp)
  have hpres (x : D) : ∃ y : D, ι y = p (ι x) := by
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top (x := x))
    obtain ⟨y, hy⟩ : ι a ∈ LinearMap.range p := ha
    have ha' : p (ι a) = ι a := by
      rw [← hy]
      exact LinearMap.congr_fun hp.eq y
    have hb' : p (ι b) = 0 := hb
    exact ⟨a, by rw [← hab, map_add, map_add, ha', hb', add_zero]⟩
  obtain ⟨d, hdD, hd1, hd, -⟩ := exists_projection hc.symm
  obtain ⟨t, ht⟩ := hpres ⟨d, hdD⟩
  refine ⟨t, unop_injective ?_⟩
  rw [← hf, ← hpf]
  change Ideal.Quotient.mk _ (ext hι (g hc t)) = _
  rw [Ideal.Quotient.eq]
  refine mem_singularIdeal_of_comp_zero hι.injective_map hι.essential_range fun x => ?_
  have hg : g hc t x = (x : R) • t := Subtype.ext
    ((coe_projectionOnto hc hdD hd1 _).trans (hd _ (D.smul_mem _ t.property)))
  have hx : x = (x : R) • (⟨d, hdD⟩ : D) := Subtype.ext (hd x x.property).symm
  rw [LinearMap.sub_apply, ext_apply, hg, sub_eq_zero]
  conv_rhs => rw [hx, map_smul, map_smul, ← ht, ← map_smul]

/-- An element without left annihilator is a unit at the square-free summand. -/
theorem isUnit_ψ (hsq : SqFree D) {s : R} (hs : ∀ x : R, x * s = 0 → x = 0) :
    IsUnit (ψ hc hι horth s) := by
  let F := ext hι (g hc s)
  have hker : LinearMap.ker F = ⊥ := by
    by_contra hne
    obtain ⟨_, ⟨⟨x, rfl⟩, hx⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp (hι.essential_range _ hne)
    have hK : (LinearMap.ker F).comap ι ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
      ⟨x, hx, fun h => hx0 (by rw [h, map_zero])⟩
    obtain ⟨y, ⟨hy1, hy2⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp (isEssential_ker_α hc horth s _ hK)
    have hg : g hc s y = 0 := hι.injective_map (by
      rw [map_zero, ← ext_apply hι]; exact hy2)
    have h1 : (y : R) * s ∈ P := (Submodule.projection_apply_eq_zero_iff hc).mp
      ((Submodule.coe_projectionOnto_apply hc _).symm.trans (congrArg Subtype.val hg))
    have h2 : (y : R) * s ∈ D := (Submodule.projection_apply_eq_zero_iff hc.symm).mp
      ((Submodule.coe_projectionOnto_apply hc.symm _).symm.trans (congrArg Subtype.val hy1))
    exact hy0 (Subtype.ext (hs y (hc.disjoint.le_bot ⟨h2, h1⟩)))
  obtain ⟨G, hG⟩ := hι.injective_module.out F (LinearMap.ker_eq_bot.mp hker) LinearMap.id
  have hGF : G * F = 1 := LinearMap.ext hG
  have h : ψ hc hι horth s * op (Ideal.Quotient.mk _ G) = 1 := by
    change op (Ideal.Quotient.mk _ F) * _ = _
    rw [← op_mul, ← map_mul, hGF, map_one, op_one]
  have : IsStablyFiniteRing (Module.End R E ⧸ Δ R E)ᵐᵒᵖ :=
    P_42_of_P_13 (T_38 (P_12_target hι hsq))
  exact isUnit_iff_exists.mpr ⟨_, h, mul_eq_one_symm h⟩

/-- An element that is a unit at a summand has no left annihilator in the summand. -/
theorem eq_zero_of_isUnit_ψ {c : R} (hcu : IsUnit (ψ hc hι horth c)) {x : R} (hx : x ∈ D)
    (hxc : x * c = 0) : x = 0 := by
  have hu : IsUnit (ext hι (g hc c)) :=
    (isUnit_iff_isUnit_map_of_ker_le_jacobson (Ideal.Quotient.mk (Δ R E))
      Ideal.Quotient.mk_surjective fun y hy => by
        rw [← InjectiveEndQuotient.singular_eq_jacobson hι.injective_module]
        exact Ideal.Quotient.eq_zero_iff_mem.mp hy).mpr (isUnit_op.mp hcu)
  have h0 : g hc c ⟨x, hx⟩ = 0 := by
    change D.projectionOnto P hc (x * c) = 0
    rw [hxc, map_zero]
  have h1 := ((Module.End.isUnit_iff _).mp hu).1
    ((ext_apply hι (g hc c) ⟨x, hx⟩).trans (by rw [h0, map_zero, map_zero]))
  exact congrArg Subtype.val (hι.injective_map (h1.trans (map_zero ι).symm))

include hι in
/-- Endomorphisms of the hull preserve a quasi-injective summand. -/
theorem exists_apply_eq (hqi : RelInj D D) (q : Module.End R E) (x : D) :
    ∃ y : D, ι y = q (ι x) := by
  have htop : RelInj (⊤ : Submodule R D) ⊤ := by
    intro X hX f
    let k := Submodule.equivMapOfInjective D.subtype D.injective_subtype X
    obtain ⟨g', hg'⟩ := hqi (X.map D.subtype) (Submodule.map_subtype_le _ _)
      (Submodule.subtype _ ∘ₗ f ∘ₗ k.symm.toLinearMap)
    refine ⟨Submodule.topEquiv.symm.toLinearMap ∘ₗ g' ∘ₗ Submodule.topEquiv.toLinearMap,
      fun x => Subtype.ext ?_⟩
    have h := hg' (k x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at h
    exact h
  obtain ⟨y, -, hy⟩ := map_mem_of_relInj ι hι.injective_map htop (QB := ⊤)
    (isEssentialIn_top_iff.mpr (by rw [Submodule.map_top]; exact hι.essential_range))
    (q ∘ₗ ι ∘ₗ Submodule.subtype ⊤) (fun _ => Submodule.mem_top) ⟨x, Submodule.mem_top⟩
  exact ⟨y, hy⟩

/-- At a quasi-injective summand the map kills every ideal without nonzero idempotents. A nonzero
class generates an idempotent; lift it to `p` in the endomorphism ring of the hull. Then
`p = V F p`, where `F` comes from `z`, and restricting to `D` gives an idempotent in `R z R`. -/
theorem ψ_eq_zero (hqi : RelInj D D) (N : TwoSidedIdeal R)
    (hN : ∀ h ∈ N, IsIdempotentElem h → h = 0) {z : R} (hz : z ∈ N) : ψ hc hι horth z = 0 := by
  have hE := hι.injective_module
  let F := ext hι (g hc z)
  obtain ⟨y, hy⟩ := InjectiveEndQuotient.regular hE (Ideal.Quotient.mk (Δ R E) F)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p, hp, hpF⟩ := InjectiveEndQuotient.lift_idempotent hE (y * F) (by
    change _ * _ = _
    rw [map_mul, mul_assoc, ← mul_assoc (Ideal.Quotient.mk (Δ R E) F), ← hy])
  obtain ⟨u, hu⟩ := InjectiveStablyFinite.isUnit_one_add_of_isEssential_ker hE
    (h := y * F - p) (QCNonIBN.mem_singularIdeal.mp (Ideal.Quotient.eq.mp hpF.symm))
  have hup : (u : Module.End R E) * p = y * F * p := by
    rw [hu, add_mul, sub_mul, hp.eq, one_mul, add_sub_cancel]
  have hpV : p = (↑u⁻¹ * y) * (F * p) := by
    rw [mul_assoc, ← mul_assoc y, ← hup, ← mul_assoc, Units.inv_mul, one_mul]
  obtain ⟨e, heD, he1, he, -⟩ := exists_projection hc.symm
  let e' : D := ⟨e, heD⟩
  have hx (q : Module.End R E) {w : D} (hw : ι w = q (ι e')) (x : D) :
      q (ι x) = ι ((x : R) • w) := by
    have h : x = (x : R) • e' := Subtype.ext (he x x.property).symm
    conv_lhs => rw [h, map_smul, map_smul, ← hw, ← map_smul]
  obtain ⟨h, hh⟩ := exists_apply_eq hι hqi p e'
  obtain ⟨v, hv⟩ := exists_apply_eq hι hqi (↑u⁻¹ * y) e'
  have hph : p (ι h) = ι h := by rw [hh]; exact LinearMap.congr_fun hp.eq (ι e')
  have hhi : (h : R) * h = h := congrArg Subtype.val
    (hι.injective_map ((hx p hh h).symm.trans hph))
  have hhz : (h : R) = h * z * e * v := by
    have h1 : ι h = (↑u⁻¹ * y) (F (p (ι h))) := by
      conv_lhs => rw [← hph, hpV]
      rfl
    rw [hph, ext_apply hι, hx _ hv] at h1
    have h2 := congrArg Subtype.val (hι.injective_map h1)
    have h3 : (g hc z h : R) = h * z * e := coe_projectionOnto hc heD he1 _
    rw [← h3]
    exact h2
  have hh0 : h = 0 := Subtype.ext (hN h (by
    rw [hhz]
    exact N.mul_mem_right _ _ (N.mul_mem_right _ _ (N.mul_mem_left _ _ hz))) hhi)
  have hp0 : Ideal.Quotient.mk (Δ R E) p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (mem_singularIdeal_of_comp_zero hι.injective_map hι.essential_range fun x => by
      rw [hx p hh, hh0, smul_zero, map_zero])
  change op (Ideal.Quotient.mk _ F) = 0
  rw [hy, mul_assoc, ← map_mul, ← hpF, hp0, mul_zero, op_zero]

end Hull

/-- If `R` is Dedekind finite and `s` has no left annihilator, then `P b ⊆ R s`: right
multiplication by `s` is an automorphism `σ` of the hull of `R`, and `x ↦ σ⁻¹ (x b)` maps `P`
into `R` since `R` is `P`-injective. -/
theorem exists_mul_eq (hQC : IsQC R R) (hd : Decomp R R D P) (hdf : IsDedekindFiniteMonoid R)
    {s : R} (hs : ∀ x : R, x * s = 0 → x = 0) (b : R) {x : R} (hx : x ∈ P) :
    ∃ w, x * b = w * s := by
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  have hE := hι.injective_module
  obtain ⟨σ, hσ⟩ := hE.out ι hι.injective_map (ι ∘ₗ LinearMap.mulRight R s)
  have hσi : Function.Injective σ := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    obtain ⟨_, ⟨⟨y, rfl⟩, hy⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp (hι.essential_range _ hne)
    have h0 : ι (y * s) = 0 := (hσ y).symm.trans hy
    exact hy0 (by rw [hs y (hι.injective_map (h0.trans (map_zero ι).symm)), map_zero])
  obtain ⟨τ, hτ⟩ := hE.out σ hσi LinearMap.id
  have hidem : IsIdempotentElem (σ ∘ₗ τ : Module.End R E) := LinearMap.ext fun y =>
    congrArg σ (hτ (τ y))
  have hrange : LinearMap.range (σ ∘ₗ τ : Module.End R E) = LinearMap.range σ :=
    le_antisymm (LinearMap.range_comp_le_range _ _) (by
      rintro _ ⟨y, rfl⟩
      exact ⟨σ y, congrArg σ (hτ y)⟩)
  have htop : LinearMap.range σ = ⊤ :=
    modDF_hull hQC (modDF_of_isDedekindFiniteMonoid hdf) ι hι.injective_map hE hι.essential_range _
      ⟨_, hrange ▸ LinearMap.IsIdempotentElem.isCompl hidem⟩ ⟨LinearEquiv.ofInjective σ hσi⟩
  have hinj : RelInj P (⊤ : Submodule R R) := hd.compl.sup_eq_top ▸
    RelInj.sup_right (relInj_of_isSummand hQC ⟨P, hd.compl⟩ hd.compl.symm.disjoint) hd.qi
      hd.compl.disjoint
  obtain ⟨w, -, hw⟩ := map_mem_of_relInj ι hι.injective_map hinj (QB := ⊤)
    (isEssentialIn_top_iff.mpr (by rw [Submodule.map_top]; exact hι.essential_range))
    (τ ∘ₗ ι ∘ₗ LinearMap.mulRight R b ∘ₗ P.subtype) (fun _ => Submodule.mem_top) ⟨x, hx⟩
  refine ⟨w, hι.injective_map ?_⟩
  obtain ⟨y, hy⟩ := LinearMap.range_eq_top.mp htop (ι (x * b))
  have hw' : ι w = τ (ι (x * b)) := hw
  have h1 := hσ w
  rw [hw', ← hy, show τ (σ y) = y from hτ y, hy] at h1
  exact h1

end DartLean.QCCrossedOre
