module

public import DartLean.Slop.Injectivity.HullSemisimpleRep
public import DartLean.Slop.ChainConditions.GoldieQuotientHelpers
public import DartLean.Slop.RingProperties.P_102.Def
public import DartLean.Slop.Regular.GoodearlPrimitive
public import DartLean.Slop.RingTheorems.T_256
public import DartLean.Slop.RingTheorems.T_81
public import DartLean.Slop.RingTheorems.T_87

@[expose] public section

/-! # Triangular splitting in one-sided Noetherian FPF rings

In a triangular FPF ring with a cogenerating first corner, a nonzero off-diagonal term would give
the first column an essential extension with a nonzero second-corner component. The Faticoni
embedding theorem then gives a copy of the second regular module together with a disjoint nonzero
left ideal inside the second regular module, contradicting finite uniform dimension. -/

universe u

namespace DartLean.FPFTriangular

variable {R : Type u} [Ring R]
variable {e : R} (he : IsIdempotentElem e)
local notation "e₂" => (1 - e)

include he

theorem idem_f : IsIdempotentElem e₂ := he.one_sub

theorem ef : e * e₂ = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]

theorem fe : e₂ * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]

variable (hfe : ∀ r : R, (1 - e) * r * e = 0)
include hfe

omit he in
theorem ere (r : R) : e * (r * e) = r * e := by
  have h := hfe r
  rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h
  rw [← mul_assoc, h]

omit he in
theorem frf (r : R) : (e₂ * r) * e₂ = e₂ * r := by
  rw [mul_sub, mul_one, hfe, sub_zero]

/-- Projection onto the first corner in the triangular decomposition. -/
def first : R →+* he.Corner where
  toFun r := ⟨r * e, (Subsemigroup.mem_corner_iff he).mpr
    ⟨ere hfe r, by rw [mul_assoc, he.eq]⟩⟩
  map_zero' := Subtype.ext (zero_mul _)
  map_one' := Subtype.ext (one_mul _)
  map_add' _ _ := Subtype.ext (add_mul _ _ _)
  map_mul' r s := Subtype.ext (by
    change (r * s) * e = (r * e) * (s * e)
    rw [mul_assoc, mul_assoc, ere hfe])

/-- Projection onto the second corner in the triangular decomposition. -/
def second : R →+* (idem_f he).Corner where
  toFun r := ⟨e₂ * r, (Subsemigroup.mem_corner_iff (idem_f he)).mpr
    ⟨by rw [← mul_assoc, (idem_f he).eq], frf hfe r⟩⟩
  map_zero' := Subtype.ext (mul_zero _)
  map_one' := Subtype.ext (mul_one _)
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_mul' r s := Subtype.ext (by
    change e₂ * (r * s) = (e₂ * r) * (e₂ * s)
    rw [← mul_assoc, ← mul_assoc, frf hfe])

theorem first_surjective : Function.Surjective (first he hfe) := fun r =>
  ⟨r.val, Subtype.ext ((Subsemigroup.mem_corner_iff he).mp r.property).2⟩

theorem second_surjective : Function.Surjective (second he hfe) := fun r =>
  ⟨r.val, Subtype.ext ((Subsemigroup.mem_corner_iff (idem_f he)).mp r.property).1⟩

omit he hfe in
theorem span_idem_mem {d r : R} (hd : IsIdempotentElem d) :
    r ∈ Ideal.span {d} ↔ r * d = r := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp h
    rw [mul_assoc, hd.eq]
  · intro h
    exact Ideal.mem_span_singleton'.mpr ⟨r, h⟩

/-- The first corner of a triangular left FPF ring is left FPF. -/
theorem first_FPF (hF : P_79.{u}.left R) : P_79.{u}.left he.Corner := by
  intro M _ _ hM hfaith
  let B := he.Corner
  let p := first he hfe
  let _ : Module R M := Module.compHom M p
  let C : Ideal R := Ideal.span {e₂}
  have hCfin : Module.Finite R C := Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton _)
  have hMfin : Module.Finite R M := by
    obtain ⟨s, hs⟩ := hM.fg_top
    refine ⟨⟨s, ?_⟩⟩
    let N : Submodule B M :=
      { carrier := Submodule.span R (s : Set M)
        add_mem' := fun ha hb => Submodule.add_mem _ ha hb
        zero_mem' := Submodule.zero_mem _
        smul_mem' := fun a m hm => by
          obtain ⟨r, hr⟩ := first_surjective he hfe a
          rw [← hr]
          exact Submodule.smul_mem _ r hm }
    have hspan : Submodule.span B (s : Set M) ≤ N :=
      Submodule.span_le.mpr fun _ h => Submodule.subset_span h
    rw [hs] at hspan
    exact eq_top_iff.mpr hspan
  have hfaith' : FaithfulSMul R (M × C) := by
    refine ⟨fun {a b} hab => ?_⟩
    have habE : a * e = b * e := by
      have h : p a = p b := FaithfulSMul.eq_of_smul_eq_smul (α := M)
        fun m => congrArg Prod.fst (hab (m, 0))
      exact congrArg Subtype.val h
    let fC : C := ⟨e₂, Submodule.mem_span_singleton_self e₂⟩
    have habF : a * e₂ = b * e₂ := congrArg (fun z : M × C => (z.2 : R)) (hab (0, fC))
    have hh := congrArg₂ (· + ·) habE habF
    rwa [← mul_add, ← mul_add, add_sub_cancel, mul_one, mul_one] at hh
  obtain ⟨n, g, hg⟩ := hF (M × C) inferInstance hfaith'
  let gM : (Fin n → M) →ₗ[R] R :=
    g ∘ₗ LinearMap.pi (fun i => (LinearMap.inl R M C) ∘ₗ LinearMap.proj i)
  let gB : (Fin n → M) →ₗ[B] B :=
    { toFun := fun x => p (gM x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun a x => by
        obtain ⟨r, rfl⟩ := first_surjective he hfe a
        change p (gM (r • x)) = p r * p (gM x)
        rw [map_smul, smul_eq_mul, map_mul] }
  refine ⟨n, gB, fun a => ?_⟩
  obtain ⟨w, hw⟩ := hg a.val
  let wM := fun i : Fin n => ((w i).1, (0 : C))
  let wC := fun i : Fin n => ((0 : M), (w i).2)
  have hsum : wM + wC = w := by funext i; simp [wM, wC]
  have hwC : p (g wC) = 0 := by
    rw [← Finset.univ_sum_single wC, map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (w i).2.property
    let fC : C := ⟨e₂, Submodule.mem_span_singleton_self e₂⟩
    have hsingle : Pi.single i (wC i) = r • (e₂ • (Pi.single i ((0 : M), fC) : Fin n → M × C)) := by
      funext l
      by_cases hl : l = i
      · subst l
        simp only [Pi.single_eq_same, Pi.smul_apply, Prod.smul_mk, smul_zero, wC]
        refine Prod.ext rfl (Subtype.ext ?_)
        change (w i).2.val = r * (e₂ * e₂)
        rw [(idem_f he).eq, hr]
      · simp [Pi.single_eq_of_ne hl]
    rw [hsingle, g.map_smul, g.map_smul, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
    have hpf : p e₂ = 0 := Subtype.ext (fe he)
    rw [hpf, zero_mul, mul_zero]
  refine ⟨fun i => (w i).1, ?_⟩
  change p (g wM) = a
  have hh := congrArg p hw
  rw [← hsum, map_add, map_add, hwC, add_zero] at hh
  exact hh.trans (Subtype.ext ((Subsemigroup.mem_corner_iff he).mp a.property).2)

/-- A left-cogenerating first corner of a left Noetherian left FPF triangular ring
forces the first idempotent to be central. -/
theorem mem_center_of_cogenerator [IsNoetherianRing R] (hFPF : P_79.{u}.left R)
    (hCog : P_102.{u}.left he.Corner) : e ∈ Set.center R := by
  classical
  have hzero : ∀ r : R, e * r * e₂ = 0 := by
    intro r
    by_contra hr
    let A : Ideal R := Ideal.span {e}
    let C : Ideal R := Ideal.span {e₂}
    let P := first he hfe
    let L : Submodule R C :=
      { carrier := {x | e * (x : R) = x}
        zero_mem' := by simp
        add_mem' := fun {x y} hx hy => by
          change e * ((x : R) + y) = (x : R) + y
          rw [mul_add, hx, hy]
        smul_mem' := fun a x hx => by
          change e * (a * (x : R)) = a * (x : R)
          have hx' : e * (x : R) = x := hx
          calc
            e * (a * (x : R)) = e * (a * (e * (x : R))) := by rw [hx']
            _ = a * (e * (x : R)) := by rw [← mul_assoc a, ← mul_assoc, ere hfe, mul_assoc]
            _ = a * (x : R) := by rw [hx'] }
    let y : L := ⟨⟨e * r * e₂, Ideal.mem_span_singleton'.mpr ⟨e * r, rfl⟩⟩,
      by change e * (e * r * e₂) = e * r * e₂; rw [← mul_assoc, ← mul_assoc, he.eq]⟩
    have hy : y ≠ 0 := fun hy => hr (congrArg (fun x : L => ((x : C) : R)) hy)
    have htor : Module.IsTorsionBySet R L (RingHom.ker P) := by
      rintro x ⟨a, ha⟩
      have ha' : a * e = 0 := congrArg Subtype.val ((show P a = 0 from ha))
      apply Subtype.ext
      apply Subtype.ext
      change a * (x.val : R) = 0
      have hx : e * (x.val : R) = x.val := x.property
      rw [← hx, ← mul_assoc, ha', zero_mul]
    let _ : Module (R ⧸ RingHom.ker P) L := htor.module
    let E₁ := RingHom.quotientKerEquivOfSurjective (f := P) (first_surjective he hfe)
    have hfCog := P_102.well_defined E₁.symm hCog
    obtain ⟨g, hg⟩ := hfCog L y hy
    let gA : L →ₗ[R] A :=
      { toFun := fun x => ⟨(E₁ (g x)).val, (span_idem_mem he).mpr
          ((Subsemigroup.mem_corner_iff he).mp (E₁ (g x)).property).2⟩
        map_add' := fun x z => Subtype.ext (by
          simp only [map_add]; rfl)
        map_smul' := fun a x => Subtype.ext (by
          change (E₁ (g (a • x))).val = a * (E₁ (g x)).val
          have hs : a • x = Ideal.Quotient.mk (RingHom.ker P) a • x := rfl
          rw [hs, map_smul, smul_eq_mul, map_mul]
          change (a * e) * (E₁ (g x)).val = a * (E₁ (g x)).val
          rw [mul_assoc, ((Subsemigroup.mem_corner_iff he).mp (E₁ (g x)).property).1]) }
    have hgA : gA y ≠ 0 := by
      intro hz
      apply hg
      apply E₁.injective
      rw [map_zero]
      exact Subtype.ext (congrArg (fun w : A => w.val) hz)
    obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) A
    obtain ⟨k, hk⟩ := hι.injective_module.out L.subtype Subtype.val_injective (ι ∘ₗ gA)
    let fC : C := ⟨e₂, Ideal.subset_span (by simp)⟩
    let z := k fC
    have hz : z ≠ 0 := by
      intro hz
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (y.val.property)
      have hyb : y.val = b • fC := Subtype.ext hb.symm
      have hky : k y.val = ι (gA y) := hk y
      apply hgA
      apply hι.injective_map
      rw [← hky, hyb, map_smul, show k fC = z from rfl, hz, smul_zero, map_zero]
    have hfz : e₂ • z = z := by
      change e₂ • k fC = k fC
      rw [← map_smul]
      congr 1
      exact Subtype.ext (idem_f he).eq
    let X := LinearMap.range ι ⊔ Submodule.span R {z}
    have hXfin : Module.Finite R X := by
      refine Module.Finite.iff_fg.mpr (Submodule.FG.sup ?_ (Submodule.fg_span_singleton z))
      rw [LinearMap.range_eq_map]
      exact (Module.Finite.fg_top (R := R) (M := A)).map ι
    let j : A →ₗ[R] X :=
      LinearMap.codRestrict X ι (fun x => Submodule.mem_sup_left ⟨x, rfl⟩)
    have hj : Function.Injective j := fun _ _ h => hι.injective_map (congrArg Subtype.val h)
    have hjess : IsEssential (LinearMap.range j) := by
      apply isEssential_of_forall_exists_smul
      intro x hx
      have hx' : (x : E) ≠ 0 := fun h => hx (Subtype.ext h)
      obtain ⟨a, ha, b, hb⟩ := GoodearlPrimitive.exists_of_isEssential hι.essential_range hx'
      refine ⟨a, fun h => ha (congrArg Subtype.val h), ⟨b, Subtype.ext hb⟩⟩
    let split : R →ₗ[R] A × C :=
      (LinearMap.codRestrict A (LinearMap.mulRight R e) (fun r =>
        Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩)).prod
      (LinearMap.codRestrict C (LinearMap.mulRight R e₂) (fun r =>
        Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩))
    have hsplit : Function.Bijective split := by
      constructor
      · intro a b hab
        have h1 := congrArg (fun x : A × C => (x.1 : R) + (x.2 : R)) hab
        change a * e + a * e₂ = b * e + b * e₂ at h1
        rw [← mul_add, ← mul_add, add_sub_cancel, mul_one, mul_one] at h1
        exact h1
      · rintro ⟨a, b⟩
        have ha := (span_idem_mem he).mp a.property
        have hb := (span_idem_mem (idem_f he)).mp b.property
        have haf : (a : R) * e₂ = 0 := by rw [← ha, mul_assoc, ef he, mul_zero]
        have hbe : (b : R) * e = 0 := by rw [← hb, mul_assoc, fe he, mul_zero]
        refine ⟨(a : R) + b, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
        · change ((a : R) + b) * e = a
          rw [add_mul, ha, hbe, add_zero]
        · change ((a : R) + b) * e₂ = b
          rw [add_mul, haf, hb, zero_add]
    let J := (j.prodMap (LinearMap.id : C →ₗ[R] C)) ∘ₗ split
    have hJ : Function.Injective J := by
      intro a b h
      apply hsplit.injective
      exact Prod.ext (hj (congrArg Prod.fst h)) (congrArg (fun w : X × C => w.2) h)
    have hJEss : IsEssential (LinearMap.range J) := by
      refine (GoodearlPrimitive.isEssential_prod hjess (isEssential_top (R := R) (M := C))).mono ?_
      rintro ⟨x, c⟩ ⟨⟨a, rfl⟩, -⟩
      obtain ⟨b, hb⟩ := hsplit.surjective (a, c)
      refine ⟨b, ?_⟩
      change (j.prodMap (LinearMap.id : C →ₗ[R] C)) (split b) = _
      rw [hb]
      rfl
    have hdim : P_85.left R := hasFiniteUniformDimension_of_wellFoundedGT wellFounded_gt
    obtain ⟨θ, hθ⟩ := FPFDeltaStar.faticoni hFPF hdim hJ hJEss
    let zX : X := ⟨z, Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)⟩
    have hfzX : e₂ • zX = zX := Subtype.ext hfz
    let B := (idem_f he).Corner
    have : IsNoetherianRing B :=
      isNoetherianRing_of_surjective R B (second he hfe) (second_surjective he hfe)
    let intoB (r : R) (hr : e₂ * r = r) : B :=
      ⟨r, (Subsemigroup.mem_corner_iff (idem_f he)).mpr
        ⟨hr, by rw [← hr, frf hfe]⟩⟩
    have hfa : e₂ * θ (0, fC) = θ (0, fC) := by
      rw [← smul_eq_mul, ← map_smul]
      congr 1
      exact Prod.ext (smul_zero _) (Subtype.ext (idem_f he).eq)
    have hfb : e₂ * θ (zX, 0) = θ (zX, 0) := by
      rw [← smul_eq_mul, ← map_smul]
      congr 1
      exact Prod.ext hfzX (smul_zero _)
    let a := intoB (θ (0, fC)) hfa
    let b := intoB (θ (zX, 0)) hfb
    have hb0 : b ≠ 0 := by
      intro hb
      have hθz : θ (zX, 0) = 0 := congrArg (fun w : B => w.val) hb
      have heq : (zX, (0 : C)) = 0 := hθ (hθz.trans (θ.map_zero).symm)
      exact hz (congrArg (fun w : X × C => (w.1 : E)) heq)
    have haInj : Function.Injective (LinearMap.mulRight B a) := by
      intro x y heq
      have hh := congrArg Subtype.val heq
      change x.val * θ (0, fC) = y.val * θ (0, fC) at hh
      simp only [← smul_eq_mul, ← map_smul] at hh
      have hh' := congrArg (fun w : X × C => (w.2 : R)) (hθ hh)
      change x.val * e₂ = y.val * e₂ at hh'
      rw [((Subsemigroup.mem_corner_iff (idem_f he)).mp x.property).2,
        ((Subsemigroup.mem_corner_iff (idem_f he)).mp y.property).2] at hh'
      exact Subtype.ext hh'
    have hdimB : HasFiniteUniformDimension B B :=
      hasFiniteUniformDimension_of_wellFoundedGT wellFounded_gt
    have hEss := GoldieQuotientHelpers.isEssential_range_of_injective hdimB haInj
    apply hEss (Ideal.span {b}) (by
      intro h; exact hb0 ((Submodule.mem_bot B).mp (h ▸ Ideal.subset_span (by simp))))
    rw [eq_bot_iff]
    rintro w ⟨⟨x, hx⟩, hy⟩
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    have hh := congrArg Subtype.val hx
    change x.val * θ (0, fC) = y.val * θ (zX, 0) at hh
    simp only [← smul_eq_mul, ← map_smul] at hh
    have hyz := congrArg (fun w : X × C => w.1) (hθ hh)
    change x.val • (0 : X) = y.val • zX at hyz
    rw [smul_zero] at hyz
    refine (Submodule.mem_bot B).mpr (Subtype.ext ?_)
    change y.val * θ (zX, 0) = 0
    rw [← smul_eq_mul, ← map_smul]
    have hh' : y.val • ((zX, 0) : X × C) = 0 :=
      Prod.ext hyz.symm (smul_zero _)
    rw [hh', map_zero]
  rw [Semigroup.mem_center_iff]
  intro r
  have h1 := ere hfe r
  have h2 := hzero r
  rw [mul_sub, mul_one, sub_eq_zero] at h2
  rw [← mul_assoc] at h1
  exact (h2.trans h1).symm

end DartLean.FPFTriangular
