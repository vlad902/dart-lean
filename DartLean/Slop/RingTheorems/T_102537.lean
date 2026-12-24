module

public import DartLean.Slop.Injectivity.FIHullMap
public import DartLean.Slop.Injectivity.FIInjective
public import DartLean.Slop.Injectivity.InjectiveEndQuotient
public import DartLean.Slop.Regular.PiRegular
public import DartLean.Slop.Regular.StableRange
public import DartLean.Slop.Regular.ICAndACCPRules
public import DartLean.Slop.Regular.EquivalentIdempotents
public import DartLean.Slop.ChainConditions.LocalIdempotents
public import DartLean.Slop.RingProperties.P_39.Def

@[expose] public section

/-! # Left FI-injective, orthogonally finite rings are IC rings

"ring is FI-injective on the left AND ring is orthogonally finite ===> ring is IC ring".

Let `J = J(R)` and let `E` be an injective hull of `R` as a left module.

1. *Exact capture* (`exists_capture`). An endomorphism of `E` that kills `e` and maps into the hull
   of `R e` is given on `R` by right multiplication by an element of `(1 - e) R e`.
2. *Off-diagonal idempotents* (`exists_offDiagonal`). If `x ∈ e R (1 - e)` is not in `J`, some
   `y ∈ (1 - e) R e` makes `x y` a nonzero idempotent: `x` is injective on some `R c ≠ 0`, hence on
   its hull, and an inverse there is captured by 1.
3. *Dichotomy* (`local_or_central`). A primitive idempotent `e` is central modulo `J` or local. In
   the second case `e = a b` with `a ∈ e R (1 - e)`, and applying 2 to `t a` inverts any `t ∈ e R e`
   outside `J`.
4. (`central_mul_idem`) If `e` is primitive and central modulo `J`, then `e f` is central modulo `J`
   for every idempotent `f`.
5. Write `1` as a sum of orthogonal primitive idempotents. By 3 and 4, `R ⧸ J` is a product of a
   semisimple ring and a ring in which the images of idempotents of `R` are central. So a von
   Neumann regular element of `R` is unit-regular modulo `J`, and hence in `R`
   (`exists_unit_of_quotient`). This is the IC condition (Khurana–Lam, *Rings with internal
   cancellation*, J. Algebra 284 (2005)).

No published source for this statement is known; the proof is this project's own.
-/

namespace DartLean

namespace T102537

open BilateralFI

universe u

variable {R : Type u} [Ring R]

local notation "J" => Ring.jacobson R

/-! ## Off-diagonal idempotents -/

/-- **Exact capture.** -/
theorem exists_capture {E : Type u} [AddCommGroup E] [Module R E] {ι : R →ₗ[R] E}
    (hFI : P_108.left R) (hhull : IsInjectiveHull ι) {e : R} (he : e * e = e) {D : Submodule R E}
    (hD : IsEssentialIn (Submodule.map ι (Ideal.span {e})) D) {F : Module.End R E}
    (hF : ∀ v, F v ∈ D) (hFe : F (ι e) = 0) :
    ∃ y, y * e = y ∧ e * y = 0 ∧ ∀ z, ι (z * y) = F (ι z) := by
  have hmem {v : E} : v ∈ Submodule.map ι (Ideal.span {e}) ↔ ∃ r, ι (r * e) = v := by
    simp [Submodule.mem_map, Ideal.mem_span_singleton']
  let K : Ideal R := (Submodule.map ι (Ideal.span {e})).comap (F ∘ₗ ι)
  have hK (z : K) : ∃ r, ι (r * e) = F (ι z) := hmem.mp z.property
  let eqv := LinearEquiv.ofInjective ι hhull.injective_map
  let g : K →ₗ[R] R := eqv.symm.toLinearMap.comp
    (((F ∘ₗ ι + ι ∘ₗ LinearMap.mulRight R e) ∘ₗ K.subtype).codRestrict (LinearMap.range ι)
      fun z => by
        obtain ⟨r, hr⟩ := hK z
        exact ⟨r * e + z * e, by rw [map_add, hr]; rfl⟩)
  have hg (z : K) : ι (g z) = F (ι z) + ι (z * e) := congrArg Subtype.val
    (eqv.apply_symm_apply _)
  have hrange : LinearMap.range g = Ideal.span {e} := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      obtain ⟨r, hr⟩ := hK z
      refine Ideal.mem_span_singleton'.mpr ⟨r + z, hhull.injective_map ?_⟩
      rw [hg, ← hr, add_mul, map_add]
    · intro w hw
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hw
      have h0 : F (ι (r * e)) = 0 := by
        rw [← smul_eq_mul, map_smul, map_smul, hFe, smul_zero]
      have hrK : r * e ∈ K := by
        change F (ι (r * e)) ∈ Submodule.map ι (Ideal.span {e})
        rw [h0]; exact zero_mem _
      refine ⟨⟨r * e, hrK⟩, hhull.injective_map ?_⟩
      rw [hg, h0, zero_add, mul_assoc, he]
  obtain ⟨d, hd⟩ := (FIInjective.extends_iff_exists_mul g).mp
    (hFI K g (hrange ▸ Submodule.fg_span_singleton e))
  have hKy : ∀ z ∈ K, ι (z * ((d - e) * e)) = F (ι z) := fun z hz => by
    obtain ⟨r, hr⟩ := hK ⟨z, hz⟩
    have h1 : ι (z * d) = F (ι z) + ι (z * e) := by rw [← hd z hz, hg]
    have h2 : z * (d - e) = r * e := hhull.injective_map (by
      rw [mul_sub, map_sub, h1, hr, add_sub_cancel_right])
    rw [← mul_assoc, h2, mul_assoc, he, hr]
  have hall : ∀ z, ι (z * ((d - e) * e)) = F (ι z) := fun z => by
    by_contra hne
    have hw : F (ι z) - ι (z * ((d - e) * e)) ∈ D := sub_mem (hF _)
      (hD.le (hmem.mpr ⟨z * (d - e), by rw [mul_assoc]⟩))
    obtain ⟨r, hr0, hr⟩ := exists_smul_mem_of_isEssentialIn hD hw
      (sub_ne_zero.mpr (Ne.symm hne))
    have hrz : r * z ∈ K := by
      change F (ι (r * z)) ∈ Submodule.map ι (Ideal.span {e})
      have h1 : F (ι (r * z)) = r • (F (ι z) - ι (z * ((d - e) * e))) +
          ι (r * z * (d - e) * e) := by
        rw [smul_sub, ← map_smul ι, smul_eq_mul, ← smul_eq_mul (a := r) (b := z), map_smul,
          map_smul, smul_eq_mul]
        simp only [mul_assoc, sub_add_cancel]
      rw [h1]
      exact add_mem hr (hmem.mpr ⟨_, rfl⟩)
    apply hr0
    rw [smul_sub, ← map_smul, ← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, ← hKy _ hrz,
      mul_assoc, sub_self]
  exact ⟨(d - e) * e, by rw [mul_assoc, he],
    hhull.injective_map (by rw [hall, hFe, map_zero]), hall⟩

/-- **Off-diagonal idempotents.** -/
theorem exists_offDiagonal (hFI : P_108.left R) {e x : R} (he : e * e = e) (hex : e * x = x)
    (hxe : x * e = 0) (hx : x ∉ J) :
    ∃ y, y * e = y ∧ e * y = 0 ∧ x * y * (x * y) = x * y ∧ x * y ≠ 0 := by
  obtain ⟨E, _, _, ι, hhull⟩ := exists_isInjectiveHull (R := R) R
  have hE := hhull.injective_module
  -- `x` is injective on some `R c ≠ 0` with `c ∈ R e`
  obtain ⟨c, hce, hc0, hcx⟩ : ∃ c, c * e = c ∧ c ≠ 0 ∧ ∀ r, r * c * x = 0 → r * c = 0 := by
    have hness : ¬ IsEssential (leftAnnihilator {x}) := fun h =>
      hx (mem_jacobson_of_isEssential_leftAnnihilator_pInjective (T_160 hFI) h)
    unfold IsEssential at hness
    push Not at hness
    obtain ⟨K, hK, hdis⟩ := hness
    obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff K).mp hK
    have hinj : ∀ r, r * c * x = 0 → r * c = 0 := fun r hr => by
      have : r * c ∈ leftAnnihilator {x} ⊓ K :=
        ⟨mem_leftAnnihilator_singleton.mpr hr, K.smul_mem r hc⟩
      rwa [hdis, Submodule.mem_bot] at this
    refine ⟨c * e, by rw [mul_assoc, he], fun h => hc0 ?_, fun r hr => ?_⟩
    · have := hinj 1 (by rw [one_mul, ← hex, ← mul_assoc, h, zero_mul])
      rwa [one_mul] at this
    · rw [← mul_assoc, mul_assoc _ e, hex] at hr
      rw [← mul_assoc, hinj r hr, zero_mul]
  -- complementary hulls of `R e` and `R (1 - e)`
  have hcompl : IsCompl (Ideal.span {e} : Ideal R) (Ideal.span {1 - e}) :=
    IsIdempotentElem.isCompl_span_singleton_one_sub he
  obtain ⟨D, hD, -, hDs, -⟩ := exists_isCompl_isEssentialIn_of_injective hE
    (Submodule.map ι (Ideal.span {e}))
  obtain ⟨D', hD', -, hDs', -⟩ := exists_isCompl_isEssentialIn_of_injective hE
    (Submodule.map ι (Ideal.span {1 - e}))
  have hDD : IsCompl D D' := QuasiContIC.isCompl_hulls hE ι hhull.injective_map
    hhull.essential_range hcompl hD hD' hDs hDs'
  let d : Module.End R E := D.projection D' hDD
  have hdD : ∀ v ∈ D, d v = v := fun v hv => Submodule.projection_apply_of_mem_left hDD hv
  have hdD' : ∀ v ∈ D', d v = 0 := fun v hv => Submodule.projection_apply_of_mem_right hDD hv
  have hdr : LinearMap.range d = D := Submodule.range_projection hDD
  have hd2 : IsIdempotentElem d := LinearMap.ext fun v => hdD _ (hdr ▸ LinearMap.mem_range_self d v)
  have hιe : ∀ r, r * e = r → ι r ∈ D := fun r hr =>
    hD.le ⟨r, Ideal.mem_span_singleton'.mpr ⟨r, hr⟩, rfl⟩
  have hιe' : ∀ r, r * e = 0 → ι r ∈ D' := fun r hr =>
    hD'.le ⟨r, Ideal.mem_span_singleton'.mpr ⟨r, by rw [mul_sub, hr, mul_one, sub_zero]⟩, rfl⟩
  -- the hull `C` of `R c` inside `D`
  obtain ⟨p, hp2, hdp, -, hp⟩ := InjectiveEndQuotient.exists_subprojection hE hd2
    (P := Submodule.map ι (Ideal.span {c})) (by
      rw [hdr]
      rintro _ ⟨_, hr, rfl⟩
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hr
      exact hιe _ (by rw [mul_assoc, hce]))
  let C := LinearMap.range p
  have hCinj : Module.Injective R C :=
    injective_of_isCompl hE (LinearMap.IsIdempotentElem.isCompl hp2)
  have hCD : C ≤ D := by
    rintro _ ⟨v, rfl⟩
    rw [← hdr, ← hdp]; exact LinearMap.mem_range_self d (p v)
  let X : Module.End R E := (1 - d) * extendEnd hhull x * d
  have hX : ∀ r, X (ι r) = ι (r * x) := fun r => by
    have h1 : d (ι r) = ι (r * e) := by
      conv_lhs => rw [show r = r * e + r * (1 - e) by rw [← mul_add, add_sub_cancel, mul_one]]
      rw [map_add, map_add, hdD _ (hιe _ (by rw [mul_assoc, he])), hdD' _ (hιe' _ (by
        rw [mul_assoc, sub_mul, one_mul, he, sub_self, mul_zero])), add_zero]
    change (1 - d) (extendEnd hhull x (d (ι r))) = _
    rw [h1, extendEnd_apply, mul_assoc, hex, LinearMap.sub_apply,
      hdD' _ (hιe' _ (by rw [mul_assoc, hxe, mul_zero])), sub_zero]
    rfl
  have hdX : ∀ v, (1 - d) (X v) = X v := fun v => by
    change ((1 - d) * ((1 - d) * extendEnd hhull x * d)) v = _
    rw [← mul_assoc, ← mul_assoc, hd2.one_sub.eq]
  have hXinj : Function.Injective (X ∘ₗ C.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hv0
    obtain ⟨r, hr0, w, hw, hrv⟩ := exists_smul_mem_of_isEssentialIn hp v.property
      (fun h => hv0 (Subtype.ext h))
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    apply hr0
    have : X (r • (v : E)) = 0 := by rw [map_smul, show X v = 0 from hv, smul_zero]
    rw [← hrv, hX, map_eq_zero_iff ι hhull.injective_map] at this
    rw [← hrv, hcx s this, map_zero]
  obtain ⟨h, hh⟩ := hCinj.out (X ∘ₗ C.subtype) hXinj LinearMap.id
  let F : Module.End R E := C.subtype ∘ₗ h ∘ₗ (1 - d)
  have hFC : ∀ v, F v ∈ C := fun v => (h ((1 - d) v)).property
  have hFX : ∀ v ∈ C, F (X v) = v := fun v hv => by
    change ((h ((1 - d) (X v)) : C) : E) = v
    rw [hdX]
    exact congrArg Subtype.val (hh ⟨v, hv⟩)
  obtain ⟨y, hye, hey, hy⟩ := exists_capture hFI hhull he hD (F := F) (fun v => hCD (hFC v)) (by
    change ((h ((1 - d) (ι e)) : C) : E) = 0
    rw [LinearMap.sub_apply, one_apply_eq_self, hdD _ (hιe _ he), sub_self, map_zero]; rfl)
  have hxy : ∀ z, ι (z * (x * y)) = F (X (ι z)) := fun z => by rw [← mul_assoc, hy, hX]
  refine ⟨y, hye, hey, hhull.injective_map ?_, fun h0 => hc0 (hhull.injective_map ?_)⟩
  · have h1 : ι (x * y) = F (X (ι 1)) := by rw [← hxy, one_mul]
    rw [hxy, hFX _ (h1 ▸ hFC _)]
  · rw [← hFX (ι c) (hp.le ⟨c, Ideal.mem_span_singleton_self c, rfl⟩), ← hxy, h0, mul_zero]

/-! ## Primitive idempotents -/

/-- A primitive idempotent of the form `a b` with `a ∈ e R (1 - e)` is local. -/
theorem isLocal_of_factor (hFI : P_108.left R) {e a b : R} (he : TauCeti.IsPrimitiveIdempotent e)
    (hea : e * a = a) (hae : a * e = 0) (hab : a * b = e) : IsLocalIdempotent e := by
  have he2 : e * e = e := he.isIdempotentElem
  have hright : ∀ t, e * t = t → t * e = t → t ∉ J → ∃ u, e * u = u ∧ u * e = u ∧ t * u = e := by
    intro t het hte ht
    obtain ⟨y, hye, -, hidem, hne⟩ := exists_offDiagonal hFI (x := t * a) he2
      (by rw [← mul_assoc, het]) (by rw [mul_assoc, hae, mul_zero])
      (fun h => ht (by rw [← hte, ← hab, ← mul_assoc]; exact Ideal.mul_mem_right b _ h))
    have := (he.eq_zero_or_eq hidem (by simp only [← mul_assoc, het])
      (by rw [mul_assoc, hye])).resolve_left hne
    exact ⟨a * y, by rw [← mul_assoc, hea], by rw [mul_assoc, hye], by rw [← mul_assoc, this]⟩
  refine ⟨he.isIdempotentElem, he.ne_zero, fun t het hte => or_iff_not_imp_left.mpr fun ht => ?_⟩
  obtain ⟨u, heu, hue, htu⟩ := hright t het hte ht
  have huJ : u ∉ J := fun h => he.ne_zero (eq_zero_of_isIdempotentElem_of_mem_jacobson
    he.isIdempotentElem (htu ▸ Ideal.mul_mem_left _ t h))
  obtain ⟨w, hew, -, huw⟩ := hright u heu hue huJ
  have : t = w := by rw [← hte, ← huw, ← mul_assoc, htu, hew]
  exact ⟨u, heu, hue, htu, this ▸ huw⟩

/-- **Dichotomy** for primitive idempotents. -/
theorem local_or_central (hFI : P_108.left R) {e : R} (he : TauCeti.IsPrimitiveIdempotent e) :
    IsLocalIdempotent e ∨ ∀ s, e * s - s * e ∈ J := by
  have he2 : e * e = e := he.isIdempotentElem
  have he0 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he2, sub_self]
  have he0' : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he2, sub_self]
  refine or_iff_not_imp_right.mpr fun hnc => ?_
  obtain ⟨s, hs⟩ := not_forall.mp hnc
  by_cases h1 : e * s * (1 - e) ∈ J
  · have h2 : (1 - e) * s * e ∉ J := fun h2 => hs (by
      rw [show e * s - s * e = e * s * (1 - e) - (1 - e) * s * e by noncomm_ring]
      exact sub_mem h1 h2)
    let x := (1 - e) * s * e
    have hxe : x * e = x := by change _ * e * e = _ * e; rw [mul_assoc, he2]
    have hex : e * x = 0 := by
      change e * ((1 - e) * s * e) = 0
      rw [← mul_assoc, ← mul_assoc, he0', zero_mul, zero_mul]
    obtain ⟨y, hy1, hy2, hg, hne⟩ := exists_offDiagonal hFI (e := 1 - e) (x := x)
      he.isIdempotentElem.one_sub (by rw [sub_mul, one_mul, hex, sub_zero])
      (by rw [mul_sub, mul_one, hxe, sub_self]) h2
    have hye : y * e = 0 := by rw [← hy1, mul_assoc, he0, mul_zero]
    have hey : e * y = y := by rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at hy2
    have hge : x * y * e = 0 := by rw [mul_assoc, hye, mul_zero]
    have hh : y * (x * y) * x * (y * (x * y) * x) = y * (x * y) * x := by
      calc y * (x * y) * x * (y * (x * y) * x) = y * (x * y * (x * y) * (x * y)) * x := by
            simp only [mul_assoc]
        _ = _ := by rw [hg, hg]
    have h0 : y * (x * y) * x ≠ 0 := fun h => hne (by
      calc x * y = x * y * (x * y) * (x * y) := by rw [hg, hg]
        _ = x * (y * (x * y) * x) * y := by simp only [mul_assoc]
        _ = 0 := by rw [h, mul_zero, zero_mul])
    have := (he.eq_zero_or_eq hh (by simp only [← mul_assoc, hey])
      (by rw [mul_assoc, hxe])).resolve_left h0
    exact isLocal_of_factor hFI he (a := y * (x * y)) (by rw [← mul_assoc, hey])
      (by rw [mul_assoc, hge, mul_zero]) this
  · obtain ⟨y, hye, -, hg, hne⟩ := exists_offDiagonal hFI (x := e * s * (1 - e)) he2
      (by simp only [← mul_assoc, he2]) (by rw [mul_assoc, he0, mul_zero]) h1
    have := (he.eq_zero_or_eq hg (by simp only [← mul_assoc, he2])
      (by rw [mul_assoc, hye])).resolve_left hne
    exact isLocal_of_factor hFI he (by simp only [← mul_assoc, he2])
      (by rw [mul_assoc, he0, mul_zero]) this

local notation "π" => Ideal.Quotient.mk (Ring.jacobson R)

/-- A primitive idempotent that is central modulo `J` kills `f R (1 - f)` modulo `J`. -/
theorem central_mul_offDiagonal (hFI : P_108.left R) {e : R}
    (he : TauCeti.IsPrimitiveIdempotent e) (hc : ∀ s, π e * s = s * π e) {f : R} (hf : f * f = f)
    (s : R) : π e * (π f * π s * (1 - π f)) = 0 := by
  have he2 : e * e = e := he.isIdempotentElem
  let x := f * (e * s) * (1 - f)
  have hx : π x = π e * (π f * π s * (1 - π f)) := by
    simp only [x, map_mul, map_sub, map_one]
    rw [← mul_assoc (π f), ← hc]; simp only [mul_assoc]
  rw [← hx]
  by_contra hne
  obtain ⟨y, -, -, hg, hg0⟩ := exists_offDiagonal hFI (x := x) hf
    (by simp only [x, ← mul_assoc, hf])
    (by change _ * (1 - f) * f = 0; rw [mul_assoc, sub_mul, one_mul, hf, sub_self, mul_zero])
    (fun h => hne (Ideal.Quotient.eq_zero_iff_mem.mpr h))
  set g := x * y with hgdef
  have hfg : f * g = g := by simp only [hgdef, x, ← mul_assoc, hf]
  have heg : π e * π g = π g := by
    have : π e * π x = π x := by rw [hx, ← mul_assoc, ← map_mul, he2]
    rw [hgdef, map_mul, ← mul_assoc, this]
  -- `g e g` is a unit of `g R g`, and gives an idempotent of `e R e` with the class of `g`
  obtain ⟨u, hgu, hug, hu1, hu2⟩ := exists_corner_inv_sub_of_mem_jacobson (e := g)
    (a := g - g * e * g) hg (by rw [mul_sub, hg, mul_assoc g e, ← mul_assoc g g, hg])
    (by rw [sub_mul, hg, mul_assoc _ g, hg]) (Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_sub, map_mul (_) (g * e), map_mul _ g e, mul_assoc, heg, ← map_mul, hg, sub_self]))
  rw [sub_sub_cancel] at hu1 hu2
  have hπu : π u = π g := by
    have h := congrArg π hu1
    rwa [map_mul, map_mul, map_mul, mul_assoc (π g), heg, ← map_mul, hg, ← map_mul, hgu] at h
  have hh : e * u * e * (e * u * e) = e * u * e := by
    calc e * u * e * (e * u * e) = e * (u * (e * e) * u) * e := by simp only [mul_assoc]
      _ = e * (u * g * e * (g * u)) * e := by rw [he2, hug, hgu]
      _ = e * (u * (g * e * g) * u) * e := by simp only [mul_assoc]
      _ = e * u * e := by rw [hu2, hgu]
  have hπh : π (e * u * e) = π g := by
    rw [map_mul, map_mul, hπu, heg, ← hc, heg]
  have hge : π g = π e := by
    rcases he.eq_zero_or_eq hh (by simp only [← mul_assoc, he2]) (by rw [mul_assoc, he2])
      with h | h
    · rw [h, map_zero] at hπh
      exact absurd (eq_zero_of_isIdempotentElem_of_mem_jacobson hg
        (Ideal.Quotient.eq_zero_iff_mem.mp hπh.symm)) hg0
    · rw [← hπh, h]
  apply hne
  have hfe : π f * π e = π e := by rw [← hge, ← map_mul, hfg]
  rw [hx, ← mul_assoc, ← mul_assoc, hc (π f), hfe, hc (π s), mul_assoc, mul_sub, mul_one, hc (π f),
    hfe, sub_self, mul_zero]

/-- If `e` is primitive and central modulo `J`, then `e f` is central modulo `J` for every idempotent
`f`. -/
theorem central_mul_idem (hFI : P_108.left R) {e : R}
    (he : TauCeti.IsPrimitiveIdempotent e) (hc : ∀ s, π e * s = s * π e) {f : R} (hf : f * f = f)
    (s : R ⧸ J) : π e * (π f * s) = π e * (s * π f) := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  have h1 := central_mul_offDiagonal hFI he hc hf s
  have h2 := central_mul_offDiagonal hFI he hc (f := 1 - f) (IsIdempotentElem.one_sub hf) s
  rw [map_sub, map_one, sub_sub_cancel] at h2
  rw [← sub_eq_zero, ← mul_sub, show π f * π s - π s * π f =
    π f * π s * (1 - π f) - (1 - π f) * π s * π f by noncomm_ring, mul_sub, h1, h2, sub_zero]

/-! ## Assembly -/

/-- Sums over a list of orthogonal idempotents. -/
theorem list_sum_mul : ∀ {l : List R}, (∀ a ∈ l, a * a = a) →
    l.Pairwise (fun a b => a * b = 0 ∧ b * a = 0) → ∀ a ∈ l, l.sum * a = a ∧ a * l.sum = a
  | [], _, _, _, ha => absurd ha List.not_mem_nil
  | b :: t, hi, hp, a, ha => by
    obtain ⟨hb, ht⟩ := List.pairwise_cons.mp hp
    have hbt : b * t.sum = 0 ∧ t.sum * b = 0 := by
      clear hi hp ha ht
      induction t with
      | nil => simp
      | cons c t ih =>
        obtain ⟨h1, h2⟩ := ih fun d hd => hb d (List.mem_cons_of_mem _ hd)
        obtain ⟨h3, h4⟩ := hb c List.mem_cons_self
        exact ⟨by rw [List.sum_cons, mul_add, h1, h3, add_zero],
          by rw [List.sum_cons, add_mul, h2, h4, add_zero]⟩
    rw [List.sum_cons, add_mul, mul_add]
    rcases List.mem_cons.mp ha with rfl | hat
    · exact ⟨by rw [hbt.2, hi a ha, add_zero], by rw [hbt.1, hi a ha, add_zero]⟩
    · obtain ⟨h1, h2⟩ := list_sum_mul (fun a h => hi a (List.mem_cons_of_mem _ h)) ht a hat
      exact ⟨by rw [(hb a hat).1, h1, zero_add], by rw [(hb a hat).2, h2, zero_add]⟩

theorem list_sum_idem {l : List R} (hi : ∀ a ∈ l, a * a = a)
    (hp : l.Pairwise (fun a b => a * b = 0 ∧ b * a = 0)) : l.sum * l.sum = l.sum := by
  have key : ∀ t : List R, (∀ a ∈ t, l.sum * a = a) → l.sum * t.sum = t.sum := by
    intro t
    induction t with
    | nil => simp
    | cons b t ih =>
      intro h
      rw [List.sum_cons, mul_add, h b List.mem_cons_self,
        ih fun a ha => h a (List.mem_cons_of_mem _ ha)]
  exact key l fun a ha => (list_sum_mul hi hp a ha).1

/-- If `n` is a sum of orthogonal local idempotents, elements of `n R n` are unit-regular in
`n R n` modulo `J`. -/
theorem exists_corner_unit {l : List R} (hl : ∀ a ∈ l, IsLocalIdempotent a)
    (hp : l.Pairwise (fun a b => a * b = 0 ∧ b * a = 0)) (r : R) :
    ∃ c d : R, l.sum * c = c ∧ c * l.sum = c ∧ l.sum * d = d ∧ d * l.sum = d ∧
      π c * π d = π l.sum ∧ π d * π c = π l.sum ∧
      π (l.sum * r * l.sum) * π c * π (l.sum * r * l.sum) = π (l.sum * r * l.sum) := by
  have hi : ∀ a ∈ l, a * a = a := fun a ha => (hl a ha).isIdempotentElem
  have hn : IsIdempotentElem l.sum := list_sum_idem hi hp
  have hmem : ∀ a ∈ l, a ∈ Subsemigroup.corner l.sum := fun a ha =>
    (Subsemigroup.mem_corner_iff hn).mpr (list_sum_mul hi hp a ha)
  let l' : List hn.Corner := l.attach.map fun a => ⟨a.val, hmem a.val a.property⟩
  have hval : ∀ t : List hn.Corner, t.sum.val = (t.map fun a => a.val).sum := fun t => by
    induction t with
    | nil => rfl
    | cons b t ih => exact congrArg (b.val + ·) ih
  have hsum : l'.sum = 1 := by
    apply Subtype.ext
    refine (hval l').trans ?_
    change ((l.attach.map _).map _).sum = l.sum
    refine (congrArg List.sum List.map_map).trans ?_
    exact congrArg List.sum (List.attach_map_subtype_val l)
  have hss : IsSemisimpleRing (hn.Corner ⧸ Ring.jacobson hn.Corner) := by
    refine isSemisimpleRing_quotient_of_sum_local (l := l') (fun a ha => Or.inr ?_) hsum
    obtain ⟨⟨a, hal⟩, -, rfl⟩ := List.mem_map.mp ha
    have hloc := hl a hal
    refine ⟨Subtype.ext hloc.isIdempotentElem, fun h => hloc.ne_zero (congrArg Subtype.val h),
      fun t h1 h2 => ?_⟩
    rcases hloc.mem_jacobson_or_isUnit t.val (congrArg Subtype.val h1) (congrArg Subtype.val h2)
      with h | ⟨b, hab, hba, h3, h4⟩
    · exact Or.inl (corner_mem_jacobson_of_mem_jacobson hn h)
    · obtain ⟨hna, han⟩ := list_sum_mul hi hp a hal
      exact Or.inr ⟨⟨b, (Subsemigroup.mem_corner_iff hn).mpr
        ⟨by rw [← hab, ← mul_assoc, hna], by rw [← hba, mul_assoc, han]⟩⟩,
        Subtype.ext hab, Subtype.ext hba, Subtype.ext h3, Subtype.ext h4⟩
  have hpass {a b : hn.Corner} (h : Ideal.Quotient.mk (Ring.jacobson hn.Corner) a =
      Ideal.Quotient.mk (Ring.jacobson hn.Corner) b) : π a.val = π b.val :=
    Ideal.Quotient.eq.mpr (mem_jacobson_of_corner_mem_jacobson hn (Ideal.Quotient.eq.mp h))
  obtain ⟨v, hv⟩ := isUnitRegular_of_isSemisimpleRing (hn.Corner ⧸ Ring.jacobson hn.Corner)
    (Ideal.Quotient.mk _ (Corner.embed hn r))
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (v : hn.Corner ⧸ Ring.jacobson hn.Corner)
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective
    ((v⁻¹ : (hn.Corner ⧸ Ring.jacobson hn.Corner)ˣ) : hn.Corner ⧸ Ring.jacobson hn.Corner)
  refine ⟨c.val, d.val, Corner.e_mul_coe hn c, Corner.coe_mul_e hn c, Corner.e_mul_coe hn d,
    Corner.coe_mul_e hn d, ?_, ?_, ?_⟩
  · rw [← map_mul]
    exact hpass (a := c * d) (b := 1) (by rw [map_mul, hc, hd, Units.mul_inv, map_one])
  · rw [← map_mul]
    exact hpass (a := d * c) (b := 1) (by rw [map_mul, hc, hd, Units.inv_mul, map_one])
  · rw [← map_mul, ← map_mul]
    exact (hpass (a := Corner.embed hn r) (b := Corner.embed hn r * c * Corner.embed hn r)
      (by rw [map_mul, map_mul, hc]; exact hv)).symm

/-- Gluing units along a central idempotent `z`: an explicit unit on the `z`-part, where `α ξ` and
`ξ α` agree, and a given unit `γ` on the complement. -/
theorem exists_unit_patch {S : Type u} [Ring S] {z α ξ γ δ : S} (hzc : ∀ s, z * s = s * z)
    (hz2 : z * z = z) (h1 : α * ξ * α = α) (h2 : ξ * α * ξ = ξ) (hf : z * (α * ξ) = z * (ξ * α))
    (hzγ : z * γ = 0) (hzδ : z * δ = 0) (hγδ : γ * δ = 1 - z) (hδγ : δ * γ = 1 - z)
    (hu : (1 - z) * α * (1 - z) * γ * ((1 - z) * α * (1 - z)) = (1 - z) * α * (1 - z)) :
    ∃ v : Sˣ, α * (v : S) * α = α := by
  let A := ξ + (1 - α * ξ)
  let B := α + (1 - α * ξ)
  have hAB : z * (A * B) = z := by
    have : A * B = ξ * α + 1 - α * ξ + (ξ - ξ * α * ξ) + (α - α * ξ * α) - (α * ξ -
        α * ξ * α * ξ) := by simp only [A, B]; noncomm_ring
    rw [this, h1, h2, sub_self, sub_self, sub_self, add_zero, add_zero, sub_zero, mul_sub, mul_add,
      hf, mul_one, add_sub_cancel_left]
  have hBA : z * (B * A) = z := by
    have : B * A = 1 + α * (1 - α * ξ) + (1 - α * ξ) * ξ - (α * ξ - α * ξ * α * ξ) := by
      simp only [A, B]; noncomm_ring
    have e1 : z * (α * (1 - α * ξ)) = 0 := by
      rw [← mul_assoc, hzc, mul_assoc, mul_sub, hf, ← mul_sub, ← mul_assoc, ← hzc, mul_assoc,
        mul_sub, mul_one, ← mul_assoc, h1, sub_self, mul_zero]
    have e2 : z * ((1 - α * ξ) * ξ) = 0 := by
      rw [← mul_assoc, mul_sub, hf, ← mul_sub, mul_assoc, sub_mul, one_mul, h2, sub_self, mul_zero]
    rw [this, h1, sub_self, sub_zero, mul_add, mul_add, e1, e2, mul_one, add_zero, add_zero]
  have hmul : ∀ {P Q γ δ : S}, z * (P * Q) = z → z * γ = 0 → z * δ = 0 → γ * δ = 1 - z →
      (z * P + γ) * (z * Q + δ) = 1 := by
    intro P Q γ δ hPQ hγ hδ hγδ
    have e1 : z * P * (z * Q) = z := by
      rw [mul_assoc, ← mul_assoc P, ← hzc P, mul_assoc z P, ← mul_assoc, hz2, hPQ]
    have e2 : z * P * δ = 0 := by rw [hzc P, mul_assoc, hδ, mul_zero]
    have e3 : γ * (z * Q) = 0 := by rw [← mul_assoc, ← hzc, hγ, zero_mul]
    rw [mul_add, add_mul, add_mul, e1, e2, e3, hγδ, add_zero, zero_add, add_sub_cancel]
  refine ⟨⟨z * A + γ, z * B + δ, hmul hAB hzγ hzδ hγδ, hmul hBA hzδ hzγ hδγ⟩, ?_⟩
  change α * (z * A + γ) * α = α
  have hA : α * (z * A) * α = z * α := by
    have : α * A * α = α * ξ * α + α * (α - α * ξ * α) := by simp only [A]; noncomm_ring
    rw [← mul_assoc, ← hzc α, mul_assoc z, mul_assoc z, this, h1, sub_self, mul_zero, add_zero]
  have hm : ∀ s, (1 - z) * s = s * (1 - z) := fun s => by
    rw [sub_mul, mul_sub, one_mul, mul_one, hzc]
  have hm2 : (1 - z) * (1 - z) = 1 - z := (IsIdempotentElem.one_sub hz2)
  have hmγ : (1 - z) * γ = γ := by rw [sub_mul, one_mul, hzγ, sub_zero]
  have hα : (1 - z) * α * (1 - z) = (1 - z) * α := by rw [mul_assoc, ← hm, ← mul_assoc, hm2]
  have hγ : α * γ * α = (1 - z) * α := by
    rw [hα] at hu
    calc α * γ * α = (1 - z) * (α * γ * α) := by
          conv_lhs => rw [← hmγ, ← mul_assoc α, ← hm]
          simp only [mul_assoc]
      _ = (1 - z) * α * γ * ((1 - z) * α) := by
          rw [← mul_assoc _ (1 - z), ← hm (_ * γ)]
          simp only [← mul_assoc, hm2]
      _ = _ := hu
  rw [mul_add, add_mul, hA, hγ, ← add_mul, add_sub_cancel, one_mul]

/-- A left FI-injective, orthogonally finite ring has only unit-regular regular elements. -/
theorem regUReg (hFI : P_108.left R) (h39 : P_39 R) : P158.RegUReg R := by
  classical
  obtain ⟨l, hprim, hpw, -, hsum⟩ := exists_splitsIntoPrimitives_one h39
  let l₁ := l.filter fun a => IsLocalIdempotent a
  let l₂ := l.filter fun a => ¬ IsLocalIdempotent a
  have hadd : l₁.sum + l₂.sum = 1 := by
    rw [← hsum]
    clear hsum hpw hprim
    simp only [l₁, l₂]
    induction l with
    | nil => simp
    | cons a t ih =>
      by_cases ha : IsLocalIdempotent a
      · simp only [List.filter_cons, ha, decide_true, not_true_eq_false, decide_false, ↓reduceIte,
          Bool.false_eq_true, List.sum_cons, add_assoc]
        rw [ih]
      · simp only [List.filter_cons, ha, decide_true, not_false_eq_true, decide_false, ↓reduceIte,
          Bool.false_eq_true, List.sum_cons]
        rw [add_left_comm, ih]
  have hcen : ∀ a ∈ l₂, ∀ s, π a * s = s * π a := fun a ha s => by
    obtain ⟨hal, hnl⟩ := List.mem_filter.mp ha
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    have := (local_or_central hFI (hprim a hal)).resolve_left (by simpa using hnl) s
    rw [← map_mul, ← map_mul]
    exact Ideal.Quotient.eq.mpr this
  set n := l₁.sum
  set z := π l₂.sum with hz
  have hzc : ∀ s, z * s = s * z := by
    intro s
    rw [hz]
    clear_value l₂
    clear hz hadd
    induction l₂ with
    | nil => simp
    | cons a t ih =>
      rw [List.sum_cons, map_add, add_mul, mul_add, hcen a List.mem_cons_self,
        ih fun b hb => hcen b (List.mem_cons_of_mem _ hb)]
  have hzf : ∀ f : R, f * f = f → ∀ s, z * (π f * s) = z * (s * π f) := by
    intro f hf s
    have hpr : ∀ a ∈ l₂, TauCeti.IsPrimitiveIdempotent a := fun a ha =>
      hprim a (List.mem_filter.mp ha).1
    rw [hz]
    clear_value l₂
    clear hz hadd hzc
    induction l₂ with
    | nil => simp
    | cons a t ih =>
      rw [List.sum_cons, map_add, add_mul, add_mul, central_mul_idem hFI
        (hpr a List.mem_cons_self) (hcen a List.mem_cons_self) hf,
        ih (fun b hb => hcen b (List.mem_cons_of_mem _ hb))
          fun b hb => hpr b (List.mem_cons_of_mem _ hb)]
  have hnz : π n = 1 - z := by rw [eq_sub_iff_add_eq, hz, ← map_add, hadd, map_one]
  have hl₁ : ∀ a ∈ l₁, IsLocalIdempotent a := fun a ha => by
    simpa using (List.mem_filter.mp ha).2
  have hpw₁ := hpw.filter fun a => decide (IsLocalIdempotent a)
  have hn2 : n * n = n := list_sum_idem (fun a ha => (hl₁ a ha).isIdempotentElem) hpw₁
  have hz2 : z * z = z := by
    have := congrArg π hn2
    rw [map_mul, hnz] at this
    exact (IsIdempotentElem.one_sub_iff.mp this)
  rintro a ⟨x₀, hx₀⟩
  refine exists_unit_of_quotient (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    (fun r hr => Ideal.Quotient.eq_zero_iff_mem.mp hr) hx₀ ?_
  obtain ⟨c, d, hnc, hcn, hnd, hdn, hcd, hdc, hac⟩ := exists_corner_unit hl₁ hpw₁ a
  -- the reflexive inverse
  let x := x₀ * a * x₀
  have hax : a * x * a = a := by
    calc a * x * a = a * x₀ * a * x₀ * a := by simp only [x, mul_assoc]
      _ = a := by rw [hx₀, hx₀]
  have hxa : x * a * x = x := by
    calc x * a * x = x₀ * (a * x₀ * a * x₀ * a) * x₀ := by simp only [x, mul_assoc]
      _ = x := by rw [hx₀, hx₀]
  have hf : a * x * (a * x) = a * x := by rw [← mul_assoc, hax]
  have hf' : x * a * (x * a) = x * a := by rw [← mul_assoc, hxa]
  have hax' := congrArg π hax
  have hxa' := congrArg π hxa
  simp only [map_mul] at hax' hxa'
  set α := π a
  set ξ := π x
  have hfz : z * (α * ξ) = z * (ξ * α) := by
    have h1 := hzf _ hf (ξ * α)
    have h2 := hzf _ hf' α
    have h3 := hzf _ hf' ξ
    simp only [map_mul] at h1 h2 h3
    calc z * (α * ξ) = z * (α * (ξ * α)) * ξ := by
          rw [← mul_assoc α, hax', mul_assoc]
      _ = z * (ξ * α * α) * ξ := by rw [h2]
      _ = z * (ξ * α * (α * ξ)) := by simp only [mul_assoc]
      _ = z * (α * ξ * (ξ * α)) := h1.symm
      _ = z * (α * (ξ * ξ * α)) := by simp only [mul_assoc]
      _ = z * (ξ * α) := by
        have h4 := hzf _ hf ξ
        simp only [map_mul] at h4
        calc z * (α * (ξ * ξ * α)) = z * (α * ξ * ξ) * α := by simp only [mul_assoc]
          _ = z * (ξ * (α * ξ)) * α := by rw [h4]
          _ = z * (ξ * α * ξ) * α := by simp only [mul_assoc]
          _ = z * (ξ * α) := by rw [hxa', mul_assoc]
  have hzn : z * π n = 0 := by rw [hnz, mul_sub, mul_one, hz2, sub_self]
  have hzero : ∀ c : R, n * c = c → z * π c = 0 := fun c hc => by
    rw [← hc, map_mul, ← mul_assoc, hzn, zero_mul]
  refine exists_unit_patch hzc hz2 hax' hxa' hfz (hzero c hnc) (hzero d hnd) (hcd.trans hnz)
    (hdc.trans hnz) ?_
  have hnz' : π l₁.sum = 1 - z := hnz
  simpa only [map_mul, hnz'] using hac

end T102537

open T102537 in
@[dart_ring_theorem]
theorem T_102537 {R : Type*} [Ring R] : P_108.left R ∧ P_39 R → P_158 R :=
  fun ⟨hFI, h39⟩ => ICAndACCP.p158_of_regUReg (regUReg hFI h39)

end DartLean
