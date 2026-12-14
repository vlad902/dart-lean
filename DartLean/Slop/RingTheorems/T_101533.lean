module

public import DartLean.Slop.QuasiFrobenius.JohnsRing
public import DartLean.Slop.CSContinuous.QuasiContinuousSemiperfect
public import DartLean.Slop.CSContinuous.SemiperfectContinuous
public import DartLean.Slop.Divisibility.PIRSerial
public import DartLean.Slop.Localization.HereditaryOre
public import DartLean.Slop.RingTheorems.T_100122
public import DartLean.RingProperties.P_37.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.RingProperties.P_24.Def
public import DartLean.RingProperties.P_66.Def

@[expose] public section

universe u

namespace DartLean

/-! # Directly irreducible dual quasi-continuous principal ideal rings

In the radical quotient of a left principal ideal ring, maps between primitive summands
are either zero or injective, by the Rickart property. The left Johns socle makes nonzero
maps between distinct primitive summands lift to monomorphisms. Quasi-continuity splits
these off-diagonal monomorphisms. Unless the ring is strongly connected, this makes every
primitive summand of the radical quotient simple, forcing semilocality. This
weakens the original IN hypothesis to quasi-continuity.

The socle argument adapts Faith–Menal, *A counter example to a conjecture of Johns*
(Proc. AMS 116, 1992, Prop. 3.3). No published source for the rule itself is known. -/

namespace T101533

open OrthogonalFinite QuasiContinuousSemiperfect

variable {R : Type u} [Ring R]

private theorem cancel_complement {S : Type u} [Ring S] [IsNoetherianRing S] (I : Ideal S)
    (hI : ∀ a ∈ I, ∀ b, a * b ∈ I) {e q s : S} (hIe : ∀ a ∈ I, a * e = 0)
    (hsq : s * q = 1 - e) (hqe : q * (1 - e) = q) : ∀ a ∈ I, a * (1 - q * s) = 0 := by
  let f : I →ₗ[S] I := LinearMap.codRestrict _ ((LinearMap.mulRight S q).comp I.subtype)
    fun x => hI x x.property q
  have hf : Function.Surjective f := by
    intro x
    refine ⟨⟨x * s, hI x x.property s⟩, Subtype.ext ?_⟩
    change (x : S) * s * q = x
    rw [mul_assoc, hsq, mul_sub, mul_one, hIe _ x.property, sub_zero]
  have hi := IsNoetherian.injective_of_surjective_endomorphism f hf
  intro a ha
  have h0 : (1 - q * s) * q = 0 := by rw [sub_mul, one_mul, mul_assoc, hsq, hqe, sub_self]
  have h := hi (a₁ := ⟨a * (1 - q * s), hI a ha _⟩) (a₂ := 0) (Subtype.ext (by
    change a * (1 - q * s) * q = (0 : S) * q
    rw [mul_assoc, h0, mul_zero, zero_mul]))
  exact congrArg Subtype.val h

/-- The block argument for a principal ideal ring uses Noetherian cancellation in the quotient. -/
private theorem cross_eq_zero [IsPrincipalIdealRing R] {e f : R} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hfJ : ∀ r, f * r * e ∈ Ring.jacobson R) (r : R) : f * r * e = 0 := by
  set x := f * r * e with hxdef
  have hxe : x * e = x := by rw [hxdef, mul_assoc, he.eq]
  obtain ⟨t, ht⟩ := (IsPrincipalIdealRing.principal (Ideal.span {x} ⊔ Ideal.span {1 - e})).principal
  have hT : ∀ y, y ∈ Ideal.span {x} ⊔ Ideal.span {1 - e} ↔ ∃ a, a * t = y := fun y => by
    rw [ht]; exact Ideal.mem_span_singleton'
  have htmem : t ∈ Ideal.span {x} ⊔ Ideal.span {1 - e} := (hT t).mpr ⟨1, one_mul t⟩
  obtain ⟨m, hm, c', hc', hmc⟩ := Submodule.mem_sup.mp htmem
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hm
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hc'
  set p := t * e with hpdef
  have hp : p = a * x := by
    rw [hpdef, ← hmc, add_mul, mul_assoc, hxe, mul_assoc, sub_mul, one_mul, he.eq, sub_self,
      mul_zero, add_zero]
  obtain ⟨c₁, hc₁⟩ := (hT x).mp (Submodule.mem_sup_left (Ideal.subset_span rfl))
  have hxp : x = c₁ * p := by rw [hpdef, ← mul_assoc, hc₁, hxe]
  set q := t * (1 - e) with hqdef
  have he' : IsIdempotentElem (1 - e) := he.one_sub
  obtain ⟨s, hs⟩ := (hT (1 - e)).mp (Submodule.mem_sup_right (Ideal.subset_span rfl))
  have hsq : s * q = 1 - e := by rw [hqdef, ← mul_assoc, hs, he'.eq]
  have hqe : q * (1 - e) = q := by rw [hqdef, mul_assoc, he'.eq]
  have hpmem : p ∈ Ideal.span {x} ⊔ Ideal.span {1 - e} :=
    Submodule.mem_sup_left (Ideal.mem_span_singleton'.mpr ⟨a, hp.symm⟩)
  obtain ⟨r', hr'⟩ := (hT p).mp hpmem
  have hpe : p * e = p := by rw [hpdef, mul_assoc, he.eq]
  have hr'p : r' * p = p := by rw [hpdef, ← mul_assoc, hr', hpe]
  have hr'q : r' * q = 0 := by
    rw [hqdef, ← mul_assoc, hr', mul_sub, mul_one, hpe, sub_self]
  have hr'h : r' * (1 - q * s) = r' := by rw [mul_sub, mul_one, ← mul_assoc, hr'q, zero_mul, sub_zero]
  -- the cancellation count in `R ⧸ J`
  set π := Ideal.Quotient.mk (Ring.jacobson R) with hπ
  let I : Ideal (R ⧸ Ring.jacobson R) :=
    { carrier := {y | ∀ b, y * b * π e = 0}
      add_mem' := fun {y z} hy hz b => by rw [add_mul, add_mul, hy b, hz b, add_zero]
      zero_mem' := fun b => by rw [zero_mul, zero_mul]
      smul_mem' := fun c y hy b => by rw [smul_eq_mul, mul_assoc, mul_assoc, ← mul_assoc y, hy b,
        mul_zero] }
  have hIe : ∀ y ∈ I, y * π e = 0 := fun y hy => by simpa using hy 1
  have hI : ∀ y ∈ I, ∀ b, y * b ∈ I := fun y hy b b' => by rw [mul_assoc y b b']; exact hy (b * b')
  have : IsPrincipalIdealRing (R ⧸ Ring.jacobson R) :=
    IsPrincipalIdealRing.of_surjective π Ideal.Quotient.mk_surjective
  have hcancel := cancel_complement I hI hIe (q := π q) (s := π s)
    (by rw [← map_mul, hsq, map_sub, map_one]) (by rw [← map_one π, ← map_sub, ← map_mul, hqe])
  have hfc : f * (c₁ * r') * (1 - q * s) ∈ Ring.jacobson R := by
    have hmemI : π f * π (c₁ * r') ∈ I := fun b => by
      obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [← map_mul, ← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_assoc f]
      exact hfJ _
    have hz : π (f * (c₁ * r') * (1 - q * s)) = 0 := by
      have h := hcancel _ hmemI
      simp only [map_mul, map_sub, map_one] at h ⊢
      exact h
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz
  have hfx : f * x = x := by rw [hxdef, ← mul_assoc, ← mul_assoc, hf.eq]
  have hpj : p = (a * (f * (c₁ * r') * (1 - q * s))) * p := by
    calc p = a * x := hp
    _ = a * (f * x) := by rw [hfx]
    _ = a * (f * (c₁ * p)) := by rw [← hxp]
    _ = a * (f * (c₁ * (r' * (1 - q * s) * p))) := by rw [hr'h, hr'p]
    _ = _ := by simp only [mul_assoc]
  have hp0 : p = 0 := PIRSerial.eq_zero_of_one_mem_topKer
    ⟨_, (Ring.jacobson R).mul_mem_left a hfc, by rw [one_mul]; exact hpj⟩
  rw [hxp, hp0, mul_zero]


/-- An idempotent of a left principal ideal ring is central if its image modulo the
Jacobson radical is central. -/
theorem central_lift [IsPrincipalIdealRing R] {e : R} (he : IsIdempotentElem e)
    (hc : ∀ r : R ⧸ Ring.jacobson R,
      Ideal.Quotient.mk (Ring.jacobson R) e * r = r * Ideal.Quotient.mk (Ring.jacobson R) e) :
    ∀ r : R, e * r = r * e := by
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  have heπ := he.map π
  have h₁ : ∀ r : R, e * r * (1 - e) ∈ Ring.jacobson R := by
    intro r
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π (e * r * (1 - e)) = 0
    rw [map_mul, map_mul, map_sub, map_one, hc (π r), mul_assoc,
      mul_sub, mul_one, heπ.eq, sub_self, mul_zero]
  have h₂ : ∀ r : R, (1 - e) * r * e ∈ Ring.jacobson R := by
    intro r
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π ((1 - e) * r * e) = 0
    rw [map_mul, map_mul, map_sub, map_one, mul_assoc, ← hc (π r), ← mul_assoc,
      sub_mul, one_mul, heπ.eq, sub_self, zero_mul]
  intro r
  have h₁' := cross_eq_zero he.one_sub he h₁ r
  have h₂' := cross_eq_zero he he.one_sub h₂ r
  rw [mul_sub, mul_one, sub_eq_zero] at h₁'
  rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h₂'
  exact h₁'.trans h₂'.symm

private theorem primitive_map {S : Type u} [Ring S] (π : R →+* S) (hπ : Function.Surjective π)
    (hnil : ∀ x ∈ RingHom.ker π, IsNilpotent x) {e : R}
    (he : TauCeti.IsPrimitiveIdempotent e) : TauCeti.IsPrimitiveIdempotent (π e) := by
  refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq (he.isIdempotentElem.map π)
    (fun hz => he.ne_zero ?_) ?_
  · have hn := hnil e hz
    exact he.isIdempotentElem.eq_zero_of_isNilpotent hn
  · intro f hf hef hfe
    have h₁ : f * π (1 - e) = 0 := by rw [map_sub, map_one, mul_sub, mul_one, hfe, sub_self]
    have h₂ : π (1 - e) * f = 0 := by rw [map_sub, map_one, sub_mul, one_mul, hef, sub_self]
    obtain ⟨d, hd, hdp, hd₁, hd₂⟩ :=
      exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent π hnil f
        (RingHom.mem_range.mpr (hπ f)) hf (1 - e) he.isIdempotentElem.one_sub h₁ h₂
    rw [mul_sub, mul_one, sub_eq_zero] at hd₁
    rw [sub_mul, one_mul, sub_eq_zero] at hd₂
    rcases he.eq_zero_or_eq hd hd₂.symm hd₁.symm with rfl | rfl
    · left; simpa using hdp.symm
    · exact Or.inr hdp.symm

private theorem mul_eq_zero_of_primitive {S : Type u} [Ring S] (hR : IsLeftRickartRing S)
    {e x : S} (he : TauCeti.IsPrimitiveIdempotent e) (hex : e * x = x) (hx : x ≠ 0)
    {r : S} (hre : r * e = r) (hr : r * x = 0) : r = 0 := by
  obtain ⟨d, hd, hdx⟩ := hR x
  have hde : (1 - e) * d = 1 - e := (hdx _).mp (by rw [sub_mul, one_mul, hex, sub_self])
  have hdex : d * x = 0 := (hdx d).mpr hd.eq
  have hed : d * e = e * d * e := by
    have h := congrArg (· * e) hde
    simp only [sub_mul, one_mul, he.isIdempotentElem.eq, sub_self, sub_eq_zero] at h
    exact h
  have hdei : IsIdempotentElem (d * e) := by
    change (d * e) * (d * e) = d * e
    calc
      (d * e) * (d * e) = d * (e * d * e) := by noncomm_ring
      _ = d * e := by rw [← hed, ← mul_assoc, hd.eq]
  have heed : e * (d * e) = d * e := by rw [← mul_assoc, ← hed]
  have hdee : d * e * e = d * e := by rw [mul_assoc, he.isIdempotentElem.eq]
  rcases he.eq_zero_or_eq hdei heed hdee with hz | hfull
  · calc
      r = r * d * e := by rw [(hdx r).mp hr, hre]
      _ = 0 := by rw [mul_assoc, hz, mul_zero]
  · exact (hx (calc
      x = e * x := hex.symm
      _ = (d * e) * x := by rw [hfull]
      _ = 0 := by rw [mul_assoc, hex, hdex])).elim

private def column (e : R) : Submodule R R :=
  Ring.socle R ⊓ Ideal.span {e}

private def columnMap [IsNoetherianRing R] (hd : IsLeftDualRing R) {e f m : R}
    (hf : IsIdempotentElem f) (hmf : m * f = m) : column e →ₗ[R] column f :=
  LinearMap.codRestrict _ ((LinearMap.mulRight R m).comp (column e).subtype) fun s => by
    change (s : R) * m ∈ column f
    refine ⟨?_, (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mpr (by rw [mul_assoc, hmf])⟩
    rw [socle_eq_rightAnnihilatorIdeal_jacobson_of_johns hd]
    intro j hj
    rw [← mul_assoc, jacobson_mul_socle_eq_zero hj s.property.1, zero_mul]

private theorem columnMap_surjective [IsNoetherianRing R] (hd : IsLeftDualRing R)
    {e f m : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hem : e * m = m) (hmf : m * f = m)
    (hm : ∀ r : R, m * r ∈ Ring.jacobson R → f * r ∈ Ring.jacobson R) :
    Function.Surjective (columnMap hd (e := e) hf hmf) := by
  have hs : ∀ z : R, z ∈ Ring.jacobson R ↔ ∀ s ∈ Ring.socle R, s * z = 0 := by
    intro z
    constructor
    · intro hz s hss
      exact (jacobson_le_rightAnnihilatorIdeal_sq hd hz) s
        ((socle_eq_rightAnnihilatorIdeal_jacobson_of_johns hd) ▸ hss)
    · intro hz
      have hess := isEssential_rightAnnihilatorIdeal_of_isNilpotent
        (isNilpotent_jacobson_of_johns hd)
      exact rightAnnihilatorIdeal_sq_le_jacobson hess
        (show z ∈ rightAnnihilatorIdeal (rightAnnihilatorIdeal (Ring.jacobson R)) from
          fun s hs' => hz s ((socle_eq_rightAnnihilatorIdeal_jacobson_of_johns hd).symm ▸ hs'))
  intro t
  have ht : (t : R) ∈ (column e).map (LinearMap.mulRight R m) := by
    refine hd.mem_of_forall _ fun r hr => ?_
    have hmr : m * r ∈ Ring.jacobson R := (hs _).mpr fun s hss => by
      have hse : s * e ∈ column e := by
        refine ⟨?_, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr (by rw [mul_assoc, he.eq])⟩
        rw [socle_eq_rightAnnihilatorIdeal_jacobson_of_johns hd]
        intro j hj
        rw [← mul_assoc, jacobson_mul_socle_eq_zero hj hss, zero_mul]
      have h := hr (s * e * m) ⟨s * e, hse, rfl⟩
      rwa [mul_assoc s, hem, mul_assoc] at h
    have htf := (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp t.property.2
    simpa [← mul_assoc, htf] using (hs _).mp (hm r hmr) _ t.property.1
  obtain ⟨s, hs, hst⟩ := ht
  exact ⟨⟨s, hs⟩, Subtype.ext hst⟩

private theorem eq_zero_of_cross_ann [IsNoetherianRing R] (hd : IsLeftDualRing R)
    {e f m n : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hem : e * m = m) (hmf : m * f = m) (hfn : f * n = n) (hne : n * e = n)
    (hm : ∀ r : R, m * r ∈ Ring.jacobson R → f * r ∈ Ring.jacobson R)
    (hn : ∀ r : R, n * r ∈ Ring.jacobson R → e * r ∈ Ring.jacobson R)
    {x : R} (hxe : x * e = x) (hxm : x * m = 0) : x = 0 := by
  let g := columnMap hd (e := e) hf hmf
  let k := columnMap hd (e := f) he hne
  have hg := columnMap_surjective hd he hf hem hmf hm
  have hk := columnMap_surjective hd hf he hfn hne hn
  have hi := IsNoetherian.injective_of_surjective_endomorphism (k.comp g) (hk.comp hg)
  by_contra hx₀
  have hspan : Ideal.span ({x} : Set R) ≠ ⊥ := fun h =>
    hx₀ ((Submodule.mem_bot R).mp (h ▸ Ideal.mem_span_singleton_self x))
  have hinf : Ring.socle R ⊓ Ideal.span {x} ≠ ⊥ := isEssential_socle_of_johns hd _ hspan
  obtain ⟨s, ⟨hss, hsx⟩, hs₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hsx
  have hse : r * x ∈ column e := by
    exact ⟨hss, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr (by rw [mul_assoc, hxe])⟩
  have hg₀ : g ⟨r * x, hse⟩ = 0 := Subtype.ext (by
    change r * x * m = 0
    rw [mul_assoc, hxm, mul_zero])
  have hs' : (⟨r * x, hse⟩ : column e) = 0 := hi (by simp [hg₀])
  exact hs₀ (congrArg Subtype.val hs')

private theorem exists_cross_left_inverse [IsNoetherianRing R] (hd : IsLeftDualRing R)
    (hqc : P_109.left R) (hsemi : P_11 (R ⧸ Ring.jacobson R))
    (hrick : IsLeftRickartRing (R ⧸ Ring.jacobson R))
    {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : e * f = 0)
    (pe : TauCeti.IsPrimitiveIdempotent (Ideal.Quotient.mk (Ring.jacobson R) e))
    (pf : TauCeti.IsPrimitiveIdempotent (Ideal.Quotient.mk (Ring.jacobson R) f))
    {x : R ⧸ Ring.jacobson R} (hex : Ideal.Quotient.mk (Ring.jacobson R) e * x = x)
    (hxf : x * Ideal.Quotient.mk (Ring.jacobson R) f = x) (hx : x ≠ 0) :
    ∃ d : R ⧸ Ring.jacobson R, d * x = Ideal.Quotient.mk (Ring.jacobson R) f := by
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x
  let m := e * r * f
  have hm : π m = x := by dsimp [m]; rw [map_mul, map_mul, hr, hex, hxf]
  have hem : e * m = m := by dsimp [m]; rw [← mul_assoc, ← mul_assoc, he.eq]
  have hmf : m * f = m := by dsimp [m]; rw [mul_assoc, hf.eq]
  have hk : ∃ t : R ⧸ Ring.jacobson R, x * t * x ≠ 0 := by
    by_contra! h
    exact hx (hsemi x h)
  obtain ⟨t, ht⟩ := hk
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective t
  let n := f * s * e
  have hn : π n ≠ 0 := by
    intro hz
    apply ht
    calc
      x * t * x = x * π n * x := by
        dsimp [n]
        rw [map_mul, map_mul, hs]
        calc
          x * t * x = (x * π f) * t * (π e * x) := by rw [hxf, hex]
          _ = x * (π f * t * π e) * x := by noncomm_ring
      _ = 0 := by rw [hz, mul_zero, zero_mul]
  have hfn : f * n = n := by dsimp [n]; rw [← mul_assoc, ← mul_assoc, hf.eq]
  have hne : n * e = n := by dsimp [n]; rw [mul_assoc, he.eq]
  have cancel {a b : R} (pb : TauCeti.IsPrimitiveIdempotent (π b))
      (hab : a * b = a) (ha : π a ≠ 0) (k : R)
      (hak : a * k ∈ Ring.jacobson R) : b * k ∈ Ring.jacobson R := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (b * k) = 0
    rw [map_mul]
    by_contra hk
    exact ha (mul_eq_zero_of_primitive hrick pb
      (by rw [← mul_assoc, pb.isIdempotentElem.eq]) hk
      (by rw [← map_mul, hab]) (by
        rw [← mul_assoc, ← map_mul, hab, ← map_mul]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hak))
  have hann (k : R) (hk : k * m = 0) : k * e = 0 := by
    apply eq_zero_of_cross_ann hd he hf hem hmf hfn hne
      (cancel pf hmf (hm.symm ▸ hx)) (cancel pe hne hn)
    · rw [mul_assoc, he.eq]
    · rw [mul_assoc, hem, hk]
  obtain ⟨c, hc⟩ := exists_mul_eq_of_annSplit_principal
    (isAnnSplitRing_of_p109 hqc) hf hmf hef hann
  let d := π f * π c * π e
  have hxd : x * d = π e := by
    calc
      x * d = π (m * c * e) := by
        dsimp [d]
        calc
          x * (π f * π c * π e) = (x * π f) * π c * π e := by noncomm_ring
          _ = π (m * c * e) := by rw [hxf, ← hm, map_mul π (m * c) e, map_mul π m c]
      _ = π e := by rw [← hc, he.eq]
  have hdf : π f * d = d := by dsimp [d]; rw [← mul_assoc, ← mul_assoc, pf.isIdempotentElem.eq]
  have hdx : IsIdempotentElem (d * x) := by
    change (d * x) * (d * x) = d * x
    calc
      (d * x) * (d * x) = d * (x * d) * x := by noncomm_ring
      _ = d * x := by rw [hxd, mul_assoc, hex]
  have hdx₀ : d * x ≠ 0 := by
    intro h₀
    apply hx
    calc
      x = π e * x := hex.symm
      _ = x * (d * x) := by rw [← mul_assoc, hxd]
      _ = 0 := by rw [h₀, mul_zero]
  exact ⟨d, (pf.eq_zero_or_eq hdx (by rw [← mul_assoc, hdf])
    (by rw [mul_assoc, hxf])).resolve_left hdx₀⟩

private theorem eq_zero_of_mul_all {S : Type u} [Ring S] {l : List S}
    (hsum : l.sum = 1) {x : S} (hx : ∀ e ∈ l, e * x = 0) : x = 0 := by
  have h : ∀ t : List S, (∀ e ∈ t, e * x = 0) → t.sum * x = 0 := by
    intro t
    induction t with
    | nil => simp
    | cons e t ih =>
        intro ht
        rw [List.sum_cons, add_mul, ht e List.mem_cons_self,
          ih (fun a ha => ht a (List.mem_cons_of_mem _ ha)), add_zero]
  simpa [hsum] using h l hx

theorem left [IsPrincipalIdealRing R] (h38 : P_38 R) (hd : IsLeftDualRing R)
    (hqc : P_109.left R) (h24 : ¬ P_24 R) : P_37 R := by
  classical
  by_contra hc
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  let A := R ⧸ Ring.jacobson R
  have hA : IsPrincipalIdealRing A :=
    IsPrincipalIdealRing.of_surjective π Ideal.Quotient.mk_surjective
  have hsemi : P_11 A := Goldie.semiprime_of_jacobson_eq_bot (Ring.jacobson_quotient_jacobson R)
  have h86 : P_86.left A := ⟨hasFiniteUniformDimension_of_isNoetherian, inferInstance⟩
  have h71 := T_100122_left ⟨hsemi, (inferInstance : IsBezout A), h86⟩
  have hrick : IsLeftRickartRing A := isLeftRickartRing_of_projective_span_singleton
    fun a => h71 _ (Submodule.fg_span_singleton a)
  have hnil : ∀ x ∈ RingHom.ker π, IsNilpotent x := fun x hx => by
    obtain ⟨n, hn⟩ := isNilpotent_jacobson_of_johns hd
    refine ⟨n, (Submodule.mem_bot R).mp ?_⟩
    rw [← Ideal.zero_eq_bot, ← hn]
    exact Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp hx) _
  obtain ⟨l, hprim, hord, -, hsum⟩ :=
    exists_splitsIntoPrimitives_one (orthogonallyFinite_of_isNoetherianRing
      (inferInstance : IsNoetherianRing R))
  have hsumA : (l.map π).sum = 1 := by rw [← map_list_sum, hsum, map_one]
  have hprimA (e : R) (he : e ∈ l) : TauCeti.IsPrimitiveIdempotent (π e) :=
    primitive_map π Ideal.Quotient.mk_surjective hnil (hprim e he)
  have hne1 (e : R) (he : e ∈ l) : e ≠ 1 := fun h =>
    hc fun x hx => (h ▸ hprim e he).eq_zero_or_eq hx (one_mul _) (mul_one _)
  have hortho {e f : R} (he : e ∈ l) (hf : f ∈ l) (hne : e ≠ f) : e * f = 0 ∧ f * e = 0 :=
    (eq_or_orthogonal_of_pairwise hord e he f hf).resolve_left hne
  have hpartner (e : R) (he : e ∈ l) :
      ∃ f ∈ l, f ≠ e ∧ ∃ r : A, π f * r * π e ≠ 0 := by
    by_contra! hn
    have h₁ (r : A) : (1 - π e) * r * π e = 0 := by
      refine eq_zero_of_mul_all hsumA fun y hy => ?_
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
      by_cases hfe : f = e
      · subst f
        rw [← mul_assoc, ← mul_assoc, mul_sub, mul_one, (hprimA e he).isIdempotentElem.eq,
          sub_self, zero_mul, zero_mul]
      · have ho : π f * π e = 0 := by rw [← map_mul, (hortho hf he hfe).1, map_zero]
        rw [← mul_assoc, ← mul_assoc, mul_sub, mul_one, ho, sub_zero, hn f hf hfe]
    have h₂ (r : A) : π e * r * (1 - π e) = 0 := by
      refine hsemi _ fun s => ?_
      calc
        π e * r * (1 - π e) * s * (π e * r * (1 - π e)) =
            π e * r * ((1 - π e) * s * π e) * r * (1 - π e) := by noncomm_ring
        _ = 0 := by rw [h₁]; simp
    have hcomm (r : A) : π e * r = r * π e := by
      have ha := h₁ r
      have hb := h₂ r
      rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at ha
      rw [mul_sub, mul_one, sub_eq_zero] at hb
      exact hb.trans ha.symm
    exact (h38 e (hprim e he).isIdempotentElem
      (central_lift (hprim e he).isIdempotentElem hcomm)).elim (hprim e he).ne_zero (hne1 e he)
  have hinv {e f : R} (he : e ∈ l) (hf : f ∈ l) (hfe : f ≠ e)
      {x : A} (hfx : π f * x = x) (hxe : x * π e = x) (hx : x ≠ 0) :
      ∃ d : A, d * x = π e :=
    exists_cross_left_inverse hd hqc hsemi hrick
      (hprim f hf).isIdempotentElem (hprim e he).isIdempotentElem (hortho hf he hfe).1
      (hprimA f hf) (hprimA e he) hfx hxe hx
  have hatom (e : R) (he : e ∈ l) : IsAtom (Ideal.span ({π e} : Set A)) := by
    refine isAtom_iff_le_of_ge.mpr ⟨?_, ?_⟩
    · intro hb
      exact (hprimA e he).ne_zero ((Submodule.mem_bot A).mp (hb ▸ Ideal.mem_span_singleton_self _))
    intro I hI hIe
    obtain ⟨x, hxI, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have hxe := (TauCeti.mem_span_singleton_iff_mul_eq_self (hprimA e he).isIdempotentElem).mp
      (hIe hxI)
    have hnonzero : ∃ f ∈ l, π f * x ≠ 0 := by
      by_contra! hn
      exact hx₀ (eq_zero_of_mul_all hsumA fun y hy => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
        exact hn f hf)
    obtain ⟨f, hf, hf₀⟩ := hnonzero
    have hlinv : ∃ d : A, d * x = π e := by
      by_cases hfe : f = e
      · subst f
        obtain ⟨g, hg, hge, r, hr⟩ := hpartner e he
        let p := π g * r * π e
        have hgp : π g * p = p := by dsimp [p]; rw [← mul_assoc, ← mul_assoc, (hprimA g hg).isIdempotentElem.eq]
        have hpe : p * π e = p := by dsimp [p]; rw [mul_assoc, (hprimA e he).isIdempotentElem.eq]
        have hpx : p * x ≠ 0 := by
          intro h
          apply hr
          exact mul_eq_zero_of_primitive hrick (hprimA e he)
            (by rw [← mul_assoc, (hprimA e he).isIdempotentElem.eq]) hf₀ hpe
            (by rw [← mul_assoc, hpe, h])
        obtain ⟨d, hd'⟩ := hinv he hg hge (x := p * x)
          (by rw [← mul_assoc, hgp]) (by rw [mul_assoc, hxe]) hpx
        exact ⟨d * p, by rw [mul_assoc, hd']⟩
      · obtain ⟨d, hd'⟩ := hinv he hf hfe (x := π f * x)
          (by rw [← mul_assoc, (hprimA f hf).isIdempotentElem.eq]) (by rw [mul_assoc, hxe]) hf₀
        exact ⟨d * π f, by rw [mul_assoc, hd']⟩
    obtain ⟨d, hd'⟩ := hlinv
    exact (Ideal.span_singleton_le_iff_mem _).mpr (hd' ▸ I.mul_mem_left d hxI)
  have hmem : ∀ x ∈ l, π x ∈ Ring.socle A := by
    intro x hx
    have hle : Ideal.span ({π x} : Set A) ≤ Ring.socle A := by
      rw [socle_eq_sSup_atoms]
      exact le_sSup (hatom x hx)
    exact hle (Ideal.mem_span_singleton_self _)
  have hS : Ring.socle A = ⊤ := by
    refine (Ideal.eq_top_iff_one _).mpr ?_
    rw [← hsumA]
    exact AddSubmonoid.list_sum_mem (Ring.socle A).toAddSubmonoid fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact hmem e he
  have : IsSemisimpleRing A := (socle_eq_top_iff_isSemisimpleRing A).mp hS
  exact h24 (inferInstance : IsArtinianRing A)

end T101533

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_101533 :
    P_38 R ∧ P_66.right R ∧ P_91.right R ∧ P_109.right R ∧ ¬ P_24 R → P_37 R := by
  rintro ⟨h38, h66, h91, h109, h24⟩
  have : IsPrincipalIdealRing Rᵐᵒᵖ := h66
  exact (SymmetricRingProperty.symmetric_iff' R P_37).mpr
    (T101533.left (P_38.symmetric h38) (isLeftDualRing_iff.mp h91) h109
      (fun h => h24 ((SymmetricRingProperty.symmetric_iff' R P_24).mpr h)))

theorem T_101533_mirror :
    P_38 R ∧ P_66.left R ∧ P_91.left R ∧ P_109.left R ∧ ¬ P_24 R → P_37 R := by
  rintro ⟨h38, h66, h91, h109, h24⟩
  have : IsPrincipalIdealRing R := h66
  exact T101533.left h38 (isLeftDualRing_iff.mp h91) h109 h24

end DartLean
