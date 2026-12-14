module

public import DartLean.Slop.Matrix.CompressibleRules
public import DartLean.Slop.Regular.StablyFiniteLifting
public import DartLean.Slop.RingProperties.P_25.Def

@[expose] public section

universe u

namespace DartLean

/-! # Left Bezout ∧ semiperfect ⟹ compressible

Helpers for `T_101108`.

* `BezoutSemiperfect.corner_mul_eq_one_symm` — if `R ⧸ J(R)` is left Noetherian, every corner
  `cRc` is Dedekind-finite (`U = g + (1 - c)`, `V = a + (1 - c)`: `UV = 1` lifts to `VU = 1`).
* `BezoutSemiperfect.mul_one_sub_eq_zero` — **the key step**: in a ring whose 2-generated left
  ideals are principal, with `cRc` Dedekind-finite modulo `J`, an idempotent `c` with
  `(1 - c) R c ⊆ J` has `c R (1 - c) = 0`.  For `y = c r (1 - c)` write `Rc + Ry = Ra`; the
  component `(1 - c) a` lies in `J a`, so `Ra = R(ca)`; then `ca c` is left invertible in `cRc`,
  hence invertible, and the relation `y c = 0` forces `y = 0`.
* `BezoutSemiperfect.exists_central` — for every idempotent `e` there is a central idempotent
  `u ∈ ReR` with `e u = e`: take the central idempotent generating `R̄ēR̄` in the semisimple ring
  `R̄ = R ⧸ J`, lift it (lift/rad), and make the lift central with the key step applied to `u`
  and `1 - u`.
* `BezoutSemiperfect.p144` — compressibility, via `cornerCenter_eq_centerCorner_of_mem_span`.
-/

namespace BezoutSemiperfect

variable {R : Type u} [Ring R]

/-- If `R ⧸ J(R)` is left Noetherian, the corner `cRc` is Dedekind-finite. -/
theorem corner_mul_eq_one_symm [IsNoetherianRing (R ⧸ Ring.jacobson R)] {c g a : R}
    (hc : IsIdempotentElem c) (hg1 : g * c = g) (hg2 : c * g = g) (ha1 : a * c = a)
    (ha2 : c * a = a) (h : g * a = c) : a * g = c := by
  have hgd : g * (1 - c) = 0 := by rw [mul_sub, mul_one, hg1, sub_self]
  have hda : (1 - c) * a = 0 := by rw [sub_mul, one_mul, ha2, sub_self]
  have had : a * (1 - c) = 0 := by rw [mul_sub, mul_one, ha1, sub_self]
  have hdg : (1 - c) * g = 0 := by rw [sub_mul, one_mul, hg2, sub_self]
  have hdd : (1 - c) * (1 - c) = 1 - c := hc.one_sub.eq
  have hUV : (g + (1 - c)) * (a + (1 - c)) = 1 := by
    rw [add_mul, mul_add, mul_add, h, hgd, hda, hdd]; abel
  set π := Ideal.Quotient.mk (Ring.jacobson R)
  have hVU' : π (a + (1 - c)) * π (g + (1 - c)) = 1 := by
    apply IsDedekindFiniteMonoid.mul_eq_one_symm
    rw [← map_mul, hUV, map_one]
  have hmem : (a + (1 - c)) * (g + (1 - c)) - 1 ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hVU', map_one, sub_self]
  have hidem : IsIdempotentElem ((a + (1 - c)) * (g + (1 - c))) := by
    unfold IsIdempotentElem
    rw [mul_assoc, ← mul_assoc (g + (1 - c)), hUV, one_mul]
  have h1 := eq_one_of_isIdempotentElem_of_sub_one_mem_jacobson hidem hmem
  rw [add_mul, mul_add, mul_add, had, hdg, hdd] at h1
  calc a * g = a * g + 0 + (0 + (1 - c)) - (1 - c) := by abel
    _ = c := by rw [h1]; abel

private theorem corner_mul_eq_one_symm_of_dedekindFinite [IsDedekindFiniteMonoid R] {c g a : R}
    (hc : IsIdempotentElem c) (hg1 : g * c = g) (hg2 : c * g = g) (ha1 : a * c = a)
    (ha2 : c * a = a) (h : g * a = c) : a * g = c := by
  have hgd : g * (1 - c) = 0 := by rw [mul_sub, mul_one, hg1, sub_self]
  have hda : (1 - c) * a = 0 := by rw [sub_mul, one_mul, ha2, sub_self]
  have had : a * (1 - c) = 0 := by rw [mul_sub, mul_one, ha1, sub_self]
  have hdg : (1 - c) * g = 0 := by rw [sub_mul, one_mul, hg2, sub_self]
  have hdd : (1 - c) * (1 - c) = 1 - c := hc.one_sub.eq
  have hUV : (g + (1 - c)) * (a + (1 - c)) = 1 := by
    rw [add_mul, mul_add, mul_add, h, hgd, hda, hdd]; abel
  have hVU := mul_eq_one_symm hUV
  rw [add_mul, mul_add, mul_add, had, hdg, hdd, add_zero, zero_add] at hVU
  exact add_right_cancel (hVU.trans (by abel : 1 = c + (1 - c)))

private theorem mul_one_sub_eq_zero_of_corner [IsBezout R] {c : R}
    (hc : IsIdempotentElem c) (hJ : ∀ r, (1 - c) * r * c ∈ Ring.jacobson R)
    (hcorner : ∀ {g a : R}, g * c = g → c * g = g → a * c = a → c * a = a →
      g * a = c → a * g = c) (r : R) : c * r * (1 - c) = 0 := by
  set y := c * r * (1 - c) with hy
  have hcc : c * c = c := hc.eq
  have hcy : c * y = y := by rw [hy, ← mul_assoc, ← mul_assoc, hcc]
  have hyc : y * c = 0 := by rw [hy, mul_assoc, sub_mul, one_mul, hcc, sub_self, mul_zero]
  obtain ⟨a, ha⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span ({c, y} : Set R))
    (Submodule.fg_span (Set.toFinite _))).principal
  have hmem : ∀ x, x ∈ Ideal.span ({c, y} : Set R) ↔ ∃ t, t * a = x := fun x => by
    rw [ha]; exact Ideal.mem_span_singleton'
  obtain ⟨γ, hγ⟩ := (hmem c).mp (Ideal.subset_span (by simp))
  obtain ⟨δ, hδ⟩ := (hmem y).mp (Ideal.subset_span (by simp))
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.mp ((hmem a).mpr ⟨1, one_mul a⟩)
  set j₀ := (1 - c) * α * c * γ + (1 - c) * β * c * δ with hj₀def
  have hj₀ : j₀ ∈ Ring.jacobson R :=
    add_mem (Ideal.mul_mem_right _ _ (hJ α)) (Ideal.mul_mem_right _ _ (hJ β))
  have hda : (1 - c) * a = j₀ * a := by
    calc (1 - c) * a = (1 - c) * α * (c * c) + (1 - c) * β * (c * y) := by
          rw [hcc, hcy, ← hαβ]; noncomm_ring
      _ = (1 - c) * α * c * (γ * a) + (1 - c) * β * c * (δ * a) := by
          rw [hγ, hδ]; noncomm_ring
      _ = j₀ * a := by rw [hj₀def]; noncomm_ring
  have hu := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hj₀
  set v : R := ↑hu.unit⁻¹ with hv
  have ha' : a = v * (c * a) := by
    have : (1 - j₀) * a = c * a := by
      rw [sub_mul, one_mul, ← hda]; noncomm_ring
    rw [← this, ← mul_assoc, hv, IsUnit.val_inv_mul, one_mul]
  set a' := c * a with ha'def
  have hca' : c * a' = a' := by rw [ha'def, ← mul_assoc, hcc]
  have hγ' : γ * v * a' = c := by rw [mul_assoc, ← ha', hγ]
  have hδ' : δ * v * a' = y := by rw [mul_assoc, ← ha', hδ]
  set γ' := γ * v
  set δ' := δ * v
  set a₁ := a' * c with ha₁
  set g := c * γ' * c with hg
  have hg1 : g * c = g := by rw [hg, mul_assoc, hcc]
  have hg2 : c * g = g := by rw [hg, ← mul_assoc, ← mul_assoc, hcc]
  have ha₁1 : a₁ * c = a₁ := by rw [ha₁, mul_assoc, hcc]
  have ha₁2 : c * a₁ = a₁ := by rw [ha₁, ← mul_assoc, hca']
  have hga : g * a₁ = c := by
    calc g * a₁ = c * (γ' * (c * a')) * c := by rw [hg, ha₁]; noncomm_ring
      _ = c := by rw [hca', hγ', hcc, hcc]
  have hag := hcorner hg1 hg2 ha₁1 ha₁2 hga
  have hδa₁ : δ' * a₁ = 0 := by rw [ha₁, ← mul_assoc, hδ', hyc]
  have hδc : δ' * c = 0 := by rw [← hag, ← mul_assoc, hδa₁, zero_mul]
  calc y = δ' * a' := hδ'.symm
    _ = δ' * c * a' := by rw [mul_assoc δ' c a', hca']
    _ = 0 := by rw [hδc, zero_mul]

/-- Left Bézout and a left Noetherian quotient by the Jacobson radical give Dedekind-finite corners.
A radical off-diagonal corner of an idempotent forces the opposite corner to vanish. -/
theorem mul_one_sub_eq_zero [IsBezout R] [IsNoetherianRing (R ⧸ Ring.jacobson R)] {c : R}
    (hc : IsIdempotentElem c) (hJ : ∀ r, (1 - c) * r * c ∈ Ring.jacobson R) (r : R) :
    c * r * (1 - c) = 0 :=
  mul_one_sub_eq_zero_of_corner hc hJ (corner_mul_eq_one_symm hc) r

/-- Left Bézout and direct finiteness also suffice for the radical off-diagonal argument. -/
theorem mul_one_sub_eq_zero_of_dedekindFinite [IsBezout R] [IsDedekindFiniteMonoid R] {c : R}
    (hc : IsIdempotentElem c) (hJ : ∀ r, (1 - c) * r * c ∈ Ring.jacobson R) (r : R) :
    c * r * (1 - c) = 0 :=
  mul_one_sub_eq_zero_of_corner hc hJ (corner_mul_eq_one_symm_of_dedekindFinite hc) r

/-- **Central support of an idempotent, given a lift.**  Left Bezout ∧ semilocal: if the central
idempotent `f` of `R ⧸ J` generating `R̄ēR̄` lifts to an idempotent of `R`, then `e` has a central
`u ∈ ReR` with `e u = e`.  The lifting hypothesis is only asked of central idempotents `f` with
`f ∈ R̄ēR̄` and `ē f = ē`. -/
theorem exists_central_of_lift [IsBezout R] (h24 : P_24 R) {e : R} (he : IsIdempotentElem e)
    (hlift : ∀ f : R ⧸ Ring.jacobson R, (∀ r, r * f = f * r) → f * f = f →
      f ∈ Submodule.span (R ⧸ Ring.jacobson R)
        (Set.range (Ideal.Quotient.mk (Ring.jacobson R) e * ·)) →
      Ideal.Quotient.mk (Ring.jacobson R) e * f = Ideal.Quotient.mk (Ring.jacobson R) e →
      ∃ u : R, IsIdempotentElem u ∧ Ideal.Quotient.mk (Ring.jacobson R) u = f) :
    ∃ u ∈ Set.center R, e * u = e ∧ u ∈ Submodule.span R (Set.range (e * ·)) := by
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := h24
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  set π := Ideal.Quotient.mk (Ring.jacobson R) with hπ
  set T : Submodule (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) :=
    Submodule.span _ (Set.range (π e * ·)) with hT
  obtain ⟨K, hK⟩ := exists_isCompl T
  obtain ⟨f, hf, k, hk, hfk⟩ := Submodule.mem_sup.mp (hK.sup_eq_top ▸ Submodule.mem_top :
    (1 : R ⧸ Ring.jacobson R) ∈ T ⊔ K)
  have htk : ∀ t ∈ T, t * k = 0 := fun t ht =>
    Submodule.disjoint_def.mp hK.disjoint _ (mul_mem_span_range ht k) (K.smul_mem t hk)
  have hTf : ∀ t ∈ T, t * f = t := fun t ht => by
    have : t * f + t * k = t := by rw [← mul_add, hfk, mul_one]
    rwa [htk t ht, add_zero] at this
  have hfr : ∀ r, f * r * f = f * r := fun r => hTf _ (mul_mem_span_range hf r)
  have hkr : ∀ r, k * r * f = 0 := by
    intro r
    set z := k * r * f with hz
    have hzz : ∀ s, z * s * z = 0 := by
      intro s
      have : f * s * k = 0 := htk _ (mul_mem_span_range hf s)
      calc z * s * z = k * r * (f * s * k) * r * f := by rw [hz]; noncomm_ring
        _ = 0 := by rw [this]; noncomm_ring
    have hzJ : z ∈ Ring.jacobson (R ⧸ Ring.jacobson R) := by
      refine TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun w => ⟨2, ?_⟩
      rw [pow_two, mul_assoc, ← mul_assoc z, hzz, mul_zero]
    rw [Ring.jacobson_quotient_jacobson] at hzJ
    exact hzJ
  have hcen : ∀ r, r * f = f * r := by
    intro r
    calc r * f = (f + k) * r * f := by rw [hfk, one_mul]
      _ = f * r := by rw [add_mul, add_mul, hfr, hkr, add_zero]
  have heT : π e ∈ T := Submodule.subset_span ⟨1, mul_one _⟩
  have hef : π e * f = π e := hTf _ heT
  have hff : f * f = f := hTf f hf
  -- lift `f`
  obtain ⟨u, hui, hπu⟩ := hlift f hcen hff hf hef
  have hJ1 : ∀ r, (1 - u) * r * u ∈ Ring.jacobson R := by
    intro r
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π ((1 - u) * r * u) = 0
    rw [map_mul, map_mul, map_sub, map_one, hπu, sub_mul, sub_mul, one_mul, mul_assoc,
      hcen, ← mul_assoc, hff, sub_self]
  have hJ2 : ∀ r, (1 - (1 - u)) * r * (1 - u) ∈ Ring.jacobson R := by
    intro r
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π ((1 - (1 - u)) * r * (1 - u)) = 0
    rw [map_mul, map_mul, map_sub, map_sub, map_one, hπu, sub_sub_cancel, mul_sub, mul_one,
      hfr, sub_self]
  have h1 := mul_one_sub_eq_zero hui hJ1
  have h2 := mul_one_sub_eq_zero hui.one_sub hJ2
  have hucen : u ∈ Set.center R := by
    rw [Semigroup.mem_center_iff]
    intro r
    have a1 := h1 r
    have a2 := h2 r
    rw [mul_sub, mul_one, sub_eq_zero] at a1
    rw [sub_sub_cancel, sub_mul, sub_mul, one_mul, sub_eq_zero] at a2
    rw [a2]; exact a1.symm
  have hucomm : ∀ r, r * u = u * r := fun r => (Semigroup.mem_center_iff.mp hucen) r
  -- `e u = e`
  have heu : e * u = e := by
    set w := e * (1 - u) with hw
    have hwJ : w ∈ Ring.jacobson R := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hw, map_mul, map_sub, map_one]
      change π e * (1 - π u) = 0
      rw [hπu, mul_sub, mul_one, hef, sub_self]
    have hww : IsIdempotentElem (1 - w) := by
      refine IsIdempotentElem.one_sub ?_
      unfold IsIdempotentElem
      have hc1 : (1 - u) * e = e * (1 - u) := by
        rw [sub_mul, mul_sub, one_mul, mul_one, hucomm]
      rw [hw, mul_assoc, ← mul_assoc (1 - u), hc1, ← mul_assoc, ← mul_assoc, he.eq, mul_assoc,
        hui.one_sub.eq]
    have := eq_one_of_isIdempotentElem_of_sub_one_mem_jacobson hww
      (by rw [sub_sub_cancel_left]; exact neg_mem hwJ)
    have hw0 : w = 0 := by
      have : 1 - (1 - w) = 0 := by rw [this, sub_self]
      rwa [sub_sub_cancel] at this
    rw [hw, mul_sub, mul_one, sub_eq_zero] at hw0
    exact hw0.symm
  refine ⟨u, hucen, heu, ?_⟩
  -- `u ∈ ReR`
  classical
  obtain ⟨s, a, hs⟩ := exists_sum_of_mem_span_range (hπu ▸ hf : π u ∈ T)
  choose a' ha' using fun i => Ideal.Quotient.mk_surjective (I := Ring.jacobson R) (a i)
  choose b' hb' using fun i : R ⧸ Ring.jacobson R =>
    Ideal.Quotient.mk_surjective (I := Ring.jacobson R) i
  set s' := ∑ i ∈ s, a' i * e * b' i with hs'
  have hs'mem : s' ∈ Submodule.span R (Set.range (e * ·)) := by
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b' i, rfl⟩)
  have hπs' : π s' = π u := by
    rw [hs', map_sum, ← hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, ha', hb']
  have hj : u - s' ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    change π u - π s' = 0
    rw [hπs', sub_self]
  have hu1 := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hj
  have hus : u * (1 - (u - s')) = u * s' := by
    rw [mul_sub, mul_one, mul_sub, hui.eq]; abel
  have : u = u * s' * ↑hu1.unit⁻¹ := by
    rw [← hus, mul_assoc, IsUnit.mul_val_inv, mul_one]
  rw [this]
  exact mul_mem_span_range (Submodule.smul_mem _ u hs'mem) _

/-- **Central support of an idempotent.**  Left Bezout ∧ semiperfect: every idempotent `e` has a
central `u ∈ ReR` with `e u = e`. -/
theorem exists_central [IsBezout R] (h25 : P_25 R) {e : R} (he : IsIdempotentElem e) :
    ∃ u ∈ Set.center R, e * u = e ∧ u ∈ Submodule.span R (Set.range (e * ·)) := by
  refine exists_central_of_lift h25.1 he fun f _ hff _ _ => ?_
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective f
  have hxx : x * x - x ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hx, hff, sub_self]
  obtain ⟨u, huu, hux⟩ := (P25.liftRad_iff.mp h25.2) x hxx
  refine ⟨u, huu, ?_⟩
  have : Ideal.Quotient.mk (Ring.jacobson R) (u - x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hux
  rw [map_sub, sub_eq_zero] at this
  rw [this]; exact hx

/-- **Left Bezout ∧ semiperfect ⟹ compressible.** -/
theorem p144 [IsBezout R] (h25 : P_25 R) : P_144 R := by
  intro e he
  obtain ⟨u, hu, heu, hmem⟩ := exists_central h25 he
  exact cornerCenter_eq_centerCorner_of_mem_span he hu heu hmem

/-- A left identity of a two-sided ideal in a directly finite left Bézout ring is central. -/
theorem center_of_left_identity [IsBezout R] [IsDedekindFiniteMonoid R]
    {T : Ideal R} [T.IsTwoSided] {t : R} (ht : t ∈ T)
    (hfix : ∀ x ∈ T, t * x = x) : t ∈ Set.center R := by
  have he : IsIdempotentElem t := hfix _ ht
  have hl (r : R) : (1 - t) * r * t = 0 := by
    rw [mul_assoc, sub_mul, one_mul, hfix _ (T.mul_mem_left r ht), sub_self]
  have hr (r : R) : t * r * (1 - t) = 0 :=
    BezoutSemiperfect.mul_one_sub_eq_zero_of_dedekindFinite he (fun r => hl r ▸ zero_mem _) r
  exact Semigroup.mem_center_iff.mpr fun r => by
    have h₁ : r * t = t * (r * t) := sub_eq_zero.mp (by simpa [sub_mul, mul_assoc] using hl r)
    have h₂ : t * r = t * (r * t) := sub_eq_zero.mp (by simpa [mul_sub, mul_assoc] using hr r)
    exact h₁.trans h₂.symm

/-- A right identity of a two-sided ideal in a directly finite left Bézout ring is central. -/
theorem center_of_right_identity [IsBezout R] [IsDedekindFiniteMonoid R]
    {T : Ideal R} [T.IsTwoSided] {t : R} (ht : t ∈ T)
    (hfix : ∀ x ∈ T, x * t = x) : t ∈ Set.center R := by
  have he : IsIdempotentElem t := hfix _ ht
  have hr (r : R) : t * r * (1 - t) = 0 := by
    rw [mul_sub, mul_one, hfix _ (T.mul_mem_right r ht), sub_self]
  have hl (r : R) : (1 - t) * r * t = 0 := by
    simpa [sub_sub_cancel] using
      BezoutSemiperfect.mul_one_sub_eq_zero_of_dedekindFinite he.one_sub
        (fun a => by rw [sub_sub_cancel, hr]; exact zero_mem _) r
  exact Semigroup.mem_center_iff.mpr fun r => by
    have h₁ : r * t = t * (r * t) := sub_eq_zero.mp (by simpa [sub_mul, mul_assoc] using hl r)
    have h₂ : t * r = t * (r * t) := sub_eq_zero.mp (by simpa [mul_sub, mul_assoc] using hr r)
    exact h₁.trans h₂.symm

end BezoutSemiperfect

end DartLean
