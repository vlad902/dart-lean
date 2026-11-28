module

public import DartLean.Slop.RingTheorems.T_101424.SaturatedTrace
public import DartLean.Slop.RingTheorems.T_101424.UniformPushout

@[expose] public section

namespace DartLean.ZornFPFSimpleInjective

/-! # Simple-image extension within a local support -/

universe u

variable {R : Type u} [Ring R]

private theorem span_map_apply {e : R} (he : IsIdempotentElem e)
    (f : (Ideal.span ({e} : Set R) : Ideal R) →ₗ[R] R)
    (x : (Ideal.span ({e} : Set R) : Ideal R)) :
    f x = (x : R) * f ⟨e, Submodule.mem_span_singleton_self _⟩ := by
  let e' : (Ideal.span ({e} : Set R) : Ideal R) := ⟨e, Submodule.mem_span_singleton_self _⟩
  have hx : (x : R) • e' = x := Subtype.ext
    ((TauCeti.mem_span_singleton_iff_mul_eq_self he).mp x.property)
  have hf := congrArg f hx
  rw [map_smul, smul_eq_mul] at hf
  exact hf.symm

private theorem supported_mul_in_span {e : R} (he : IsIdempotentElem e) (x a : R)
    (ha : a * e = a) : x * a ∈ (Ideal.span {e} : Ideal R) := by
  rw [TauCeti.mem_span_singleton_iff_mul_eq_self he, mul_assoc, ha]

private theorem endo_stabilizes_simple {V H : Ideal R} [IsSimpleModule R V] (hVH : V ≤ H)
    (hsmall : ∀ S : Submodule R H, S ≠ ⊥ → (Submodule.inclusion hVH).range ≤ S)
    (F : V →ₗ[R] H) (v : V) : (F v : R) ∈ V := by
  classical
  by_cases hF : F = 0
  · simp [hF]
  have hs : IsSimpleModule R F.range :=
    IsSimpleModule.congr (LinearEquiv.ofInjective F (LinearMap.injective_of_ne_zero hF)).symm
  have hs' : IsSimpleModule R (Submodule.inclusion hVH).range :=
    IsSimpleModule.congr (LinearEquiv.ofInjective _ (Submodule.inclusion_injective hVH)).symm
  have ha := isSimpleModule_iff_isAtom.mp hs
  have ha' := isSimpleModule_iff_isAtom.mp hs'
  have heq := (ha.le_iff_eq ha'.1).mp (hsmall _ ha.ne_bot)
  have hx : F v ∈ (Submodule.inclusion hVH).range := heq ▸ LinearMap.mem_range_self F v
  obtain ⟨x, hx⟩ := hx
  exact congrArg Subtype.val hx ▸ x.property

private theorem nil_action_zero {V : Ideal R} [IsSimpleModule R V]
    {a : R} (hstab : ∀ v ∈ V, v * a ∈ V) (ha : IsNilpotent a) :
    ∀ v ∈ V, v * a = 0 := by
  let F : V →ₗ[R] V :=
    LinearMap.codRestrict V ((LinearMap.mulRight R a).comp V.subtype)
      fun v => hstab v.val v.property
  by_cases hF : F = 0
  · intro v hv
    exact congrArg Subtype.val (LinearMap.congr_fun hF ⟨v, hv⟩)
  have hinj := LinearMap.injective_of_ne_zero hF
  have hpow (n : ℕ) (x : V) : ((F ^ n) x : R) = x.val * a ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show F ^ (n + 1) = F * F ^ n from pow_succ' F n]
      change ((F ^ n) x : R) * a = x.val * a ^ (n + 1)
      rw [ih, pow_succ, mul_assoc]
  have hinj' (n : ℕ) : Function.Injective (F ^ n) := by
    induction n with
    | zero => exact Function.injective_id
    | succ n ih => rw [pow_succ]; exact ih.comp hinj
  obtain ⟨n, hn⟩ := ha
  intro v hv
  have hzero : (F ^ n) ⟨v, hv⟩ = (F ^ n) 0 := by
    apply Subtype.ext
    rw [hpow, hpow, hn]
    simp
  have h : v = 0 := congrArg Subtype.val (hinj' n hzero)
  rw [h, zero_mul]

private theorem local_realizes_inverse (hF : P_79.left R)
    (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x)
    {h p : R} (hh : IsLocalIdempotent h) (hp : IsIdempotentElem p)
    (hsep : ∀ z : R, (∀ a : R, z * a * h = 0) → z * p = 0 → z = 0)
    (hsat : ∀ a b : R, h * a * p * b * h ∈ Ring.jacobson R)
    (V : Ideal R) [IsSimpleModule R V] (hVH : V ≤ Ideal.span {h})
    (hsmall : ∀ S : Submodule R ↥(Ideal.span ({h} : Set R) : Ideal R),
      S ≠ ⊥ → (Submodule.inclusion hVH).range ≤ S)
    (η : V ≃ₗ[R] V) :
    ∃ a : R, ∀ v : V, ((η v : V) : R) * a = v.val := by
  classical
  let H : Ideal R := Ideal.span {h}
  let h' : H := ⟨h, Submodule.mem_span_singleton_self _⟩
  let incl : V →ₗ[R] H := Submodule.inclusion hVH
  let f := incl.comp η.toLinearMap
  have hinc : Function.Injective incl := Submodule.inclusion_injective hVH
  have hf : Function.Injective f := hinc.comp η.injective
  obtain ⟨φ, m, hm⟩ := exists_corner_trace hF hh hp hsep hsat
    (Pushout.inr f incl) (Pushout.inr_injective f incl hf)
  let c : R := φ (Pushout.inl f incl h')
  let d : R := φ (Pushout.inr f incl h')
  let c' := h * c * h
  let d' := h * d * h
  have hfix (v : V) : (v : R) * h = v :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self hh.isIdempotentElem).mp (hVH v.property)
  have hrel (v : V) : (η v).val * c' = v.val * d' := by
    have eq := congrArg φ (Pushout.relation f incl v)
    have eq' : (η v).val * c = v.val * d := by
      have hf₁ : φ (Pushout.inl f incl (incl (η v))) = (η v).val * c :=
        span_map_apply hh.isIdempotentElem (φ.comp (Pushout.inl f incl)) (incl (η v))
      have hf₂ : φ (Pushout.inr f incl (incl v)) = v.val * d :=
        span_map_apply hh.isIdempotentElem (φ.comp (Pushout.inr f incl)) (incl v)
      exact hf₁.symm.trans (eq.trans hf₂)
    simp only [c', d', ← mul_assoc, hfix, eq']
  have hnot_both : ¬ (c' ∈ Ring.jacobson R ∧ d' ∈ Ring.jacobson R) := by
    rintro ⟨hc, hd⟩
    obtain ⟨x, y, hm'⟩ := Pushout.exists_repr f incl m
    apply hm
    rw [hm', map_add]
    have hcx : φ (Pushout.inl f incl x) = x.val * c :=
      span_map_apply hh.isIdempotentElem (φ.comp (Pushout.inl f incl)) x
    have hdy : φ (Pushout.inr f incl y) = y.val * d :=
      span_map_apply hh.isIdempotentElem (φ.comp (Pushout.inr f incl)) y
    have hx := (TauCeti.mem_span_singleton_iff_mul_eq_self hh.isIdempotentElem).mp x.property
    have hy := (TauCeti.mem_span_singleton_iff_mul_eq_self hh.isIdempotentElem).mp y.property
    rw [hcx, hdy, mul_add, add_mul]
    have hxe : h * (x.val * c) * h = (h * x.val) * c' := by
      have hxh : (h * x.val) * h = h * x.val := by rw [mul_assoc, hx]
      calc
        h * (x.val * c) * h = (h * x.val) * c * h := by simp only [mul_assoc]
        _ = ((h * x.val) * h) * c * h := by rw [hxh]
        _ = (h * x.val) * c' := by simp only [c', mul_assoc]
    have hye : h * (y.val * d) * h = (h * y.val) * d' := by
      have hyh : (h * y.val) * h = h * y.val := by rw [mul_assoc, hy]
      calc
        h * (y.val * d) * h = (h * y.val) * d * h := by simp only [mul_assoc]
        _ = ((h * y.val) * h) * d * h := by rw [hyh]
        _ = (h * y.val) * d' := by simp only [d', mul_assoc]
    rw [hxe, hye]
    exact add_mem ((Ring.jacobson R).mul_mem_left _ hc) ((Ring.jacobson R).mul_mem_left _ hd)
  have hc_l : h * c' = c' := by dsimp [c']; simp only [← mul_assoc, hh.isIdempotentElem.eq]
  have hc_r : c' * h = c' := by dsimp [c']; simp only [mul_assoc, hh.isIdempotentElem.eq]
  have hd_l : h * d' = d' := by dsimp [d']; simp only [← mul_assoc, hh.isIdempotentElem.eq]
  have hd_r : d' * h = d' := by dsimp [d']; simp only [mul_assoc, hh.isIdempotentElem.eq]
  have hdJ : d' ∉ Ring.jacobson R := by
    intro hd
    have hc : c' ∉ Ring.jacobson R := fun hc => hnot_both ⟨hc, hd⟩
    obtain ⟨b, _, _, hcb, _⟩ := (hh.mem_jacobson_or_isUnit c' hc_l hc_r).resolve_left hc
    let G : V →ₗ[R] H := LinearMap.codRestrict H ((LinearMap.mulRight R d').comp V.subtype)
      fun v => supported_mul_in_span hh.isIdempotentElem _ _ hd_r
    have hstab (v : R) (hv : v ∈ V) : v * d' ∈ V :=
      endo_stabilizes_simple hVH hsmall G ⟨v, hv⟩
    have hz := nil_action_zero hstab (hnil _ hd)
    have : Nontrivial V := IsSimpleModule.nontrivial R V
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hzero := hrel v
    rw [hz _ v.property] at hzero
    apply hv
    apply η.injective
    apply Subtype.ext
    change (η v).val = (η (0 : V)).val
    rw [map_zero]
    calc
      (η v).val = (η v).val * h := (hfix _).symm
      _ = ((η v).val * c') * b := by rw [mul_assoc, hcb]
      _ = 0 := by rw [hzero, zero_mul]
  obtain ⟨b, _, _, hdb, _⟩ := (hh.mem_jacobson_or_isUnit d' hd_l hd_r).resolve_left hdJ
  refine ⟨c' * b, fun v => ?_⟩
  rw [← mul_assoc, hrel, mul_assoc, hdb, hfix]

/-- Any simple-image map with values in the principal ideal of an eligible local
idempotent extends, using its saturated complement. -/
theorem local_extends (hF : P_79.left R) (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x)
    {h p : R} (hh : IsLocalIdempotent h) (hp : IsIdempotentElem p)
    (hsep : ∀ z : R, (∀ a : R, z * a * h = 0) → z * p = 0 → z = 0)
    (hsat : ∀ a b : R, h * a * p * b * h ∈ Ring.jacobson R)
    (T : Ideal R) (f : T →ₗ[R] R) [IsSimpleModule R (LinearMap.range f)]
    (hV : f.range ≤ Ideal.span {h}) :
    ∃ a : R, ∀ t : T, t.val * a = f t := by
  classical
  let V := f.range
  let H : Ideal R := Ideal.span {h}
  let h' : H := ⟨h, Submodule.mem_span_singleton_self _⟩
  let inc : V →ₗ[R] H := Submodule.inclusion hV
  obtain ⟨Q, _, _, π, j, hπ, hj, hrel, hsmall⟩ := exists_cyclic_uniform T f
  have : Module.Finite R Q := Module.Finite.of_surjective π hπ
  have : Module.Finite R H := Module.Finite.of_fg (Submodule.fg_span_singleton h)
  obtain ⟨φ, m, hm⟩ := exists_corner_trace hF hh hp hsep hsat
    (Pushout.inr j inc) (Pushout.inr_injective j inc hj)
  let φ₁ := φ.comp (Pushout.inl j inc)
  let φ₂ := φ.comp (Pushout.inr j inc)
  let c := φ₁ (π 1)
  let d := φ₂ h'
  have hφ₁ (r : R) : φ₁ (π r) = r * c :=
    LinearMap.congr_fun (eq_mulRight_one (φ₁.comp π)) r
  have hφ₂ (y : H) : φ₂ y = y.val * d := span_map_apply hh.isIdempotentElem φ₂ y
  have hfix (x : V) : x.val * h = x.val :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self hh.isIdempotentElem).mp (hV x.property)
  have hd : h * d = d := by
    change h • φ₂ h' = φ₂ h'
    rw [← map_smul, show h • h' = h' from Subtype.ext hh.isIdempotentElem.eq]
  have hcd (t : T) : t.val * c = f t * d := by
    have he := congrArg φ (Pushout.relation j inc (f.rangeRestrict t))
    change φ₁ (j (f.rangeRestrict t)) = φ₂ (inc (f.rangeRestrict t)) at he
    rw [hrel, hφ₁, hφ₂] at he
    exact he
  by_cases hdJ : d * h ∈ Ring.jacobson R
  swap
  · obtain ⟨b, _, _, hdb, _⟩ := (hh.mem_jacobson_or_isUnit (d * h)
      (by rw [← mul_assoc, hd]) (by rw [mul_assoc, hh.isIdempotentElem.eq])).resolve_left hdJ
    refine ⟨c * h * b, fun t => ?_⟩
    have he := hfix (f.rangeRestrict t)
    change f t * h = f t at he
    calc
      t.val * (c * h * b) = (t.val * c) * (h * b) := by simp only [mul_assoc]
      _ = f t * ((d * h) * b) := by rw [hcd]; simp only [mul_assoc]
      _ = f t := by rw [hdb, he]
  obtain ⟨x, y, hm'⟩ := Pushout.exists_repr j inc m
  obtain ⟨r, hr⟩ := hπ x
  have hcJ : h * r * c * h ∉ Ring.jacobson R := by
    intro hc
    apply hm
    rw [hm', ← hr, map_add]
    change h * (φ₁ (π r) + φ₂ y) * h ∈ Ring.jacobson R
    rw [hφ₁, hφ₂, mul_add, add_mul]
    exact add_mem (by simpa only [mul_assoc] using hc)
      (by simpa only [mul_assoc] using (Ring.jacobson R).mul_mem_left (h * y.val) hdJ)
  let k := h * r * c * h
  have hk_l : h * k = k := by dsimp [k]; simp only [← mul_assoc, hh.isIdempotentElem.eq]
  have hk_r : k * h = k := by dsimp [k]; simp only [mul_assoc, hh.isIdempotentElem.eq]
  obtain ⟨b, _, hbh, hkb, _⟩ := (hh.mem_jacobson_or_isUnit k hk_l hk_r).resolve_left hcJ
  let l : H →ₗ[R] Q := π.comp ((LinearMap.mulRight R r).comp H.subtype)
  let v : Q →ₗ[R] H :=
    LinearMap.codRestrict H ((LinearMap.mulRight R (h * b)).comp φ₁)
      fun q => supported_mul_in_span hh.isIdempotentElem _ _ (by rw [mul_assoc, hbh])
  have hvl : Function.LeftInverse v l := by
    intro z
    apply Subtype.ext
    change φ₁ (π (z.val * r)) * (h * b) = z.val
    have hz := (TauCeti.mem_span_singleton_iff_mul_eq_self hh.isIdempotentElem).mp z.property
    have he : φ₁ (π (z.val * r)) * (h * b) = (z.val * h) * (k * b) := by
      rw [hφ₁, hz]
      conv_rhs => rw [show k = h * r * c * h from rfl, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        ← mul_assoc, hz]
      simp only [mul_assoc]
    rw [he, hkb, hz, hz]
  have hHn : (H : Ideal R) ≠ ⊥ :=
    (Submodule.ne_bot_iff H).mpr ⟨h, h'.property, hh.ne_zero⟩
  have : Nontrivial H := Submodule.nontrivial_iff_ne_bot.mpr hHn
  have hj₀ : j.range ≠ ⊥ := by
    intro he
    have : Nontrivial V := IsSimpleModule.nontrivial R V
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    exact hx (hj ((LinearMap.congr_fun (LinearMap.range_eq_bot.mp he) x).trans (map_zero j).symm))
  have hls := surjective_of_split_of_unique_simple hj₀ hsmall l v hvl
  let ρ : Q ≃ₗ[R] H := (LinearEquiv.ofBijective l ⟨hvl.injective, hls⟩).symm
  let F : V →ₗ[R] H := ρ.toLinearMap.comp j
  have hF_small (A : Submodule R H) (hA : A ≠ ⊥) : F.range ≤ A := by
    have hpre : A.comap ρ.toLinearMap ≠ ⊥ := by
      intro hb
      exact hA (by simpa [hb] using
        (Submodule.map_comap_eq_of_surjective ρ.surjective A).symm)
    rintro _ ⟨x, rfl⟩
    exact hsmall _ hpre ⟨x, rfl⟩
  have hinc : Function.Injective inc := Submodule.inclusion_injective hV
  have hrangeF : IsSimpleModule R F.range :=
    IsSimpleModule.congr (LinearEquiv.ofInjective F (ρ.injective.comp hj)).symm
  have hrangeI : IsSimpleModule R inc.range :=
    IsSimpleModule.congr (LinearEquiv.ofInjective inc hinc).symm
  have hai := isSimpleModule_iff_isAtom.mp hrangeI
  have haf := isSimpleModule_iff_isAtom.mp hrangeF
  have heq : F.range = inc.range := (hai.le_iff_eq haf.1).mp (hF_small _ hai.ne_bot)
  let η : V ≃ₗ[R] V := (LinearEquiv.ofInjective F (ρ.injective.comp hj)).trans
    ((LinearEquiv.ofEq _ _ heq).trans (LinearEquiv.ofInjective inc hinc).symm)
  have hη (x : V) : (η x : R) = (F x : R) := by
    have he : inc (η x) = F x := by
      change inc ((LinearEquiv.ofInjective inc hinc).symm
        ((LinearEquiv.ofEq _ _ heq) ((LinearEquiv.ofInjective F (ρ.injective.comp hj)) x))) = F x
      rw [← LinearEquiv.ofInjective_apply]
      exact congrArg Subtype.val ((LinearEquiv.ofInjective inc hinc).apply_symm_apply _)
    exact congrArg Subtype.val he
  obtain ⟨a, ha⟩ := local_realizes_inverse hF hnil hh hp hsep hsat V hV
    (fun A hA => heq ▸ hF_small A hA) η
  refine ⟨(ρ (π 1) : R) * a, fun t => ?_⟩
  have he := ha (f.rangeRestrict t)
  rw [hη] at he
  change ((ρ (j (f.rangeRestrict t))) : R) * a = (f t : R) at he
  rw [hrel] at he
  have hπt : π t.val = t.val • π 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [hπt, map_smul] at he
  change (t.val * (ρ (π 1) : R)) * a = f t at he
  simpa only [mul_assoc] using he

end DartLean.ZornFPFSimpleInjective
