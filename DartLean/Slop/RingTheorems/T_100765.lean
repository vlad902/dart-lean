module

public import DartLean.RingProperties.P_20.Def
public import DartLean.Slop.RingTheorems.T_94
public import DartLean.Slop.RingTheorems.T_102
public import DartLean.Slop.RingTheorems.T_106
public import DartLean.Slop.Injectivity.NYTheorem422
public import DartLean.Slop.QuasiFrobenius.KaschNonsingular

@[expose] public section

universe u

namespace DartLean

/-! # `T_100765` — semiprimary ∧ left CS ∧ left Kasch ⟹ left continuous

Left quasi-continuity (`P_109`, the conclusion first proposed) follows by `T_138`.

**Citation.**  None; own proof.

**Proof.**  Let `R` be semiprimary, left CS and left Kasch.
1. `R` is semiregular (`T_94`, `T_106`, `T_102`), and `soc(_R R)` is essential
   (`NY422.isEssential_socle`).  For a local idempotent `f`, `R f` is uniform (CS only,
   `NY422.exists_mul_eq_of_mem_socle`), so `soc(R f)` is simple.
2. **Socle types determine types** (`typ_eq_of_socle`).  Left Kasch puts a minimal left ideal of
   every simple type inside some local `R F` (`ContKasch.exists_data_fwd`), so
   "type of `f` ↦ type of `soc(R f)`" is surjective on the finitely many types, hence injective.
3. **`soc(_R R) · J = 0`** (`socle_mul_jacobson_of_kasch`).  Reduce to a minimal `z ∈ R f`
   (`f` local) and `a ∈ f J` with `z a ≠ 0` (`exists_local_of_mul_ne_zero`).  The CS closure of
   `R a` has a local summand `R f'` containing the image `w = z a d ≠ 0` of `z`; by step 2,
   `R f' ≅ R f`, which gives `c₀ ∈ J` with `z c₀ ∈ R z \ 0`.  Right multiplication by `c₀` is then
   injective on the simple `R z`, so `z c₀ⁿ ≠ 0` for all `n`, contradicting `J` nilpotent
   (`false_of_mul_ne_zero`).
4. Hence every `a ∈ J` has essential left annihilator (it contains the socle), and a semiregular
   ring with `J ⊆ Z(_R R)` is left C2 (`isC2Ring_of_isSemiregularRing`, Nicholson–Yousif
   Lemma 4.25).  CS + C2 is `P_92`. -/

namespace SemiprimaryCSKasch

variable {R : Type u} [Ring R]

open ContKasch

/-- **`R f` is uniform** (left CS, `f` local): a minimal `y ∈ R f` lies in `R y'` for every
nonzero `y' ∈ R f`. -/
theorem exists_mul_eq_of_isMinElt (hcs : IsCSRing R) {f y y' : R} (hf : IsLocalIdempotent f)
    (hy : IsMinElt y) (hyf : y * f = y) (hy'0 : y' ≠ 0) (hy'f : y' * f = y') :
    ∃ s : R, s * y' = y := by
  obtain ⟨s, hs⟩ := NY422.exists_mul_eq_of_mem_socle hcs hf hy'0 hy'f hy.mem_socle
  exact ⟨s, by rw [← hs, hyf]⟩

/-- Right multiplication is injective on a minimal left ideal once it is nonzero on a generator. -/
theorem mul_mul_ne_zero {e x b : R} (hx : IsMinElt x) (hex : e * x ≠ 0) (hxb : x * b ≠ 0) :
    e * (x * b) ≠ 0 := by
  obtain ⟨v, hv⟩ := hx.2 e hex
  intro h0
  apply hxb
  calc x * b = v * (e * (x * b)) := by rw [← mul_assoc e, ← mul_assoc v, hv]
    _ = 0 := by rw [h0, mul_zero]

/-- Two local idempotents moving the same minimal left ideal have the same type. -/
theorem typ_eq_of_mul_ne_zero {e e' x s : R} (he : IsLocalIdempotent e)
    (he' : IsLocalIdempotent e') (hx : IsMinElt x) (hex : e * x ≠ 0) (he'x : e' * (s * x) ≠ 0) :
    typ e = typ e' := by
  obtain ⟨v, hv⟩ := hx.2 e hex
  refine (typ_eq_of_not_mem he' he (r := s * v) fun hJ => he'x ?_).symm
  have := hx.jac_mul hJ
  calc e' * (s * x) = e' * (s * v) * e * x := by
        conv_lhs => rw [← hv]
        simp only [mul_assoc]
    _ = 0 := this

section Kasch

variable (hR : IsSemiperfectRing R) (hcs : IsCSRing R)
  (hK : ∀ m : Ideal R, m.IsMaximal → ∃ a : R, a ≠ 0 ∧ ∀ x ∈ m, x * a = 0)
  (hsoc : IsEssential (Ring.socle R))
include hR hcs hK hsoc

/-- **Socle types determine types** (left Kasch + pigeonhole, CS only): if minimal left ideals
`R z ⊆ R f` and `R z' ⊆ R f'` (`f, f'` local) are moved by the same local `e`, then
`R f ≅ R f'`.  Kasch makes "type of `f` ↦ type of `soc(R f)`" surjective on the finitely many
types, hence injective. -/
theorem typ_eq_of_socle {e f f' z z' : R} (he : IsLocalIdempotent e) (hf : IsLocalIdempotent f)
    (hf' : IsLocalIdempotent f') (hz : IsMinElt z) (hzf : z * f = z) (hz' : IsMinElt z')
    (hz'f : z' * f' = z') (hez : e * z ≠ 0) (hez' : e * z' ≠ 0) : typ f = typ f' := by
  classical
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := hR.1
  have hdata : ∀ f : {f : R // IsLocalIdempotent f}, ∃ y : R, IsMinElt y ∧ y * f.val = y := by
    rintro ⟨f, hf⟩
    have hne := hsoc (Ideal.span {f}) (fun h0 => hf.ne_zero (Ideal.span_singleton_eq_bot.mp h0))
    have := isSemisimpleModule_of_le_socle
      (inf_le_left : Ring.socle R ⊓ Ideal.span {f} ≤ Ring.socle R)
    rcases IsSemisimpleModule.eq_bot_or_exists_simple_le (Ring.socle R ⊓ Ideal.span {f}) with
      h0 | ⟨m, hm, hms⟩
    · exact absurd h0 hne
    have hat := isSimpleModule_iff_isAtom.mp hms
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hat.1
    exact ⟨y, isMinElt_of_isAtom hat hy hy0,
      (TauCeti.mem_span_singleton_iff_mul_eq_self hf.isIdempotentElem).mp (hm hy).2⟩
  choose Y hY hYf using hdata
  choose Ψ hΨ hΨY using fun f : {f : R // IsLocalIdempotent f} =>
    exists_local_mul_ne_zero hR (hY f).1
  -- the socle type of `R f` is read off any minimal `z ∈ R f`
  have key : ∀ (f : {f : R // IsLocalIdempotent f}) (z e : R), IsLocalIdempotent e →
      IsMinElt z → z * f.val = z → e * z ≠ 0 → typ (Ψ f) = typ e := by
    intro f z e he hz hzf hez
    obtain ⟨s, hs⟩ := exists_mul_eq_of_isMinElt hcs f.property (hY f) (hYf f) hz.1 hzf
    exact (typ_eq_of_mul_ne_zero he (hΨ f) hz hez (by rw [hs]; exact hΨY f)).symm
  -- well defined on types
  have hwd : ∀ f f' : {f : R // IsLocalIdempotent f}, typ f.val = typ f'.val →
      typ (Ψ f) = typ (Ψ f') := by
    intro f f' h
    obtain ⟨r, hr⟩ := exists_not_mem_of_typ_eq f.property f'.property h
    obtain ⟨a, b, hfa, haf, hfb, hbf, hab⟩ := exists_retract f'.property f.property.isIdempotentElem hr
    have hba := mul_eq_of_retract f.property hfa haf hfb hbf hab f'.property.ne_zero
    have hyb : Y f * b ≠ 0 := fun h0 => (hY f).1 (by
      rw [← hYf f, ← hba, ← mul_assoc, h0, zero_mul])
    exact (key f' (Y f * b) (Ψ f) (hΨ f) ((hY f).mul_right hyb) (by rw [mul_assoc, hbf])
      (mul_mul_ne_zero (hY f) (hΨY f) hyb)).symm
  -- surjective (Kasch)
  have hsurj : ∀ e : {e : R // IsLocalIdempotent e}, ∃ f : {f : R // IsLocalIdempotent f},
      typ (Ψ f) = typ e.val := by
    intro e
    obtain ⟨F, X, hF, hX, hXF, hEX⟩ := exists_data_fwd hR hcs hK e.property
    exact ⟨⟨F, hF⟩, key ⟨F, hF⟩ X e.val e.property hX hXF (by rw [hEX]; exact hX.1)⟩
  let α := {f : R // IsLocalIdempotent f}
  let τ : α → isotypicComponents (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) :=
    fun a => ⟨typ a.val, typ_mem a.property⟩
  let rep : Set.range τ → α := fun s => s.property.choose
  have hrep : ∀ s : Set.range τ, τ (rep s) = s := fun s => s.property.choose_spec
  let Φ : Set.range τ → Set.range τ := fun s => ⟨τ ⟨Ψ (rep s), hΨ (rep s)⟩, _, rfl⟩
  have hΦ : ∀ a : α, (Φ ⟨τ a, a, rfl⟩ : _) = τ ⟨Ψ a, hΨ a⟩ := by
    intro a
    apply Subtype.ext
    exact hwd _ _ (congrArg Subtype.val (hrep ⟨τ a, a, rfl⟩))
  have hΦs : Function.Surjective Φ := by
    rintro ⟨_, e, rfl⟩
    obtain ⟨f, hf⟩ := hsurj e
    refine ⟨⟨τ f, f, rfl⟩, Subtype.ext ?_⟩
    rw [hΦ]
    exact Subtype.ext hf
  have hΦi := Finite.injective_iff_surjective.mpr hΦs
  have h1 := key ⟨f, hf⟩ z e he hz hzf hez
  have h2 := key ⟨f', hf'⟩ z' e he hz' hz'f hez'
  have h3 := hΦi (a₁ := ⟨τ ⟨f, hf⟩, _, rfl⟩) (a₂ := ⟨τ ⟨f', hf'⟩, _, rfl⟩)
    (Subtype.ext (by rw [hΦ, hΦ]; exact Subtype.ext (h1.trans h2.symm)))
  exact congrArg Subtype.val (congrArg Subtype.val h3)

/-- **No minimal left ideal of a local `R f` is moved by `J`** (needs `J` nil). -/
theorem false_of_mul_ne_zero (hnil : ∀ b ∈ Ring.jacobson R, IsNilpotent b) {f z a : R}
    (hf : IsLocalIdempotent f) (hz : IsMinElt z) (hzf : z * f = z) (ha : a ∈ Ring.jacobson R)
    (hza : z * a ≠ 0) : False := by
  set a₁ := f * a with ha₁
  have ha₁J : a₁ ∈ Ring.jacobson R := Ideal.mul_mem_left _ _ ha
  have hza₁ : z * a₁ = z * a := by rw [ha₁, ← mul_assoc, hzf]
  have hfa₁ : f * a₁ = a₁ := by rw [ha₁, ← mul_assoc, hf.isIdempotentElem.eq]
  rw [← hza₁] at hza
  -- CS closure `R g` of `R a₁` and a local retract `R f'` of it
  obtain ⟨D, ⟨D', hD⟩, haD⟩ := hcs (Ideal.span {a₁})
  obtain ⟨g, hg, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
  have hag : a₁ * g = a₁ :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mp (haD.1 (Ideal.mem_span_singleton_self a₁))
  have ha₁0 : a₁ ≠ 0 := fun h0 => hza (by rw [h0, mul_zero])
  have hg0 : g ≠ 0 := fun h0 => ha₁0 (by rw [← hag, h0, mul_zero])
  obtain ⟨f', c, d, hf', hfc, hcg, hgd, hdf, hcd⟩ := exists_local_retract hR hg hg0
  have hc0 : c ≠ 0 := fun h0 => hf'.ne_zero (by rw [← hcd, h0, zero_mul])
  have hle : Ideal.span {c} ≤ Ideal.span {g} := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hcg]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self g)
  have hne := haD.2 _ hle (fun h0 => hc0 (Ideal.span_singleton_eq_bot.mp h0))
  obtain ⟨y, ⟨hy1, hy2⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.mp hy1
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hy2
  -- `z a₁ ∈ R c`
  have hpf0 : p * f ≠ 0 := fun h0 => hy0 (by rw [← hfa₁, ← mul_assoc, h0, zero_mul])
  obtain ⟨s, hs⟩ := exists_mul_eq_of_isMinElt hcs hf hz hzf hpf0
    (by rw [mul_assoc, hf.isIdempotentElem.eq])
  have hzq : z * a₁ = s * q * c := by
    rw [← hs, mul_assoc s, mul_assoc p, hfa₁, mul_assoc, hq]
  -- `w := z a₁ d` is a minimal element of `R f'`
  set w := z * (a₁ * d) with hw
  have hwc : w * c = z * a₁ := by
    calc w * c = z * a₁ * d * c := by rw [hw]; simp only [mul_assoc]
      _ = s * q * (c * d) * c := by rw [hzq]; simp only [mul_assoc]
      _ = z * a₁ := by rw [hcd, mul_assoc (s * q), hfc, hzq]
  have hw0 : w ≠ 0 := fun h0 => hza (by rw [← hwc, h0, zero_mul])
  have hwm : IsMinElt w := hz.mul_right hw0
  have hwf : w * f' = w := by rw [hw, mul_assoc, mul_assoc, hdf]
  obtain ⟨e, he, hez⟩ := exists_local_mul_ne_zero hR hz.1
  have htyp := typ_eq_of_socle hR hcs hK hsoc he hf hf' hz hzf hwm hwf hez
    (mul_mul_ne_zero hz hez hw0)
  -- transport back along `R f' ≅ R f`
  obtain ⟨r, hr⟩ := exists_not_mem_of_typ_eq hf' hf htyp.symm
  obtain ⟨a₀, b₀, hfa₀, ha₀f, hfb₀, hb₀f, hab₀⟩ := exists_retract hf hf'.isIdempotentElem hr
  have hba₀ := mul_eq_of_retract hf' hfa₀ ha₀f hfb₀ hb₀f hab₀ hf.ne_zero
  set c₀ := a₁ * d * b₀ with hc₀
  have hc₀J : c₀ ∈ Ring.jacobson R := Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ha₁J)
  have hzc₀ : z * c₀ ≠ 0 := by
    intro h0
    apply hw0
    calc w = w * f' := hwf.symm
      _ = z * c₀ * a₀ := by rw [← hba₀, hw, hc₀]; simp only [mul_assoc]
      _ = 0 := by rw [h0, zero_mul]
  obtain ⟨t, ht⟩ := exists_mul_eq_of_isMinElt hcs hf (hz.mul_right hzc₀)
    (by rw [mul_assoc, hc₀, mul_assoc, hb₀f]) hz.1 hzf
  -- `x ↦ x c₀` is injective on the simple `R z`, so `z c₀ⁿ ≠ 0`
  have hpow : ∀ n : ℕ, ∃ u : R, z * c₀ ^ n = u * z ∧ u * z ≠ 0 := by
    intro n
    induction n with
    | zero => exact ⟨1, by rw [pow_zero, mul_one, one_mul], by rw [one_mul]; exact hz.1⟩
    | succ n ih =>
      obtain ⟨u, hu, hu0⟩ := ih
      refine ⟨u * t, by rw [pow_succ, ← mul_assoc, hu, mul_assoc, ← ht, mul_assoc], ?_⟩
      rw [mul_assoc, ht, ← mul_assoc]
      obtain ⟨v, hv⟩ := hz.2 u hu0
      intro h0
      apply hzc₀
      rw [← hv, mul_assoc, h0, mul_zero]
  obtain ⟨N, hN⟩ := hnil c₀ hc₀J
  obtain ⟨u, hu, hu0⟩ := hpow N
  exact hu0 (by rw [← hu, hN, mul_zero])

omit hK hsoc in
/-- Reduction to a minimal element inside a local `R f` (via the CS closure of `R k`). -/
theorem exists_local_of_mul_ne_zero {k j : R} (hk : IsMinElt k) (hj : j ∈ Ring.jacobson R)
    (hkj : k * j ≠ 0) : ∃ f z a : R, IsLocalIdempotent f ∧ IsMinElt z ∧ z * f = z ∧
      a ∈ Ring.jacobson R ∧ z * a ≠ 0 := by
  obtain ⟨D, ⟨D', hD⟩, hkD⟩ := hcs (Ideal.span {k})
  obtain ⟨h, hh, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
  have hkh : k * h = k :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self hh).mp (hkD.1 (Ideal.mem_span_singleton_self k))
  have hh0 : h ≠ 0 := fun h0 => hk.1 (by rw [← hkh, h0, mul_zero])
  obtain ⟨f, c, d, hf, hfc, hch, hhd, hdf, hcd⟩ := exists_local_retract hR hh hh0
  have hc0 : c ≠ 0 := fun h0 => hf.ne_zero (by rw [← hcd, h0, zero_mul])
  have hle : Ideal.span {c} ≤ Ideal.span {h} := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hch]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self h)
  have hne := hkD.2 _ hle (fun h0 => hc0 (Ideal.span_singleton_eq_bot.mp h0))
  obtain ⟨y, ⟨hy1, hy2⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.mp hy1
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hy2
  obtain ⟨u, hu⟩ := hk.2 p hy0
  have hkuq : k = u * q * c := by rw [← hu, ← hq, mul_assoc]
  have hkdc : k * d * c = k := by
    calc k * d * c = u * q * ((c * d) * c) := by rw [hkuq]; simp only [mul_assoc]
      _ = k := by rw [hcd, hfc, hkuq]
  have hz0 : k * d ≠ 0 := fun h0 => hk.1 (by rw [← hkdc, h0, zero_mul])
  refine ⟨f, k * d, c * j, hf, hk.mul_right hz0, by rw [mul_assoc, hdf],
    Ideal.mul_mem_left _ _ hj, ?_⟩
  rwa [← mul_assoc, hkdc]

end Kasch

/-- **`soc(_R R) · J = 0`** in a semiprimary, left CS, left Kasch ring. -/
theorem socle_mul_jacobson_of_kasch (h20 : P_20 R) (hcs : P_110.left R) (hK : P_81.left R)
    {x j : R} (hx : x ∈ Ring.socle R) (hj : j ∈ Ring.jacobson R) : x * j = 0 := by
  have : IsSemiprimaryRing R := h20
  have hR : IsSemiperfectRing R := IsSemiprimaryRing.isSemiperfectRing
  have hCS : IsCSRing R := fun N => by
    by_cases hN : N = ⊥
    · subst hN
      exact ⟨⊥, ⟨⊤, isCompl_bot_top⟩, bot_le, fun K hK hK0 => absurd (le_bot_iff.mp hK) hK0⟩
    · exact hcs N hN
  have hK' := fun m (hm : Ideal.IsMaximal m) =>
    KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch hK hm
  have hsoc := NY422.isEssential_socle (R := R)
  have hnil : ∀ b ∈ Ring.jacobson R, IsNilpotent b := fun b hb => by
    obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := R)
    refine ⟨n, ?_⟩
    have := Ideal.pow_mem_pow hb n
    rwa [hn, Ideal.zero_eq_bot, Submodule.mem_bot] at this
  have hle : Ring.socle R ≤ LinearMap.ker (LinearMap.toSpanSingleton R R j) :=
    TauCeti.socle_le fun p hp k hk => by
      have hat : IsAtom p := isSimpleModule_iff_isAtom.mp hp
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
      by_contra hkj
      have hk0 : k ≠ 0 := fun h0 => hkj (by rw [h0, zero_mul])
      obtain ⟨f, z, a, hf, hz, hzf, ha, hza⟩ :=
        exists_local_of_mul_ne_zero hR hCS (isMinElt_of_isAtom hat hk hk0) hj hkj
      exact false_of_mul_ne_zero hR hCS hK' hsoc hnil hf hz hzf ha hza
  have := hle hx
  rwa [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul] at this

/-- **T_100765, strengthened**: semiprimary ∧ left CS ∧ left Kasch ⟹ left continuous. -/
theorem P_92_left (h20 : P_20 R) (hcs : P_110.left R) (hK : P_81.left R) : P_92.left R := by
  have : IsSemiprimaryRing R := h20
  have hCS : IsCSRing R := fun N => by
    by_cases hN : N = ⊥
    · subst hN
      exact ⟨⊥, ⟨⊤, isCompl_bot_top⟩, bot_le, fun K hK hK0 => absurd (le_bot_iff.mp hK) hK0⟩
    · exact hcs N hN
  have hsr : IsSemiregularRing R :=
    isSemiregularRing_of_p50 (T_102 (T_106 (Or.inl (T_94 h20).1)))
  refine ⟨hCS, isC2Ring_of_isSemiregularRing hsr fun a ha K hK0 => ?_⟩
  have hsoc := NY422.isEssential_socle (R := R) K hK0
  intro hbot
  apply hsoc
  rw [eq_bot_iff] at hbot ⊢
  intro y ⟨hys, hyK⟩
  exact hbot ⟨mem_leftAnnihilator_singleton.mpr
    (socle_mul_jacobson_of_kasch h20 hcs hK hys ha), hyK⟩

end SemiprimaryCSKasch

/-- **T_100765** (matching `T_100765/LOG.yaml`, side codes `0 ∧ 2 ∧ 2 ⟹ 2`). -/
@[dart_ring_theorem]
theorem T_100765 {R : Type u} [Ring R] :
    P_20 R ∧ P_110.left R ∧ P_81.left R → P_92.left R := fun ⟨h20, hcs, hK⟩ =>
  SemiprimaryCSKasch.P_92_left h20 hcs hK

/-- **T_100765, mirror** (side codes `0 ∧ 3 ∧ 3 ⟹ 3`). -/
theorem T_100765_right {R : Type u} [Ring R] :
    P_20 R ∧ P_110.right R ∧ P_81.right R → P_92.right R := fun ⟨h20, hcs, hK⟩ =>
  T_100765 (R := Rᵐᵒᵖ) ⟨P_20.symmetric h20, hcs, hK⟩

end DartLean
