module

public import DartLean.Slop.Injectivity.SimpleInjectiveGorenstein
public import DartLean.Slop.RingTheorems.T_100616
public import DartLean.Slop.RingTheorems.T_266
public import DartLean.Slop.RingTheorems.T_100015
public import DartLean.Slop.PI.PISurjective


@[expose] public section

universe u

namespace DartLean

namespace SimpleInjectiveCMPI

open IsLocalRing

/-! # Simple-injectivity from Cohen–Macaulay + simple socle

* `P_107_left_of_injective_localization` — a commutative Noetherian ring is simple-injective as
  soon as `R_𝔪` is self-injective for every maximal ideal `𝔪 = ann(s)` with `R s` simple (the
  descent of `SimpleInjectiveGorenstein.P_107_left_of_isGorensteinRing`, with the Gorenstein input
  replaced by this hypothesis).
* `injective_localization_of_simple_socle` — in a Noetherian Cohen–Macaulay ring with simple
  socle, such an `R_𝔪` is Artinian local with simple socle `R_𝔪 · s`, hence quasi-Frobenius
  (`T_266`), hence self-injective.
* `P_107_left_of_isCohenMacaulayRing` — a commutative Noetherian Cohen–Macaulay ring with simple
  socle is simple-injective.
-/

variable {R : Type u} [CommRing R]

/-- **Descent.**  If `R` is commutative Noetherian and `R_𝔪` is self-injective whenever
`𝔪 = ann(s)` for some `s` spanning a simple ideal, then `R` is simple-injective. -/
theorem P_107_left_of_injective_localization [IsNoetherianRing R]
    (hloc : ∀ (m : Ideal R) [m.IsMaximal] (s : R), s ≠ 0 → (∀ x : R, x * s = 0 ↔ x ∈ m) →
      IsSimpleModule R (Ideal.span {s}) →
      Module.Injective (Localization.AtPrime m) (Localization.AtPrime m)) :
    P_107.left R := by
  rw [P_107_left_iff]
  intro T f hs
  have hK := SimpleInjectiveRules.isAtom_range hs
  obtain ⟨_, ⟨⟨t, htT⟩, rfl⟩, hk0⟩ := (Submodule.ne_bot_iff _).mp hK.1
  set s := f ⟨t, htT⟩ with hsdef
  have hKs : LinearMap.range f = Ideal.span {s} :=
    SimpleInjectiveRules.eq_span_of_isAtom hK ⟨_, rfl⟩ hk0
  set m : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R R s) with hmdef
  have hmem : ∀ x : R, x ∈ m ↔ x * s = 0 := fun x => by
    simp [hmdef, LinearMap.toSpanSingleton_apply]
  have hsim : IsSimpleModule R (Ideal.span {s}) := hKs ▸ hs
  have hmax : m.IsMaximal := by
    have hr : LinearMap.range (LinearMap.toSpanSingleton R R s) = Ideal.span {s} :=
      (LinearMap.span_singleton_eq_range R R s).symm
    have : IsSimpleModule R (R ⧸ m) := by
      rw [← hr] at hsim
      exact IsSimpleModule.congr (LinearMap.quotKerEquivRange _)
    exact Ideal.isMaximal_def.mpr (isSimpleModule_iff_isCoatom.mp this)
  let A := Localization.AtPrime m
  have : Module.Injective A A := hloc m s hk0 (fun x => (hmem x).symm) hsim
  obtain ⟨G, hG⟩ := SimpleInjectiveGorenstein.baer_of_injective_localization m.primeCompl A T
    ((Algebra.linearMap R A).comp f)
  obtain ⟨⟨c, u⟩, hcu⟩ := IsLocalization.mk'_surjective m.primeCompl (G 1)
  simp only at hcu
  obtain ⟨v, hv, hvker⟩ := SimpleInjectiveGorenstein.exists_notMem_mul_eq_zero m
  have hkey : ∀ x (hx : x ∈ T), v * (u * f ⟨x, hx⟩ - x * c) = 0 := fun x hx => by
    refine hvker _ ?_
    have h1 : algebraMap R A (f ⟨x, hx⟩) = algebraMap R A x * G 1 := by
      have hGx := hG x hx
      rw [show (algebraMap R A) (f ⟨x, hx⟩) = G x from hGx.symm]
      conv_lhs => rw [← mul_one x, ← smul_eq_mul, G.map_smul]
      rw [Algebra.smul_def]
    rw [map_sub, map_mul, map_mul, h1, ← hcu, mul_left_comm, IsLocalization.mk'_spec',
      sub_self]
  have hvu : v * u ∉ m := fun h => (hmax.isPrime.mem_or_mem h).elim hv u.property
  obtain ⟨z, i, hi, hzi⟩ := hmax.exists_inv hvu
  refine ⟨z * v * c, fun x hx => ?_⟩
  have hfx : f ⟨x, hx⟩ ∈ Ideal.span {s} := hKs ▸ ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hfx
  have hi0 : i * f ⟨x, hx⟩ = 0 := by
    rw [← hr, mul_left_comm, (hmem i).mp hi, mul_zero]
  have h1 : f ⟨x, hx⟩ = z * (v * u) * f ⟨x, hx⟩ := by
    rw [← sub_eq_zero, ← one_sub_mul, ← hzi, add_sub_cancel_left, hi0]
  have h2 := hkey x hx
  calc f ⟨x, hx⟩ = z * (v * u) * f ⟨x, hx⟩ := h1
    _ = x * (z * v * c) := by linear_combination z * h2

/-- If `𝔪 = ann(s)` is maximal then `s` spans a simple ideal. -/
theorem isSimpleModule_span_of_ann {m : Ideal R} [hm : m.IsMaximal] {s : R}
    (ha : ∀ x : R, x * s = 0 ↔ x ∈ m) : IsSimpleModule R (Ideal.span {s}) := by
  have hker : LinearMap.ker (LinearMap.toSpanSingleton R R s) = m := by
    ext x; simp [LinearMap.toSpanSingleton_apply, ha]
  have hr : LinearMap.range (LinearMap.toSpanSingleton R R s) = Ideal.span {s} :=
    (LinearMap.span_singleton_eq_range R R s).symm
  have : IsSimpleModule R (R ⧸ m) := by
    rw [isSimpleModule_iff_isCoatom]; exact Ideal.isMaximal_def.mp hm
  rw [← hr]
  rw [← hker] at this
  exact IsSimpleModule.congr (LinearMap.quotKerEquivRange _).symm

/-- In a ring with simple socle, an element killed by a maximal ideal lies in the socle, and the
socle is spanned by any nonzero element of it. -/
theorem mem_span_of_maximal_mul_eq_zero (hS : IsSimpleModule R (Ring.socle R)) {m : Ideal R}
    [m.IsMaximal] {s : R} (hs0 : s ≠ 0) (hsim : IsSimpleModule R (Ideal.span {s})) {y : R}
    (hy : ∀ a ∈ m, a * y = 0) : y ∈ Ideal.span {s} := by
  have hsle : Ideal.span {s} ≤ Ring.socle R := TauCeti.le_socle hsim
  have hseq : Ideal.span {s} = Ring.socle R := by
    rcases (isSimpleModule_iff_isAtom.mp hS).le_iff.mp hsle with h | h
    · exact absurd (h ▸ Ideal.mem_span_singleton_self s : s ∈ (⊥ : Ideal R)) (by simpa using hs0)
    · exact h
  by_cases hy0 : y = 0
  · rw [hy0]; exact zero_mem _
  have hmy : ∀ x : R, x * y = 0 ↔ x ∈ m := by
    have hle : m ≤ LinearMap.ker (LinearMap.toSpanSingleton R R y) := fun a ha => by
      simp [LinearMap.toSpanSingleton_apply, hy a ha]
    have hne : LinearMap.ker (LinearMap.toSpanSingleton R R y) ≠ ⊤ := fun h => by
      have : (1 : R) ∈ LinearMap.ker (LinearMap.toSpanSingleton R R y) := h ▸ trivial
      simp [LinearMap.toSpanSingleton_apply, hy0] at this
    have heq := (‹m.IsMaximal›.eq_of_le hne hle).symm
    intro x
    rw [← SetLike.ext_iff.mp heq x]
    simp [LinearMap.toSpanSingleton_apply]
  rw [hseq]
  exact TauCeti.le_socle (isSimpleModule_span_of_ann hmy) (Ideal.mem_span_singleton_self y)

/-- **The local step.**  In a Noetherian Cohen–Macaulay ring with simple socle, if
`𝔪 = ann(s)` with `s ≠ 0` then `R_𝔪` is self-injective: `𝔪 R_𝔪` is associated, hence minimal
(Cohen–Macaulay), so `R_𝔪` is Artinian local; its socle is `R_𝔪 · s` (an element of `R_𝔪` killed by
`𝔪 R_𝔪` comes from an element of `R` killed by `𝔪`, which lies in `soc R = R s`); so `R_𝔪` is
quasi-Frobenius by `T_266`. -/
theorem injective_localization_of_simple_socle [IsNoetherianRing R] [IsCohenMacaulayRing R]
    (hS : IsSimpleModule R (Ring.socle R)) (m : Ideal R) [hm : m.IsMaximal] (s : R) (hs0 : s ≠ 0)
    (ha : ∀ x : R, x * s = 0 ↔ x ∈ m) (hsim : IsSimpleModule R (Ideal.span {s})) :
    Module.Injective (Localization.AtPrime m) (Localization.AtPrime m) := by
  set A := Localization.AtPrime m
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing m.primeCompl A inferInstance
  have : IsCohenMacaulayLocalRing A := (isCohenMacaulayRing_def R).mp inferInstance m hm.isPrime
  have hass := CMKasch.maximalIdeal_mem_associatedPrimes ha
  rw [associatedPrimes_self_eq_minimalPrimes] at hass
  have hdim0 : Ring.KrullDimLE 0 A := Ring.KrullDimLE.mk₀ fun I hI => by
    have hle : I ≤ maximalIdeal A := le_maximalIdeal hI.ne_top
    have : I = maximalIdeal A := le_antisymm hle (hass.2 ⟨hI, bot_le⟩ hle)
    rw [this]; infer_instance
  have hart : IsArtinianRing A := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  -- `s / 1 ≠ 0` and `𝔪_A` kills it
  set s' := algebraMap R A s
  have hs' : s' ≠ 0 := by
    intro h
    obtain ⟨⟨u, hu⟩, hus⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl A s).mp h
    exact hu ((ha u).mp hus)
  have hmaxA : ∀ x : A, x * s' = 0 ↔ x ∈ maximalIdeal A := by
    intro x
    obtain ⟨⟨y, w⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl x
    rw [IsLocalization.AtPrime.mk'_mem_maximal_iff A m, mul_comm,
      IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff]
    constructor
    · rintro ⟨u, hu⟩
      have hus : (u : R) * y ∈ m := (ha _).mp (by rw [← hu]; ring)
      exact ((hm.isPrime).mem_or_mem hus).resolve_left u.property
    · intro hy
      exact ⟨1, by rw [OneMemClass.coe_one, one_mul, mul_comm]; exact (ha y).mpr hy⟩
  have hsimA : IsSimpleModule A (Ideal.span {s'}) := isSimpleModule_span_of_ann hmaxA
  -- the socle of `A` is `A s'`
  obtain ⟨v, hv, hvker⟩ := SimpleInjectiveGorenstein.exists_notMem_mul_eq_zero m
  have hsocA : Ring.socle A = Ideal.span {s'} := by
    refine le_antisymm (fun x hx => ?_) (TauCeti.le_socle hsimA)
    obtain ⟨⟨y, w⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl x
    have hkill : ∀ a ∈ m, a * (v * y) = 0 := fun a ham => by
      have haA : algebraMap R A a ∈ Ring.jacobson A := by
        rw [← Ideal.jacobson_bot, jacobson_eq_maximalIdeal ⊥ bot_ne_top]
        rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff A m] at ham
        exact ham
      have h0 := jacobson_mul_socle_eq_zero haA hx
      have h1 : algebraMap R A (a * y) = 0 := by
        have : algebraMap R A (a * y) =
            algebraMap R A a * IsLocalization.mk' A y w * algebraMap R A (w : R) := by
          rw [mul_assoc, IsLocalization.mk'_spec, map_mul]
        rw [this, h0, zero_mul]
      have := hvker _ h1
      linear_combination this
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
      (mem_span_of_maximal_mul_eq_zero hS hs0 hsim hkill)
    have hvw : v * (w : R) ∈ m.primeCompl := fun h =>
      ((hm.isPrime).mem_or_mem h).elim hv w.property
    refine Ideal.mem_span_singleton'.mpr ⟨IsLocalization.mk' A r ⟨v * w, hvw⟩, ?_⟩
    rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq]
    congr 1
    simp only
    linear_combination (w : R) * hr
  have h98 : P_98.left A := by
    change IsSimpleModule A (Ring.socle A)
    rw [hsocA]; exact hsimA
  have h19 : P_19 A := T_266 ⟨Or.inl hart, (show IsMulCommutative A from inferInstance),
    (show IsLocalRing A from inferInstance), Or.inl h98⟩
  exact h19.2

/-- A commutative Noetherian Cohen–Macaulay ring with simple socle is
simple-injective. -/
theorem P_107_left_of_isCohenMacaulayRing [IsNoetherianRing R] [IsCohenMacaulayRing R]
    (hS : IsSimpleModule R (Ring.socle R)) : P_107.left R :=
  P_107_left_of_injective_localization fun m _ s hs0 ha hsim =>
    injective_localization_of_simple_socle hS m s hs0 ha hsim

section PI

/-! ### Semiprime PI rings are simple-injective (T_100903)

Let `f : T → R` have simple image `K`, let `ρ : R → End(K)` be the action and `S = ρ(R) ≅ R/ann K`.
`S` is left primitive (`K` is a faithful simple `S`-module) and PI, so simple Artinian by Kaplansky
(`Kaplansky.P_4_of_P_74_of_P_51`).  The right annihilator `H = {x | ann(K) x = 0}` of `ann K` is a
two-sided ideal containing `K`, and semiprimeness gives `H ∩ ann K = 0`.  As `ρ(H) ⊇ ρ(K) ≠ 0` is
a two-sided ideal of the simple ring `S`, some `u ∈ H` has `ρ u = 1`; then `f t = u f t = f(u t)`
with `u t ∈ H`, so `f` kills `T ∩ ann K`.  The left ideal `ρ(T)` of the semisimple ring `S` is
`ρ(T) ε` for an idempotent-like `ε = ρ t₀`, `t₀ ∈ T`; hence `f t = f (t t₀) = t f t₀`.
-/

variable {R : Type u} [Ring R]

open IdealHomExtension in
/-- **T_100903 core.**  A semiprime PI ring is left simple-injective. -/
theorem P_107_left_of_P_11_of_P_51 (h11 : P_11 R) (h51 : P_51 R) : P_107.left R := by
  rw [P_107_left_iff]
  intro T f hs
  set K := LinearMap.range f
  let ρ : R →+* AddMonoid.End K := Module.toAddMonoidEnd R K
  have hρ : ∀ (r : R) (k : K), ρ r k = r • k := fun _ _ => rfl
  have hρ0 : ∀ y : R, ρ y = 0 → ∀ k ∈ K, y * k = 0 := fun y hy k hk => by
    have := congrArg Subtype.val (DFunLike.congr_fun hy ⟨k, hk⟩)
    simpa [hρ] using this
  let S := ρ.range
  let σ : R →+* S := ρ.rangeRestrict
  have hσ : Function.Surjective σ := ρ.rangeRestrict_surjective
  have hσρ : ∀ y : R, σ y = 0 ↔ ρ y = 0 := fun y => by
    rw [← Subtype.val_inj]; rfl
  let _ : Module S K := Module.compHom K (S.subtype : S →+* AddMonoid.End K)
  have hsmul : ∀ (r : R) (k : K), σ r • k = r • k := fun _ _ => rfl
  -- `S` is left primitive and PI, hence simple Artinian
  have hsimS : IsSimpleModule S K := by
    have : RingHomSurjective σ := ⟨hσ⟩
    refine (LinearMap.isSimpleModule_iff_of_bijective (σ := σ) (N := K)
      { toFun := id
        map_add' := fun _ _ => rfl
        map_smul' := fun r k => (hsmul r k).symm } Function.bijective_id).mp hs
  have hfaith : FaithfulSMul S K := ⟨fun {a b} h => Subtype.ext (AddMonoidHom.ext fun k => h k)⟩
  have h74 : P_74.left S := ⟨K, inferInstance, inferInstance, hsimS, hfaith⟩
  obtain ⟨hsimple, hart⟩ := Kaplansky.P_4_of_P_74_of_P_51 h74
    (P51.P_51_of_surjective σ hσ h51)
  -- the right annihilator `H` of `ann K`
  let H : Set R := {x | ∀ y : R, ρ y = 0 → y * x = 0}
  have hKH : ∀ k ∈ K, k ∈ H := fun k hk y hy => hρ0 y hy k hk
  have hHr : ∀ x ∈ H, ∀ r : R, x * r ∈ H := fun x hx r y hy => by
    rw [← mul_assoc, hx y hy, zero_mul]
  have hHl : ∀ x ∈ H, ∀ r : R, r * x ∈ H := fun x hx r y hy => by
    rw [← mul_assoc]; exact hx _ (by rw [map_mul, hy, zero_mul])
  have hHP : ∀ x ∈ H, ρ x = 0 → x = 0 := fun x hx hx0 =>
    h11 x fun r => by rw [mul_assoc]; exact hHl x hx r x hx0
  -- `ρ(H)` is a nonzero two-sided ideal of `S`
  let J : TwoSidedIdeal S := TwoSidedIdeal.mk' (σ '' H)
    ⟨0, fun y _ => mul_zero y, map_zero σ⟩
    (by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a + b, fun y hy => by rw [mul_add, ha y hy, hb y hy, add_zero], map_add σ a b⟩)
    (by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨-a, fun y hy => by rw [mul_neg, ha y hy, neg_zero], map_neg σ a⟩)
    (by
      rintro x _ ⟨a, ha, rfl⟩
      obtain ⟨r, rfl⟩ := hσ x
      exact ⟨r * a, hHl a ha r, map_mul σ r a⟩)
    (by
      rintro _ y ⟨a, ha, rfl⟩
      obtain ⟨r, rfl⟩ := hσ y
      exact ⟨a * r, hHr a ha r, map_mul σ a r⟩)
  have hJ : J ≠ ⊥ := by
    obtain ⟨k, hk, hk0'⟩ := (Submodule.ne_bot_iff K).mp (isSimpleModule_iff_isAtom.mp hs).1
    obtain ⟨r, hr⟩ : ∃ r : R, k * r * k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hk0' (h11 k hc)
    intro hJ
    have hmem : σ k ∈ J := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr ⟨k, hKH k hk, rfl⟩
    rw [hJ, TwoSidedIdeal.mem_bot, hσρ] at hmem
    exact hr (by rw [mul_assoc]; exact hρ0 k hmem _ (K.smul_mem r hk))
  have hJtop : J = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top J).resolve_left hJ
  obtain ⟨u, huH, hu1⟩ : (1 : S) ∈ σ '' H := by
    have : (1 : S) ∈ J := hJtop ▸ trivial
    exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp this
  -- `f` kills `T ∩ ann K`
  have hkill : ∀ (t : R) (ht : t ∈ T), σ t = 0 → f ⟨t, ht⟩ = 0 := fun t ht ht0 => by
    have hu1' : ρ (u - 1) = 0 := by
      rw [← hσρ, map_sub, hu1, map_one, sub_self]
    have hfu : f ⟨t, ht⟩ = u * f ⟨t, ht⟩ := by
      have := hρ0 _ hu1' _ (LinearMap.mem_range_self f ⟨t, ht⟩)
      rw [sub_mul, one_mul, sub_eq_zero] at this
      exact this.symm
    have hut : u * t = 0 := hHP _ (hHr u huH t) (by
      rw [map_mul, (hσρ t).mp ht0, mul_zero])
    rw [hfu, ← smul_eq_mul, ← f.map_smul]
    have : (u • (⟨t, ht⟩ : T)) = 0 := Subtype.ext hut
    rw [this, map_zero]
  -- `σ(T)` is generated by `σ t₀`
  have : IsSemisimpleRing S := IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr hart
  let L : Ideal S :=
    { carrier := σ '' T
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, T.add_mem ha hb, map_add σ a b⟩
      zero_mem' := ⟨0, T.zero_mem, map_zero σ⟩
      smul_mem' := by
        rintro x _ ⟨a, ha, rfl⟩
        obtain ⟨r, rfl⟩ := hσ x
        exact ⟨r * a, T.smul_mem r ha, map_mul σ r a⟩ }
  obtain ⟨L', hLL'⟩ := exists_isCompl L
  obtain ⟨ε, hε, ε', hε', hεε⟩ := Submodule.mem_sup.mp (hLL'.sup_eq_top ▸ Submodule.mem_top :
    (1 : S) ∈ L ⊔ L')
  have hgen : ∀ x ∈ L, x = x * ε := fun x hx => by
    have h1 : x * ε' ∈ L' := L'.smul_mem x hε'
    have h2 : x * ε' ∈ L := by
      have : x * ε' = x - x * ε := by
        rw [eq_sub_iff_add_eq, ← mul_add, add_comm, hεε, mul_one]
      rw [this]; exact L.sub_mem hx (L.smul_mem x hε)
    have h3 : x * ε' = 0 := by
      have := hLL'.inf_eq_bot ▸ Submodule.mem_inf.mpr ⟨h2, h1⟩
      simpa using this
    calc x = x * (ε + ε') := by rw [hεε, mul_one]
      _ = x * ε := by rw [mul_add, h3, add_zero]
  obtain ⟨t₀, ht₀, rfl⟩ := hε
  refine ⟨f ⟨t₀, ht₀⟩, fun t ht => ?_⟩
  have htt : t * t₀ ∈ T := T.smul_mem t ht₀
  have hd : t - t * t₀ ∈ T := T.sub_mem ht htt
  have h0 := hkill _ hd (by rw [map_sub, map_mul, ← hgen _ ⟨t, ht, rfl⟩, sub_self])
  have hsplit : (⟨t, ht⟩ : T) = ⟨t - t * t₀, hd⟩ + t • ⟨t₀, ht₀⟩ :=
    Subtype.ext (by simp)
  rw [hsplit, map_add, h0, zero_add, f.map_smul, smul_eq_mul]

open MulOpposite in
/-- **T_100903 core, both sides.** -/
theorem P_107_left_and_right_of_P_11_of_P_51 (h11 : P_11 R) (h51 : P_51 R) :
    P_107.left R ∧ P_107.right R :=
  ⟨P_107_left_of_P_11_of_P_51 h11 h51,
    P_107_left_of_P_11_of_P_51 (R := Rᵐᵒᵖ) (P_11.symmetric h11) (P_51.symmetric h51)⟩

end PI

end SimpleInjectiveCMPI

end DartLean
