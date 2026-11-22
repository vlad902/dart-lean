module

public import DartLean.Slop.Divisibility.ChainRingBezout
public import DartLean.Slop.Socle.MinIdealSocle
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.RingProperties.P_92.Def
public import DartLean.Slop.RingProperties.P_108.Def

@[expose] public section

universe u



namespace DartLean

open IdealHomExtension

/-! # Injectivity-flavoured properties of chain rings

Three consequences of "the ideals are linearly ordered" that DART's uniserial rings
(`RING_000047`, `RING_000051`, `RING_000054`, …) keep needing.

* `isCSRing_of_chain` — a chain ring is **CS**.  The only direct summands of a chain ring are `⊥`
  and `⊤` (comparability collapses any complementary pair), and every nonzero ideal of a chain
  ring is essential (`isEssential_of_chain`), so every ideal is essential in a summand: `⊥` in
  `⊥`, everything else in `⊤`.

* `P_92_of_chain_of_nzd` — a chain ring in which **every non-zero-divisor is a unit** is
  *continuous* (`PROP_000092`).  This is DART's own reason for `RING_000047`: *"there are only
  trivial summands, and none of the proper principal ideals is isomorphic to them"* — an ideal
  isomorphic to `R` is `R · a` with `ann(a) = 0`, so `a` is a unit and the ideal is `⊤`.

* `P_108_of_chain_of_pInjective` — a **local** chain ring that is P-injective is **FI-injective**
  (`PROP_000108`).  Given `f : T →ₗ R` with `f(T)` finitely generated, Bézout makes `f(T) = (c)`
  with `c = f t₀`; P-injectivity turns `ann(t₀) ⊆ ann(c)` into `c = t₀ d`; and comparability plus
  locality show every `t ∈ T` is a multiple of `t₀` (otherwise `t₀ = t s` with `s` a non-unit
  forces `f t = 0`, hence `c = 0`), so `f` is multiplication by `d` throughout.  Note this is
  strictly weaker than self-injectivity: only *finitely generated* images are extended. -/

section CS

variable {R : Type u} [Ring R]

/-- In a chain ring the only direct summands of `R` are `⊥` and `⊤`. -/
theorem eq_bot_or_eq_top_of_isCompl_of_chain (hchain : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I)
    {D D' : Ideal R} (h : IsCompl D D') : D = ⊥ ∨ D = ⊤ := by
  rcases hchain D D' with hle | hle
  · exact Or.inl (le_bot_iff.mp (h.inf_eq_bot ▸ le_inf le_rfl hle))
  · refine Or.inr ?_
    have hD' : D' = ⊥ := le_bot_iff.mp (h.inf_eq_bot ▸ le_inf hle le_rfl)
    have := h.sup_eq_top
    rwa [hD', sup_bot_eq] at this

/-- **A chain ring is CS**: `⊥` is essential in the summand `⊥`, and every other ideal is
essential in the summand `⊤`. -/
theorem isCSRing_of_chain (hchain : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I) : IsCSRing R := by
  intro N
  rcases eq_or_ne N ⊥ with rfl | hN
  · exact ⟨⊥, ⟨⊤, isCompl_bot_top⟩, le_rfl, fun K hK hK0 ↦ absurd (le_bot_iff.mp hK) hK0⟩
  · exact ⟨⊤, ⟨⊥, isCompl_top_bot⟩, le_top,
      fun K _ hK0 ↦ isEssential_of_chain hchain hN K hK0⟩

/-- **A chain ring whose non-zero-divisors are all units is continuous** (`PROP_000092`). -/
theorem P_92_of_chain_of_nzd [Nontrivial R] (hchain : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I)
    (hnzd : ∀ a : R, (∀ r : R, r * a = 0 → r = 0) → IsUnit a) : P_92.left R := by
  refine ⟨isCSRing_of_chain hchain, ?_⟩
  rintro I D ⟨D', hD⟩ ⟨e⟩
  rcases eq_bot_or_eq_top_of_isCompl_of_chain hchain hD with rfl | rfl
  · have hI : I = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have h0 : e ⟨x, hx⟩ = e 0 := Subsingleton.elim _ _
      have := e.injective h0
      simpa [Submodule.mem_bot, Subtype.ext_iff] using congrArg Subtype.val this
    exact ⟨⊤, hI ▸ isCompl_bot_top⟩
  · set a : R := ((e.symm ⟨1, Submodule.mem_top⟩ : I) : R) with ha
    have haI : a ∈ I := (e.symm ⟨1, Submodule.mem_top⟩ : I).property
    have hann : ∀ r : R, r * a = 0 → r = 0 := by
      intro r hr
      have h1 : (r • e.symm ⟨1, Submodule.mem_top⟩ : I) = 0 := by
        refine Subtype.ext ?_
        simpa [smul_eq_mul, ← ha] using hr
      have h2 := congrArg e h1
      rw [map_smul, e.apply_symm_apply, map_zero] at h2
      have := congrArg Subtype.val h2
      simpa [smul_eq_mul] using this
    have hItop : I = ⊤ := Ideal.eq_top_of_isUnit_mem I haI (hnzd a hann)
    exact ⟨⊥, hItop ▸ isCompl_top_bot⟩

end CS

section FI

variable {R : Type u} [CommRing R] [IsLocalRing R] [PreValuationRing R]

/-- **A local chain ring that is P-injective is FI-injective** (`PROP_000108`). -/
theorem P_108_of_chain_of_pInjective (hpi : P_95.left R) : P_108.left R := by
  have := isBezout_of_preValuationRing (R := R)
  intro T f hfg
  obtain ⟨c, hc⟩ := (IsBezout.isPrincipal_of_FG (LinearMap.range f) hfg).principal
  have hrange : LinearMap.range f = Ideal.span ({c} : Set R) := hc
  rcases eq_or_ne c 0 with rfl | hc0
  · refine ⟨0, fun x hx ↦ ?_⟩
    have : f ⟨x, hx⟩ ∈ LinearMap.range f := ⟨_, rfl⟩
    rw [hrange, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at this
    simp [this]
  -- `c = f t₀` for some `t₀ ∈ T`
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : T, f t₀ = c := by
    have : c ∈ LinearMap.range f := by rw [hrange]; exact Ideal.subset_span rfl
    exact this
  -- P-injectivity: `ann(t₀) ⊆ ann(c)` gives `c = t₀ * d`
  have hannle : ∀ x : R, x * (t₀ : R) = 0 → x * c = 0 := by
    intro x hx
    have hxt : (x • t₀ : T) = 0 := Subtype.ext (by simpa [smul_eq_mul] using hx)
    have := congrArg f hxt
    rw [map_smul, ht₀, map_zero, smul_eq_mul] at this
    exact this
  obtain ⟨d, hd⟩ := (P_95_iff R).mp hpi (t₀ : R) c hannle
  refine ⟨LinearMap.toSpanSingleton R R d, fun x hx ↦ ?_⟩
  -- comparability: `t₀ * s = x` or `x * s = t₀`
  obtain ⟨s, hs | hs⟩ := PreValuationRing.cond (t₀ : R) x
  · have hxs : (⟨x, hx⟩ : T) = s • t₀ := Subtype.ext (by simpa [smul_eq_mul, mul_comm] using hs.symm)
    rw [hxs, map_smul, ht₀, hd, smul_eq_mul, LinearMap.toSpanSingleton_apply, smul_eq_mul, ← hs]
    ring
  · by_cases hu : IsUnit s
    · obtain ⟨S, rfl⟩ := hu
      have hxeq : x = (t₀ : R) * (↑S⁻¹ : R) := by
        rw [← hs]; simp [mul_assoc]
      have hxs : (⟨x, hx⟩ : T) = (↑S⁻¹ : R) • t₀ :=
        Subtype.ext (by simpa [smul_eq_mul, mul_comm] using hxeq)
      rw [hxs, map_smul, ht₀, hd, smul_eq_mul, LinearMap.toSpanSingleton_apply, smul_eq_mul, hxeq]
      ring
    · exfalso
      -- `f x ∈ (c)` and `c = s * f x`, so `(1 - e s) f x = 0` with `e s` a non-unit
      have hmem : f ⟨x, hx⟩ ∈ Ideal.span ({c} : Set R) := by rw [← hrange]; exact ⟨_, rfl⟩
      obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hmem
      have hcs : c = s * f ⟨x, hx⟩ := by
        have hxs : t₀ = s • (⟨x, hx⟩ : T) :=
          Subtype.ext (by simpa [smul_eq_mul, mul_comm] using hs.symm)
        rw [← ht₀, hxs, map_smul, smul_eq_mul]
      have hfx : (1 - e * s) * f ⟨x, hx⟩ = 0 := by
        rw [sub_mul, one_mul, mul_assoc, ← hcs, he]
        ring
      have hes : ¬ IsUnit (e * s) := fun h ↦ hu (isUnit_of_mul_isUnit_right h)
      have hunit : IsUnit (1 - e * s) :=
        IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (mem_nonunits_iff.mpr hes)
      have hf0 : f ⟨x, hx⟩ = 0 := by
        obtain ⟨U, hU⟩ := hunit
        have := congrArg (fun z : R ↦ (↑U⁻¹ : R) * z) hfx
        simpa [← hU, ← mul_assoc] using this
      rw [hf0, mul_zero] at hcs
      exact hc0 hcs

end FI

end DartLean
