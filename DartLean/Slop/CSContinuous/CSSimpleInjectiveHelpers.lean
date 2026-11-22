module

public import DartLean.Slop.Injectivity.SimpleInjectiveRules
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.Completion.LinearCompactSubdirect
public import DartLean.Slop.Completion.LinearCompactExtension
public import DartLean.Slop.Completion.AlmostMaximalDomain
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import MathlibPRs.PR33380.RingTheory.Gorenstein.CohenMacaulay

@[expose] public section

universe u

namespace DartLean

namespace CSSimpleInjective

open IsLocalRing CategoryTheory

/-! # Commutative CS rings whose uniform factors are self-injective are simple-injective

Shared infrastructure for `T_100726` (commutative ∧ Noetherian ∧ CS ⟹ simple-injective)
and `T_100727` (commutative ∧ almost maximal ∧ CS ⟹ simple-injective).

* `P_107_left_of_quotient_injective` — the reduction.  Let `f : T → R` have simple image `R s`.
  CS puts `R s` essentially inside a summand `D`, `R = D ⊕ D'`.  Then `A = R ⧸ D'` (`≅ D`) has the
  *monolith* `s̄`: every nonzero element has a multiple equal to `s̄`.  If `A` is self-injective,
  `f` descends to a map `π(T) → A`, which is multiplication by some `c̄`; then
  `f(x) = x · (d c)` where `1 = d + d'` is the idempotent splitting.
* `injective_of_isNoetherianRing_of_monolith` — a commutative Noetherian ring with a monolith
  `h` is Artinian local (`ann h` is the only prime: every minimal prime is associated, and an
  associated prime `ann y` equals `ann (t y) = ann h`) with `⊥` irreducible, hence self-injective
  (`injective_of_isPrincipal`, `Ideal.bot_isIrreducible_iff_isPrincipal` from Mathlib PR 33380:
  a zero-dimensional Gorenstein ring is one whose socle is simple).
* `P_178_of_monolith` — a monolith makes the ring subdirectly irreducible, so a linearly compact
  quotient `A` is self-injective by `LinearCompactSubdirect.injective_of_P_170_of_P_178`
  (Xue LNM 1523, Prop 6.7, after Ánh).
-/

variable {R : Type u} [CommRing R]

/-- **The reduction.**  A commutative CS ring is simple-injective as soon as every quotient
`R ⧸ D'` with a monolith `h ≠ 0` (every nonzero element has a multiple equal to `h`) is
self-injective.  Only the quotients by complements of summands are actually used. -/
theorem P_107_left_of_quotient_injective (hCS : P_110.left R)
    (H : ∀ (D' : Ideal R) (h : R ⧸ D'), h ≠ 0 → (∀ y : R ⧸ D', y ≠ 0 → ∃ t, t * y = h) →
      Module.Injective (R ⧸ D') (R ⧸ D')) : P_107.left R := by
  classical
  rw [P_107_left_iff]
  intro T f hs
  have hK := SimpleInjectiveRules.isAtom_range hs
  obtain ⟨_, ⟨⟨t, htT⟩, rfl⟩, hk0⟩ := (Submodule.ne_bot_iff _).mp hK.1
  set s := f ⟨t, htT⟩ with hsdef
  have hKs : LinearMap.range f = Ideal.span {s} :=
    SimpleInjectiveRules.eq_span_of_isAtom hK ⟨_, rfl⟩ hk0
  obtain ⟨D, ⟨D', hcompl⟩, hKD, hess⟩ := hCS (LinearMap.range f) hK.1
  -- the splitting `1 = d + d'`
  obtain ⟨d, hd, d', hd', hdd⟩ := Submodule.mem_sup.mp
    (hcompl.sup_eq_top ▸ (Submodule.mem_top : (1 : R) ∈ (⊤ : Ideal R)))
  have hinf : ∀ x, x ∈ D → x ∈ D' → x = 0 := fun x h1 h2 => by
    have : x ∈ D ⊓ D' := ⟨h1, h2⟩
    rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at this
  have hDd : ∀ x ∈ D, x = x * d := fun x hx => by
    have h0 : x * d' = 0 := hinf _ (D.mul_mem_right d' hx) (D'.mul_mem_left x hd')
    calc x = x * (d + d') := by rw [hdd, mul_one]
      _ = x * d := by rw [mul_add, h0, add_zero]
  have hD'd : ∀ y ∈ D', y * d = 0 := fun y hy =>
    hinf _ (D.mul_mem_left y hd) (D'.mul_mem_right d hy)
  have hrange : ∀ x (hx : x ∈ T), f ⟨x, hx⟩ ∈ D := fun x hx => hKD ⟨_, rfl⟩
  have hsD : s ∈ D := hrange t htT
  set π := Ideal.Quotient.mk D'
  have hs0 : π s ≠ 0 := fun h0 => hk0 (hinf s hsD (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  -- `π s` is a monolith of `R ⧸ D'`
  have hmono : ∀ y : R ⧸ D', y ≠ 0 → ∃ c, c * y = π s := by
    intro y hy
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hyd : y * d ≠ 0 := fun h0 => hy (Ideal.Quotient.eq_zero_iff_mem.mpr (by
      have : y = y * d' := by
        calc y = y * (d + d') := by rw [hdd, mul_one]
          _ = y * d' := by rw [mul_add, h0, zero_add]
      rw [this]; exact D'.mul_mem_left y hd'))
    have hle : Ideal.span {y * d} ≤ D :=
      (Ideal.span_singleton_le_iff_mem D).mpr (D.mul_mem_left y hd)
    have hne : Ideal.span {y * d} ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    have hmeet := hess _ hle hne
    have hsub : LinearMap.range f ≤ Ideal.span {y * d} := by
      rcases hK.le_iff.mp (inf_le_left : LinearMap.range f ⊓ Ideal.span {y * d} ≤ _) with h | h
      · exact absurd h hmeet
      · exact h ▸ inf_le_right
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
      (hsub (⟨⟨t, htT⟩, rfl⟩ : s ∈ LinearMap.range f))
    refine ⟨π (c * d), ?_⟩
    rw [← map_mul, ← hc]
    congr 1; ring
  have hinj := H D' (π s) hs0 hmono
  -- descend `f` to the ideal `π(T)` of `R ⧸ D'`
  have hwd : ∀ x x' (hx : x ∈ T) (hx' : x' ∈ T), π x = π x' → π (f ⟨x, hx⟩) = π (f ⟨x', hx'⟩) := by
    intro x x' hx hx' hxx
    have hmem : x - x' ∈ D' := Ideal.Quotient.eq.mp hxx
    have hT : x - x' ∈ T := T.sub_mem hx hx'
    have h0 : f ⟨x - x', hT⟩ = 0 := by
      have e1 : f ⟨x - x', hT⟩ = f ⟨x - x', hT⟩ * d := hDd _ (hrange _ hT)
      have e2 : f ⟨x - x', hT⟩ * d = f ⟨d * (x - x'), T.mul_mem_left d hT⟩ := by
        rw [mul_comm]; exact (f.map_smul d ⟨x - x', hT⟩).symm
      have hz : (⟨d * (x - x'), T.mul_mem_left d hT⟩ : T) = 0 :=
        Subtype.ext (show d * (x - x') = 0 by rw [mul_comm]; exact hD'd _ hmem)
      rw [e1, e2, hz, map_zero]
    have : f ⟨x, hx⟩ = f ⟨x', hx'⟩ + f ⟨x - x', hT⟩ := by
      rw [← map_add]; congr 1; ext; simp
    rw [this, h0, add_zero]
  set J : Ideal (R ⧸ D') := T.map π
  have hpre : ∀ z : J, ∃ x, ∃ hx : x ∈ T, π x = z := fun z => by
    obtain ⟨x, hx, hxz⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp z.property
    exact ⟨x, hx, hxz⟩
  choose pre hpreT hpreEq using hpre
  let g : J →ₗ[R ⧸ D'] R ⧸ D' :=
    { toFun := fun z => π (f ⟨pre z, hpreT z⟩)
      map_add' := fun z w => by
        rw [← map_add, ← map_add]
        refine hwd _ _ _ (T.add_mem (hpreT z) (hpreT w)) ?_ |>.trans ?_
        · rw [map_add, hpreEq, hpreEq, hpreEq]; rfl
        · rfl
      map_smul' := fun a z => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        have hrT : r * pre z ∈ T := T.mul_mem_left r (hpreT z)
        refine (hwd _ _ _ hrT ?_).trans ?_
        · rw [map_mul, hpreEq, hpreEq]; rfl
        · have : f ⟨r * pre z, hrT⟩ = r * f ⟨pre z, hpreT z⟩ :=
            f.map_smul r ⟨pre z, hpreT z⟩
          rw [this, map_mul]; rfl }
  obtain ⟨G, hG⟩ := (Module.Baer.of_injective hinj) J g
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (G 1)
  refine ⟨d * c, fun x hx => ?_⟩
  have hxJ : π x ∈ J := Ideal.mem_map_of_mem π hx
  have h1 : π (f ⟨x, hx⟩) = π (x * c) := by
    have e := hG (π x) hxJ
    have e2 : g ⟨π x, hxJ⟩ = π (f ⟨x, hx⟩) :=
      hwd _ _ _ _ (hpreEq ⟨π x, hxJ⟩)
    rw [← e2, ← e]
    conv_lhs => rw [← mul_one (π x), ← smul_eq_mul, G.map_smul, smul_eq_mul]
    change π x * G 1 = π (x * c)
    rw [← hc, map_mul]
  have hdiff : f ⟨x, hx⟩ - x * c ∈ D' := Ideal.Quotient.eq.mp h1
  have := hD'd _ hdiff
  calc f ⟨x, hx⟩ = f ⟨x, hx⟩ * d := hDd _ (hrange x hx)
    _ = x * (d * c) := by linear_combination this

/-- **A commutative Noetherian ring with a monolith is self-injective** (it is Artinian local
Gorenstein). -/
theorem injective_of_isNoetherianRing_of_monolith [IsNoetherianRing R] {h : R} (hh : h ≠ 0)
    (hsi : ∀ y : R, y ≠ 0 → ∃ t, t * y = h) : Module.Injective R R := by
  set m : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R R h) with hmdef
  have hmem : ∀ x : R, x ∈ m ↔ x * h = 0 := fun x => by
    simp [hmdef, LinearMap.toSpanSingleton_apply]
  have hmax : m.IsMaximal := by
    refine Ideal.isMaximal_iff.mpr ⟨fun h1 => hh (by simpa using (hmem 1).mp h1),
      fun J x hmJ hx hxJ => ?_⟩
    have hxh : x * h ≠ 0 := fun h0 => hx ((hmem x).mpr h0)
    obtain ⟨t, ht⟩ := hsi _ hxh
    have h1 : t * x - 1 ∈ m := (hmem _).mpr (by linear_combination ht)
    have := J.sub_mem (J.mul_mem_left t hxJ) (hmJ h1)
    simpa using this
  have hprime : ∀ P : Ideal R, P.IsPrime → P = m := by
    intro P hP
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ P)
    have hQass : Q ∈ associatedPrimes R R := by
      apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
      rw [Module.annihilator_eq_bot.mpr inferInstance]
      exact hQ
    obtain ⟨hQp, y, hQy⟩ := isAssociatedPrime_iff.mp hQass
    have hQmem : ∀ r : R, r ∈ Q ↔ r * y = 0 := fun r => by
      rw [hQy, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
    have hy : y ≠ 0 := fun hy0 => hQp.ne_top (Ideal.eq_top_iff_one _ |>.mpr
      ((hQmem 1).mpr (by simp [hy0])))
    obtain ⟨t, ht⟩ := hsi y hy
    have htQ : t ∉ Q := fun htQ => hh (by rw [← ht]; exact (hQmem t).mp htQ)
    have hQm : Q = m := by
      ext r
      rw [hmem, ← ht, hQmem]
      constructor
      · intro hr; linear_combination t * hr
      · intro hr
        have : r * t ∈ Q := (hQmem _).mpr (by linear_combination hr)
        exact (hQmem r).mp ((hQp.mem_or_mem this).resolve_right htQ)
    exact (hmax.eq_of_le hP.ne_top (hQm ▸ hQP)).symm
  have : Ring.KrullDimLE 0 R := Ring.KrullDimLE.mk₀ fun I hI => hprime I hI ▸ hmax
  have : IsArtinianRing R := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have : IsLocalRing R := IsLocalRing.of_unique_max_ideal
    ⟨m, hmax, fun I hI => hprime I hI.isPrime⟩
  have hirr : (⊥ : Ideal R).isIrreducible := ⟨fun {J₁ J₂} hJ => by
    by_contra hne
    push Not at hne
    have hin : ∀ J : Ideal R, J ≠ ⊥ → h ∈ J := fun J hJ0 => by
      obtain ⟨y, hyJ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
      obtain ⟨t, ht⟩ := hsi y hy0
      exact ht ▸ J.mul_mem_left t hyJ
    have : h ∈ J₁ ⊓ J₂ := ⟨hin _ hne.1, hin _ hne.2⟩
    rw [hJ, Submodule.mem_bot] at this
    exact hh this⟩
  have := injective_of_isPrincipal R (Ideal.bot_isIrreducible_iff_isPrincipal.mp hirr)
  exact Module.injective_module_of_injective_object R R

/-- A monolith makes a commutative ring subdirectly irreducible. -/
theorem P_178_of_monolith {h : R} (hh : h ≠ 0) (hsi : ∀ y : R, y ≠ 0 → ∃ t, t * y = h) :
    P_178 R := by
  refine ⟨(Ideal.span {h}).toTwoSided, fun hc => hh ?_, fun J hJ => ?_⟩
  · have : h ∈ (Ideal.span {h}).toTwoSided :=
      Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton_self h)
    rwa [hc, TwoSidedIdeal.mem_bot] at this
  · obtain ⟨y, hyJ, hy0⟩ : ∃ y ∈ J, y ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hJ (TwoSidedIdeal.ext fun x => ⟨fun hx => hne x hx, fun hx => by
        rw [TwoSidedIdeal.mem_bot] at hx; rw [hx]; exact J.zero_mem⟩)
    obtain ⟨t, ht⟩ := hsi y hy0
    have hhJ : h ∈ J := ht ▸ J.mul_mem_left t y hyJ
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp (Ideal.mem_toTwoSided.mp hx)
    exact J.mul_mem_left r h hhJ

/-- **T_100726 core**: a commutative Noetherian CS ring is simple-injective. -/
theorem P_107_left_of_isNoetherianRing (hN : IsNoetherianRing R) (hCS : P_110.left R) :
    P_107.left R :=
  P_107_left_of_quotient_injective hCS fun _ _ hh hsi =>
    injective_of_isNoetherianRing_of_monolith hh hsi

/-- **T_100727 core**: a commutative linearly compact CS ring is simple-injective. -/
theorem P_107_left_of_isLinearlyCompact (hlc : IsLinearlyCompact R R) (hCS : P_110.left R) :
    P_107.left R :=
  P_107_left_of_quotient_injective hCS fun D' _ hh hsi =>
    LinearCompactSubdirect.injective_of_P_170_of_P_178
      ((p170_left_iff_isLinearlyCompact _).mpr (hlc.quotient D')) (P_178_of_monolith hh hsi)

/-- An almost maximal ring with a nonzero socle is linearly compact (Zelinsky: the simple ideal
`R s` and `R ⧸ R s` are linearly compact). -/
theorem isLinearlyCompact_of_P_174 (h174 : ∀ I : Ideal R, I ≠ ⊥ → P_171 (R ⧸ I))
    {S : Ideal R} (hS : IsSimpleModule R S) : IsLinearlyCompact R R := by
  have hS0 : S ≠ ⊥ := (isSimpleModule_iff_isAtom.mp hS).1
  have hQ : IsLinearlyCompact R (R ⧸ S) := by
    obtain ⟨_, hlc⟩ := h174 S hS0
    exact isLinearlyCompact_of_surjective_algebraMap Ideal.Quotient.mk_surjective
      ((p170_left_iff_isLinearlyCompact _).mp hlc)
  have : IsArtinian R S := inferInstance
  exact IsLinearlyCompact.of_submodule_quotient isLinearlyCompact_of_isArtinian hQ

/-- **T_100727 core**: a commutative almost maximal CS ring is simple-injective. -/
theorem P_107_left_of_almostMaximal (h174 : ∀ I : Ideal R, I ≠ ⊥ → P_171 (R ⧸ I))
    (hCS : P_110.left R) : P_107.left R := by
  by_cases hsoc : Ring.socle R = ⊥
  · exact P_107_left_of_socle_eq_bot hsoc
  · obtain ⟨S, hS⟩ : ∃ S : Ideal R, IsSimpleModule R S := by
      by_contra hne
      push Not at hne
      exact hsoc (by rw [Ring.socle_def, sSup_eq_bot]; exact fun S hS => absurd hS (hne S))
    exact P_107_left_of_isLinearlyCompact (isLinearlyCompact_of_P_174 h174 hS) hCS

end CSSimpleInjective

end DartLean
