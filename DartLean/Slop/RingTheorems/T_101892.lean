module

public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_117.Def
public import DartLean.Slop.RingProperties.P_179.Elementwise
public import DartLean.Slop.Injectivity.SimpleInjectiveCMPI

@[expose] public section

universe u

namespace DartLean

/-! # `T_101892` — Cohen–Macaulay ∧ mininjective ⟹ simple-injective

**Proof.**  This is the argument of `SimpleInjectiveCMPI.P_107_left_of_isCohenMacaulayRing`, with "simple socle"
replaced by mininjectivity at the one place it is used.  Let `f : T → R` have simple image `R s`,
so `𝔪 = ann(s)` is maximal (`SimpleInjectiveCMPI.P_107_left_of_injective_localization` reduces to
showing `R_𝔪` self-injective).
1. `𝔪 R_𝔪 = ann(s/1)` is an associated prime of the Cohen–Macaulay local ring `R_𝔪`, hence minimal,
   so `R_𝔪` is Artinian local.
2. Its socle is `R_𝔪 · s/1`: an element `y/w` killed by `𝔪 R_𝔪` gives `v y` killed by `𝔪` for one
   `v ∉ 𝔪`.  Since `ann(s) = 𝔪 ⊆ ann(v y)` and `R s` is a minimal ideal, mininjectivity
   (`exists_eq_mul_of_P_179`) gives `v y ∈ R s`.  So `R_𝔪` has simple socle, hence is
   quasi-Frobenius (`T_266`), hence self-injective.
3. The descent of `SimpleInjectiveCMPI` then extends `f`.

Only "Noetherian, and every maximal associated prime is minimal" is used from Cohen–Macaulay.  CM
cannot be dropped: `k[x,y]/(x², xy)` is Noetherian and mininjective (`ann(x,y) = kx`, the other
maximal ideals have zero annihilator) but `y ↦ x` on `(x,y)` does not extend.  The converse
(simple-injective ⟹ mininjective) is `T_643`, so under Cohen–Macaulay the two are equivalent.
No published source is known; the proof is this project's own.  Since `R` is commutative the side
is immaterial; `T_101892_right` is the mirror.
-/

namespace CMMininjective

open IsLocalRing SimpleInjectiveCMPI

variable {R : Type u} [CommRing R]

/-- **Local step.**  In a Noetherian Cohen–Macaulay ring, if `𝔪 = ann(s)` with `s ≠ 0` and every
element killed by `𝔪` lies in `R s`, then `R_𝔪` is self-injective. -/
theorem injective_localization_of_ann_le [IsNoetherianRing R] [IsCohenMacaulayRing R]
    (m : Ideal R) [hm : m.IsMaximal] (s : R) (_hs0 : s ≠ 0)
    (ha : ∀ x : R, x * s = 0 ↔ x ∈ m)
    (hmem : ∀ y : R, (∀ a ∈ m, a * y = 0) → y ∈ Ideal.span {s}) :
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
  set s' := algebraMap R A s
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
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hmem _ hkill)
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

/-- **T_101892 core.**  A commutative Noetherian Cohen–Macaulay mininjective ring is
simple-injective. -/
theorem P_107_left_of_isCohenMacaulayRing_of_P_179 [IsNoetherianRing R] [IsCohenMacaulayRing R]
    (h179 : P_179.left R) : P_107.left R :=
  P_107_left_of_injective_localization fun m _ s hs0 ha hsim => by
    refine injective_localization_of_ann_le m s hs0 ha fun y hy => ?_
    obtain ⟨c, hc⟩ := exists_eq_mul_of_P_179 h179 s y (isSimpleModule_iff_isAtom.mp hsim)
      fun x hx => hy x ((ha x).mp hx)
    rw [hc]
    exact Ideal.mul_mem_right c _ (Ideal.mem_span_singleton_self s)

end CMMininjective

variable {R : Type u} [Ring R]

/-- **T_101892** (`0:117 ∧ 2:179 ⟹ 2:107`): *ring is Cohen-Macaulay AND ring is mininjective on
the left ===> ring is simple-injective on the left.* -/
@[dart_ring_theorem]
theorem T_101892 : P_117 R ∧ P_179.left R → P_107.left R := by
  rintro ⟨h117, h179⟩
  have hc : IsMulCommutative R := h117.1
  let _ : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨_, hrest⟩ := h117
  have : IsNoetherianRing R := hrest.1
  have : IsCohenMacaulayRing R := hrest.2
  exact CMMininjective.P_107_left_of_isCohenMacaulayRing_of_P_179 h179

/-- **T_101892, mirror** (`0:117 ∧ 3:179 ⟹ 3:107`). -/
theorem T_101892_right : P_117 R ∧ P_179.right R → P_107.right R := by
  rintro ⟨h117, h179⟩
  exact T_101892 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff R P_117).mp h117, h179⟩

end DartLean
