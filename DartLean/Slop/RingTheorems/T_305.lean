module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_18.Def
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.RingProperties.P_121.Def
public import DartLean.Slop.RingTheorems.T_184
public import DartLean.Slop.RingTheorems.T_241
public import DartLean.Slop.RingTheorems.T_306
public import MathlibPRs.PR32035.RingTheory.Gorenstein.Localization
public import MathlibPRs.PR33379.RingTheory.Gorenstein.CohenMacaulay

@[expose] public section

universe u

open CategoryTheory

namespace DartLean

namespace T_305

variable (R : Type u) [CommRing R]

/-- **A zero-dimensional (Artinian) local Gorenstein ring is self-injective.**

`IsGorensteinLocalRing` is finiteness of the self-injective dimension, and PR #33379's
`injectiveDimension_eq_ringKrullDim_of_isGorensteinLocalRing` — the Bass equality
`injdim R = depth R = dim R` for a Gorenstein local ring — pins that dimension to
`ringKrullDim R`, which is `0` for an Artinian ring. Injective dimension `0` is injectivity
(`injective_iff_hasInjectiveDimensionLT_one`). -/
theorem module_injective_of_isGorensteinRing [IsNoetherianRing R] [IsArtinianRing R]
    [IsLocalRing R] [IsGorensteinRing R] : Module.Injective R R := by
  have : IsGorensteinLocalRing R := IsGorensteinLocalRing.of_isLocalRing_of_isGorensteinRing R
  have hdim : ringKrullDim R = 0 :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mp
      (isArtinianRing_iff_krullDimLE_zero.mp ‹IsArtinianRing R›)
  have h : injectiveDimension (ModuleCat.of R R) = 0 := by
    rw [injectiveDimension_eq_ringKrullDim_of_isGorensteinLocalRing R, hdim]
  have hle : HasInjectiveDimensionLE (ModuleCat.of R R) 0 :=
    (injectiveDimension_le_iff _ 0).mp (by simp [h])
  have : Injective (ModuleCat.of R R) :=
    injective_iff_hasInjectiveDimensionLT_one.mpr hle
  exact Module.injective_module_of_injective_object R R

end T_305

variable {R : Type u} [Ring R]

/-- DART `LOG_000305` (`app = "ring"`, `active = true`, `variety = 1`, all side codes `0`):
*"ring is Frobenius AND ring is commutative AND ring is local `<==>` ring is π-regular AND ring is
Gorenstein AND ring is local."*

**Citation (checked).** `LOG_000305` cites `CITE_000067` → location "p 408" → `PUB_000001` =
Lam, *Lectures on Modules and Rings* (GTM 189). Page 408 (the opening of Chapter 6, "Frobenius
and Quasi-Frobenius Rings") says verbatim: *"commutative local Frobenius rings are precisely the
zero-dimensional local Gorenstein rings."* That is exactly this rule, DART's "π-regular"
conjunct rendering Lam's "zero-dimensional": for a commutative Noetherian ring, π-regular ⟺
Krull dimension `0` ⟺ Artinian (`T_241`), and the Noetherian hypothesis is already inside
`P_121`. Lam elaborates the same statement on p. 419 ("These are the zero-dimensional noetherian
local rings `(R, m)` for which the injective hull `E := E_R(R/m)` is free of rank 1").

**Forward direction** (`P_18 ∧ P_1 ∧ P_23 → P_46 ∧ P_121 ∧ P_23`). The Frobenius hypothesis contains
`P_19` (quasi-Frobenius), which gives `IsArtinianRing R` by Faith's theorem plus Hopkins–Levitzki
(`isArtinianRing_of_P_19`); `T_241` (`P_63.left ↔ P_46 ∧ P_64.left`) turns that into π-regularity, and
`T_306` (`LOG_000306`) supplies Gorenstein-ness. **Locality is not used in this direction**, so
what is actually proved is the stronger `P_18 R ∧ P_1 R → P_46 R ∧ P_121 R`. That is not a gap in
DART: `LOG_000306` already asserts the `P_121` half without locality, and `P_46` follows from
`LOG_000184` + `LOG_000077`-style QF theory + `LOG_000241` inside DART's own engine.

**Reverse direction** (`P_46 ∧ P_121 ∧ P_23 → P_18 ∧ P_1 ∧ P_23`). `P_121` supplies commutativity,
`IsNoetherianRing R` and `IsGorensteinRing R`; with π-regularity, `T_241` gives `IsArtinianRing R`.
Locality then upgrades `IsGorensteinRing R` to `IsGorensteinLocalRing R` (PR #32035's
`IsGorensteinLocalRing.of_isLocalRing_of_isGorensteinRing`), and the Bass equality
`injdim R = dim R = 0` makes `R` self-injective (`T_305.module_injective_of_isGorensteinRing`).
Together with Noetherian-ness that is `P_19`, and the socle isomorphism completing `P_18` is
`T_184` (`LOG_000184`, Lam Cor. (16.18): a commutative QF ring is Frobenius). -/
@[dart_ring_theorem]
theorem T_305 : P_18 R ∧ P_1 R ∧ P_23 R ↔ P_46 R ∧ P_121 R ∧ P_23 R := by
  constructor
  · rintro ⟨hfrob, hcomm, hloc⟩
    have hart : IsArtinianRing R := isArtinianRing_of_P_19 hfrob.1
    exact ⟨(T_241_mp hart).1, T_306 ⟨hfrob, hcomm⟩, hloc⟩
  · rintro ⟨hpi, ⟨hcomm, hnoeth, hG⟩, hloc⟩
    let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
    have _ : IsNoetherianRing R := hnoeth
    have _ : IsLocalRing R := hloc
    have _ : IsArtinianRing R := T_241_mpr ⟨hpi, hnoeth⟩
    have _ : IsGorensteinRing R := hG
    have hinj : Module.Injective R R := T_305.module_injective_of_isGorensteinRing R
    exact ⟨T_184 ⟨hcomm, hnoeth, hinj⟩, hcomm, hloc⟩

end DartLean
