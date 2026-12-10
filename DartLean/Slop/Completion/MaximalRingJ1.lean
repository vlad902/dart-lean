module

public import DartLean.Slop.Completion.MaximalRingPunctured
public import DartLean.Slop.Completion.AlmostMaximalDomain
public import DartLean.Slop.RingTheorems.T_100948
public import DartLean.Slop.Excellence.UniversallyJapanese
public import DartLean.Slop.TauCetiBridge.Catenary
public import DartLean.Slop.RingProperties.P_131.Def

@[expose] public section

universe u

namespace DartLean

/-! # Finite-dimensional linearly compact rings are J-1

`MaximalRing.isOpen_regularLocus`: a commutative linearly compact ring (discrete
topology) of finite Krull dimension has open regular locus.  `isOpen_regularLocus_of_catenary`
derives the catenary case (`T_101937`): a catenary linearly compact ring has finitely many minimal
and maximal primes, and catenarity bounds the chains between each such pair.

**Local domains** (`isOpen_regularLocus_of_isDomain`, induction on the dimension).
* `R` Noetherian: complete, hence excellent (`T_100948`), hence J-2 and J-1.
* Some nonzero nonunit `x` has `L = ⋂ₙ xⁿR ≠ 0`: `R[1/x] ≅ d·R[1/x] ⊆ R`
  (`0 ≠ d ∈ L`) is a linearly compact local domain of smaller dimension.  Every prime
  containing `x` is singular: `L = xL`, so a Noetherian `R_P` with `x ∈ P` has `L_P = 0` by
  Nakayama.  Hence
  `Reg(R)` is the image of `Reg(R[1/x])` under the open embedding `Spec R[1/x] → Spec R`.
* Otherwise `L_x = 0` for all nonzero nonunits, and `finite_primeSpectrum` leaves a finite
  spectrum, where the regular locus is open.

**Reduction to local domains.**  For a regular prime `p` let `p₁` be the unique minimal prime
below it.  `p₁` vanishes at `p`; the support of the ideal `p₁` is closed
(`exists_mem_supp_subset`: in finite dimension the minimal points of the support are finitely
many over each element annihilator and can be separated by one element via linear compactness),
so `p₁` vanishes on a basic open `D(f)` around `p`, which can also be chosen to avoid the other
minimal primes.  On `D(f)` the local rings of `R` are those of the linearly compact domain
`R ⧸ p₁`, which is J-1 by the domain case.

Linear compactness background: D. Zelinsky, *Linearly compact modules and
rings*, Amer. J. Math. 75 (1953) 79–90.
-/

namespace MaximalRing

open IsLocalRing

variable {R : Type u} [CommRing R]

/-- `R` has Krull dimension at most `n`: every chain of primes has length at most `n`. -/
def DimLE (R : Type u) [CommRing R] (n : ℕ) : Prop :=
  ∀ s : LTSeries (PrimeSpectrum R), s.length ≤ n

/-! ### The intersection `⋂ₙ xⁿR` -/

/-- If `0 ≠ d ∈ ⋂ₙ xⁿR` in a domain, multiplication by `d` embeds `R[1/x]` into `R`, so
`R[1/x]` is linearly compact. -/
theorem isLinearlyCompact_away [IsDomain R] (hlc : IsLinearlyCompact R R) {d x : R}
    (hd : d ≠ 0) (hx : x ≠ 0) (h : d ∈ powInf x) :
    IsLinearlyCompact (Localization.Away x) (Localization.Away x) := by
  let S := Localization.Away x
  let f : R →ₗ[R] S := Algebra.linearMap R S
  have hf : Function.Injective f := IsLocalization.injective S (M := Submonoid.powers x) (by
    rintro y ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hx))
  let : IsDomain S := IsLocalization.isDomain_localization (M := Submonoid.powers x)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hx)
  let g : S →ₗ[R] S := (LinearMap.mulLeft S (f d)).restrictScalars R
  have hg : Function.Injective g := mul_right_injective₀ (show f d ≠ 0 from
    fun he => hd (hf (he.trans (map_zero f).symm)))
  have hrange (s : S) : g s ∈ LinearMap.range f := by
    obtain ⟨⟨r, c⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers x) s
    obtain ⟨n, hn⟩ := c.property
    change x ^ n = (c : R) at hn
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (mem_powInf.mp h n)
    refine ⟨q * r, ?_⟩
    change algebraMap R S (q * r) = algebraMap R S d * IsLocalization.mk' S r c
    rw [← hq]
    simp only [map_mul]
    rw [hn, mul_assoc, IsLocalization.mk'_spec']
  let k : S →ₗ[R] R := (LinearEquiv.ofInjective f hf).symm.toLinearMap.comp
    (g.codRestrict (LinearMap.range f) hrange)
  have hk : Function.Injective k := (LinearEquiv.ofInjective f hf).symm.injective.comp
    (fun _ _ he => hg (congrArg Subtype.val he))
  exact ((hlc.of_le (LinearMap.range k)).of_surjective
    (LinearEquiv.ofInjective k hk).symm.toLinearMap
    (LinearEquiv.ofInjective k hk).symm.surjective).of_restrictScalars

/-- `L x ≤ x · L x` in a domain. -/
theorem powInf_le_mul [IsDomain R] {x : R} (hx : x ≠ 0) :
    powInf x ≤ Ideal.span {x} * powInf x := by
  intro d hd
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (by simpa using mem_powInf.mp hd 1)
  have hrL : r ∈ powInf x := mem_powInf.mpr fun n => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (mem_powInf.mp hd (n + 1))
    refine Ideal.mem_span_singleton'.mpr ⟨c, mul_right_cancel₀ hx ?_⟩
    rw [hr, ← hc, pow_succ]; ring
  rw [← hr, mul_comm r x]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) hrL

/-- If `⋂ₙ xⁿR ≠ 0` then every prime containing `x` is singular. -/
theorem notMem_regularLocus [IsDomain R] {x : R} (hx : x ≠ 0) (hL : powInf x ≠ ⊥)
    (p : PrimeSpectrum R) (hxp : x ∈ p.asIdeal) : p ∉ regularLocus R := by
  intro hreg
  let A := Localization.AtPrime p.asIdeal
  have : IsRegularLocalRing A := hreg
  let f := algebraMap R A
  have hinj : Function.Injective f :=
    IsLocalization.injective A p.asIdeal.primeCompl_le_nonZeroDivisors
  let Lp : Ideal A := (powInf x).map f
  have hfg : Lp.FG := IsNoetherian.noetherian Lp
  have hle : Lp ≤ maximalIdeal A • Lp := by
    change Lp ≤ maximalIdeal A * Lp
    calc Lp ≤ (Ideal.span {x} * powInf x).map f := Ideal.map_mono (powInf_le_mul hx)
      _ = (Ideal.span {x}).map f * Lp := Ideal.map_mul _ _ _
      _ ≤ maximalIdeal A * Lp := Ideal.mul_mono_left (by
        rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A p.asIdeal x).mpr hxp)
  have hbot : Lp = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson _ _ hfg hle
    (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal])
  apply hL
  rw [eq_bot_iff]
  intro d hd
  have : f d = 0 := by
    have := Ideal.mem_map_of_mem f hd
    change f d ∈ Lp at this
    rwa [hbot, Ideal.mem_bot] at this
  exact (Ideal.mem_bot).mpr (hinj (this.trans (map_zero f).symm))

/-- If `⋂ₙ xⁿR ≠ 0` and `R[1/x]` is J-1, so is `R`. -/
theorem isOpen_regularLocus_of_away [IsDomain R] {x : R} (hx : x ≠ 0) (hL : powInf x ≠ ⊥)
    (hB : IsOpen (regularLocus (Localization.Away x))) : IsOpen (regularLocus R) := by
  let B := Localization.Away x
  let φ := PrimeSpectrum.comap (algebraMap R B)
  have hemb := PrimeSpectrum.localization_away_isOpenEmbedding B x
  have hpre : φ ⁻¹' regularLocus R = regularLocus B := by
    have := Submonoid.preimage_comap_regularLocus (R := R) (S := B) (Submonoid.powers x)
    rw [← regularLocus_eq_tauCeti, ← regularLocus_eq_tauCeti] at this
    exact this
  have heq : regularLocus R = φ '' regularLocus B := by
    rw [← hpre, Set.image_preimage_eq_inter_range, PrimeSpectrum.localization_away_comap_range B x]
    ext p
    simp only [Set.mem_inter_iff, iff_self_and]
    intro hp hxp
    exact notMem_regularLocus hx hL p hxp hp
  rw [heq]
  exact hemb.isOpenMap _ hB

/-- Localizing a local ring at a nonunit lowers the dimension bound. -/
theorem dimLE_away [IsLocalRing R] {x : R} (hx : x ∈ maximalIdeal R) {n : ℕ}
    (h : DimLE R (n + 1)) : DimLE (Localization.Away x) n := by
  intro s
  let B := Localization.Away x
  let φ := PrimeSpectrum.comap (algebraMap R B)
  have hinj : Function.Injective φ := PrimeSpectrum.localization_comap_injective B
    (Submonoid.powers x)
  have hmono : StrictMono φ := by
    refine Monotone.strictMono_of_injective (fun p q hpq => ?_) hinj
    exact Ideal.comap_mono (f := algebraMap R B) hpq
  let s' := s.map φ hmono
  have hlast : s'.last < IsLocalRing.closedPoint R := by
    refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal (s'.last.isPrime.ne_top)) fun he => ?_
    have hxl : x ∈ s'.last.asIdeal := by
      rw [he]; exact hx
    have h2 : s'.last ∈ (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum R)) := by
      rw [← PrimeSpectrum.localization_away_comap_range B x]
      exact ⟨s.last, rfl⟩
    exact (PrimeSpectrum.mem_basicOpen _ _).mp h2 hxl
  have := h (s'.snoc _ hlast)
  have hl : (s'.snoc _ hlast).length = s.length + 1 := rfl
  omega

/-! ### Local domains -/

/-- A Noetherian linearly compact ring is J-1 (complete ⟹ excellent, `T_100948`). -/
theorem isOpen_regularLocus_of_isNoetherianRing (hlc : IsLinearlyCompact R R)
    [IsNoetherianRing R] : IsOpen (regularLocus R) := by
  have h := T_100948 (R := R) ⟨⟨inferInstance, hlc⟩, (inferInstance : IsNoetherianRing R)⟩
  obtain ⟨_, ⟨_, hJ2⟩, _⟩ := h
  exact hJ2.isOpen_regularLocus

/-- A linearly compact domain of dimension at most `n` is J-1. -/
theorem isOpen_regularLocus_of_isDomain (n : ℕ) :
    ∀ (R : Type u) [CommRing R] [IsDomain R], IsLinearlyCompact R R → DimLE R n →
      IsOpen (regularLocus R) := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro R _ _ hlc hdim
  have : IsLocalRing R := isLocalRing_of_isLinearlyCompact hlc
  by_cases hN : IsNoetherianRing R
  · exact isOpen_regularLocus_of_isNoetherianRing hlc
  by_cases hL : ∀ x : R, x ≠ 0 → ¬ IsUnit x → powInf x = ⊥
  · have := finite_primeSpectrum hlc hL hN
    exact isOpen_regularLocus_of_finite
  push Not at hL
  obtain ⟨x, hx0, hxu, hLx⟩ := hL
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLx
  have hxm : x ∈ maximalIdeal R := hxu
  -- the dimension is positive
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun hn => ?_
    have hlt : (⊥ : PrimeSpectrum R) < IsLocalRing.closedPoint R := by
      refine lt_of_le_of_ne bot_le fun he => hx0 ?_
      have : x ∈ (IsLocalRing.closedPoint R).asIdeal := hxm
      rw [← he] at this
      simpa using this
    let t : LTSeries (PrimeSpectrum R) := (RelSeries.singleton _ ⊥).snoc _ hlt
    have := hdim t
    have hl : t.length = 1 := rfl
    omega
  let B := Localization.Away x
  have : IsDomain B := IsLocalization.isDomain_localization (M := Submonoid.powers x)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hx0)
  have hB := IH k (Nat.lt_succ_self k) B (isLinearlyCompact_away hlc hd0 hx0 hd)
    (dimLE_away hxm hdim)
  exact isOpen_regularLocus_of_away hx0 hLx hB

end MaximalRing

end DartLean
