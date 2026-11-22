module

public import DartLean.Slop.Rings.R_104.Def
public import DartLean.Slop.RingProperties.P_106.Meta
public import DartLean.Slop.Dimension.PiValuationNotCatenary
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import DartLean.Slop.Products.PiIntegerRegularLocus
public import DartLean.Slop.Rings.R_104.PiBranchNotJapaneseQ
public import DartLean.Slop.Products.PiPowerSeriesDomainNotJ1
public import DartLean.Slop.RingProperties.P_142.Meta
public import DartLean.Slop.RingProperties.P_176.Meta
public import DartLean.Slop.RingTheorems.T_562
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.RingProperties.P_50.Meta
public import DartLean.Slop.RingTheorems.T_96
public import DartLean.Slop.RingTheorems.T_102
public import DartLean.Slop.Completion.CohenFiniteSubring
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Rings.R_104.UniformCoherence
public import DartLean.Slop.RingProperties.P_139.Def

@[expose] public section

/-! # `R_104`: ring-property facts

Proofs of `P_m` facts about `R_104` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_104 : P_1 R_104 := by
  dsimp [P_1, R_104]
  infer_instance

end

section

/-- The coordinate idempotents `Pi.single n 1` form an infinite family of nonzero orthogonal
idempotents, so an infinite product of nonzero rings is never orthogonally finite. -/
@[dart_ring_property]
theorem not_P_39_R_104 : ¬ P_39 R_104 := by
  dsimp [P_39]
  intro h
  exact h ⟨e_104, ⟨e_104_isIdempotentElem, fun _ _ hij ↦ e_104_orthogonal hij⟩, e_104_ne_zero⟩

end

section

/-- `RING_000104` is semiregular: it is a product of the local rings `ℚ[[X, Y]]`; local rings
are semiperfect (`T_96`), hence semiregular (`T_102`), and semiregularity is closed under
products (`MP_6_P_50`). -/
@[dart_ring_property]
theorem P_50_R_104 : P_50 R_104 :=
  MP_6_P_50 (ι := ℕ) (fun _ => MvPowerSeries (Fin 2) ℚ) fun _ =>
    T_102 (T_96 (show IsLocalRing (MvPowerSeries (Fin 2) ℚ) from inferInstance))

end

section

open R_104

/-! ### `RING_000104 = ∏_{i∈ℕ} ℚ[[X, Y]]` is coherent

This is **Soublin's Proposition 18** (J.-P. Soublin, *Anneaux et modules cohérents*, J. Algebra
**15** (1970), no. 4, 455–472, pp. 469–470), which is exactly DART's reason for this cell.

Coherence itself does *not* pass to infinite products — DART's own `RING_000208` is a product of
coherent rings that fails to be coherent — so the proof has to go through Soublin's stronger
*uniform* coherence, where the syzygy module of an `n`-element family is required to be generated
by at most `N(n)` elements with `N(n)` independent of the family.  The two halves live in
`DartLean.Slop.Rings.R_104.UniformCoherence`:

* the factor `S = ℚ[[X, Y]]` is uniformly coherent with `N(n) = n`, because it is a Noetherian
  local domain of global dimension `≤ 2`, so a syzygy module `ker(Sⁿ → S)` — being a *second*
  syzygy — is projective, hence free of rank `≤ n`;
* uniform coherence passes to arbitrary products by padding coordinate generating families with
  zeros.

The global dimension bound avoids the known Mathlib gap `ringKrullDim R⟦X⟧ = ringKrullDim R + 1`
(only `≤` is available): only the `≤` direction is needed here, and it is exactly what
`ringKrullDim_mvPowerSeries_le` supplies, since `ℚ[[X, Y]]` is regular local
(`MvPowerSeries.isRegularLocalRing_of_isRegularLocalRing`) and for a regular local ring the global
dimension *equals* the Krull dimension (`IsRegularLocalRing.globalDimension_eq_ringKrullDim`). -/

/-- `ℚ[[X, Y]]` has Krull dimension at most `2`. -/
theorem ringKrullDim_mvPowerSeries_fin_two_rat_le :
    ringKrullDim (MvPowerSeries (Fin 2) ℚ) ≤ 2 := by
  have h := ringKrullDim_mvPowerSeries_le ℚ 2
  rw [ringKrullDim_eq_zero_of_field ℚ] at h
  simpa using h

/-- **`ℚ[[X, Y]]` has global dimension at most `2`.**  It is regular local, and for a regular
local ring the global dimension is the Krull dimension. -/
theorem globalDimension_mvPowerSeries_fin_two_rat_le :
    globalDimension.{0} (MvPowerSeries (Fin 2) ℚ) ≤ 2 := by
  rw [IsRegularLocalRing.globalDimension_eq_ringKrullDim]
  exact ringKrullDim_mvPowerSeries_fin_two_rat_le

/-- DART records `RING_000104 × PROP_000087` as **has, on the left**: the countable product
`∏_{i∈ℕ} ℚ[[X, Y]]` is coherent.  Soublin, *Anneaux et modules cohérents*, Proposition 18. -/
@[dart_ring_property]
theorem P_87_left_R_104 : P_87.left R_104 := by
  have : IsDomain (MvPowerSeries (Fin 2) ℚ) := NoZeroDivisors.to_isDomain _
  dsimp [P_87, RingProperty.left, R_104]
  exact coherent_pi_of_globalDimension_le_two ℕ (MvPowerSeries (Fin 2) ℚ)
    globalDimension_mvPowerSeries_fin_two_rat_le

end

section

/-- `PROP_000106` (Ikeda–Nakayama) holds for `RING_000104 = ∏_{i∈ℕ} ℚ[[X, Y]]`.

DART's reason: "computation of annihilators in terms of coordinates" — i.e. `MP_6_P_106`, that an
arbitrary product of left IN rings is a left IN ring.  Each factor `ℚ[[X,Y]]` is a commutative
domain, hence an IN ring. -/
@[dart_ring_property]
theorem P_106_left_R_104 : P_106.left R_104 := by
  have : IsDomain (MvPowerSeries (Fin 2) ℚ) := NoZeroDivisors.to_isDomain _
  exact MP_6_P_106 (fun _ : ℕ => MvPowerSeries (Fin 2) ℚ) fun _ => P_106_of_isDomain _

end

section

namespace R_104

/-- `ℚ⟦X, Y⟧ ↠ ℚ⟦X⟧`, killing the second variable. -/
noncomputable def ψ : MvPowerSeries (Fin 2) ℚ →+* PowerSeries ℚ :=
  (PowerSeries.map (MvPowerSeries.constantCoeff (σ := Fin 1) (R := ℚ))).comp
    (MvPowerSeries.finSuccEquiv ℚ 1).toRingEquiv.toRingHom

theorem ψ_surjective : Function.Surjective ψ := by
  intro f
  refine ⟨(MvPowerSeries.finSuccEquiv ℚ 1).symm (PowerSeries.map MvPowerSeries.C f), ?_⟩
  ext n
  simp [ψ]

/-- `R_104 = ∏ ℚ⟦X, Y⟧ ↠ ∏ ℚ⟦X⟧`. -/
noncomputable def Φ : R_104 →+* (ℕ → PowerSeries ℚ) :=
  RingHom.pi fun i => ψ.comp (Pi.evalRingHom (fun _ : ℕ => MvPowerSeries (Fin 2) ℚ) i)

theorem Φ_surjective : Function.Surjective Φ := by
  intro y
  choose x hx using fun i => ψ_surjective (y i)
  exact ⟨x, funext hx⟩

end R_104

/-- **`RING_000104 = ∏_{i∈ℕ} ℚ[[X, Y]]` is not catenary** (`PROP_000131`).  `R_104` maps onto
`∏_ℕ ℚ⟦X⟧` (`Y ↦ 0`), a product of DVRs, whose spectrum has primes `Q_id < Q_1` (ultraproduct
valuation ring, convex subgroups of `*ℤ`) with no saturated chain between them
(`PiValCat.not_isCatenaryOrder`); this obstruction pulls back along the surjection
(`noCover_comap`), since `V(ker)` is up-closed. -/
@[dart_ring_property]
theorem not_P_131_R_104 : ¬ P_131 R_104 := by
  rintro ⟨_, hcat⟩
  change IsCatenaryOrder (PrimeSpectrum R_104) at hcat
  obtain ⟨p, q, hpq, h⟩ := PiValCat.not_isCatenaryOrder
    (A := fun _ : ℕ => PowerSeries ℚ) (π := fun _ => PowerSeries.X) (𝒰 := PiIntJ1.Uf) (h := id)
    (fun _ => PowerSeries.prime_X)
    (fun _ _ ha => FiniteMultiplicity.of_prime_left PowerSeries.prime_X ha)
    (fun _ a b => ValuationRing.dvd_total a b) PiIntJ1.tail_mem_Uf
  obtain ⟨hpq', h'⟩ := noCover_comap R_104.Φ R_104.Φ_surjective hpq h
  exact not_isCatenaryOrder_of_noCover hpq' h' hcat

end

section

/-! ### `RING_000104` is not universally Japanese (`PROP_000139`, **lacks**)

For every `m > 0` the substitution `X ↦ t^m`, `Y ↦ t^{m+1}` maps `ℚ⟦X,Y⟧` onto the complete branch
`ℚ⟦t^m, t^{m+1}⟧` (`R_104.phi`).  Taking `m = 2^{⌊log₂ (n+1)⌋}` in the `n`-th factor, `R_104`
surjects onto the product `∏ₙ Sₙ` of `PiBranchNotJapaneseQ` and hence onto its ultraproduct `A`,
a finite-type domain `R_104`-algebra that is not even N-1
(`R_104.branchDatum.not_isJapanese_Aq`).  Same argument as `R_208/P_139.lean`, with the complete
branches in place of the polynomial cusps. -/

namespace R_104

/-- `R_104 ↠ ∏ₙ Sₙ`, coordinatewise. -/
noncomputable def Ψ : R_104 →+* branchDatum.Pr :=
  RingHom.pi fun n =>
    (R_104.phi (PiConductor.mlt n) (PiConductor.mlt_pos n)).toRingHom.rangeRestrict.comp
      (Pi.evalRingHom (fun _ : ℕ => MvPowerSeries (Fin 2) ℚ) n)

theorem Ψ_surjective : Function.Surjective Ψ := by
  intro b
  choose a ha using fun n =>
    (R_104.phi (PiConductor.mlt n) (PiConductor.mlt_pos n)).toRingHom.rangeRestrict_surjective (b n)
  exact ⟨a, funext fun n => ha n⟩

/-- `R_104 ↠ A`. -/
noncomputable def toAq : R_104 →+* branchDatum.Aq := branchDatum.qk.comp Ψ

theorem toAq_surjective : Function.Surjective toAq :=
  Ideal.Quotient.mk_surjective.comp Ψ_surjective

end R_104

open R_104 in
/-- **`RING_000104` is not universally Japanese.** -/
@[dart_ring_property]
theorem not_P_139_R_104 : ¬ P_139 R_104 := by
  rintro ⟨_, hJ⟩
  let _ : Algebra R_104 R_104.branchDatum.Aq := toAq.toAlgebra
  have hft : Algebra.FiniteType R_104 R_104.branchDatum.Aq :=
    RingHom.FiniteType.of_surjective toAq toAq_surjective
  exact R_104.branchDatum.not_isJapanese_Aq (hJ R_104.branchDatum.Aq hft inferInstance)

end

section

/-- `R_104 = ∏_ℕ ℚ⟦X₀, X₁⟧ ≃ ∏_ℕ (ℚ⟦X₁⟧)⟦X₀⟧`. -/
noncomputable def R_104.equivPiPowerSeries :
    R_104 ≃+* (ℕ → PowerSeries (MvPowerSeries (Fin 1) ℚ)) :=
  RingEquiv.piCongrRight fun _ => (MvPowerSeries.finSuccEquiv ℚ 1).toRingEquiv

/-- **`RING_000104 = ∏_{i∈ℕ} ℚ[[X, Y]]` is not J-1** (`PROP_000141`).  For a non-principal
ultrafilter `𝒰` the nil-germ prime is a regular point, but every basic open neighbourhood `D(f)`
of it contains a prime with non-Noetherian stalk (`PiPowerSeriesDomainJ1.not_isOpen_regularLocus`,
applied to the coefficient domain `ℚ⟦Y⟧` with `X`-adic orders). -/
@[dart_ring_property]
theorem not_P_141_R_104 : ¬ P_141 R_104 := by
  rintro ⟨_, hopen⟩
  change IsOpen (regularLocus R_104) at hopen
  have hT : IsOpen (regularLocus (ℕ → PowerSeries (MvPowerSeries (Fin 1) ℚ))) := by
    rw [regularLocus_eq_preimage R_104.equivPiPowerSeries]
    exact hopen.preimage (PrimeSpectrum.continuous_comap _)
  have : IsDomain (MvPowerSeries (Fin 1) ℚ) := NoZeroDivisors.to_isDomain _
  exact PiPowerSeriesDomainJ1.not_isOpen_regularLocus (K := MvPowerSeries (Fin 1) ℚ)
    (𝒰 := PiIntJ1.Uf) (h := id) PiIntJ1.tail_mem_Uf hT

end

section

/-- A regular commutative ring is J-0: its regular locus is all of `Spec A`. -/
theorem P_142_left_of_isRegularRing (A : Type*) [CommRing A] [Nontrivial A] [IsRegularRing A] :
    P_142.left A := by
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  change ∃ U : Set (PrimeSpectrum A), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus A
  exact ⟨Set.univ, isOpen_univ, Set.univ_nonempty,
    (PiIntJ1.regularLocus_eq_univ_of_isRegularRing A).symm.subset⟩

/-- **`RING_000104 = ∏_{i∈ℕ} ℚ[[X, Y]]` is J-0 (`PROP_000142`).**  J-0 passes to arbitrary
products (`MP_6_P_142`: the image of `Spec` of one factor is a clopen piece `D(e₀)`), and the
factor `ℚ[[X, Y]]` is regular local, so its regular locus is everything. -/
@[dart_ring_property]
theorem P_142_R_104 : P_142 R_104 := by
  have : IsRegularRing (MvPowerSeries (Fin 2) ℚ) := isRegularRing_of_isRegularLocalRing _
  exact (MP_6_P_142 (fun _ : ℕ => MvPowerSeries (Fin 2) ℚ) fun _ =>
    P_142_left_of_isRegularRing _)

end

section

/-- `RING_000104` is left semi-Noetherian: it is a product of the Noetherian rings `ℚ[[X, Y]]`
(`T_562`), and semi-Noetherianity is closed under products (`MP_6_P_176`). -/
@[dart_ring_property]
theorem P_176_left_R_104 : P_176.left R_104 :=
  MP_6_P_176 (ι := ℕ) (fun _ => MvPowerSeries (Fin 2) ℚ) fun _ =>
    T_562 (show IsNoetherianRing (MvPowerSeries (Fin 2) ℚ) from inferInstance)

end

end DartLean
