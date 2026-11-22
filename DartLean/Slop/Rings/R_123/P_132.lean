module

public import DartLean.Slop.RingProperties.P_132.Def
public import DartLean.Slop.Dimension.CatenaryChainBound
public import DartLean.Slop.Rings.R_123.Elements
public import DartLean.Slop.Rings.R_123.P_118
public import Mathlib.Algebra.CharP.IntermediateField

@[expose] public section

open Polynomial IsLocalRing

namespace DartLean

/-! # `RING_000123` is not universally catenary (`PROP_000132`)

In `R[Y]`, `R = ℚ̄ + X ℂ⟦X⟧` (local, `Spec R = {0, 𝔪}`), with `ψ : R[Y] → R`, `Y ↦ 0`:

* `0 ⋖ (Y) ⋖ 𝔐 = ψ⁻¹(𝔪)` is saturated: above `(Y) = ker ψ` sit the primes of `R`; a prime inside
  `(Y)` meets `R` in `0`, so comes from the PID `Frac(R)[Y]`.
* `0 < 𝔮 < 𝔪[Y] < 𝔐` with `𝔮 = ker (R[Y] → ℂ⟦X⟧, Y ↦ c)`, `c = cTrans` transcendental: `𝔮 ∋ XY - cX`
  is nonzero, and `𝔮 ⊆ 𝔪[Y]` because the constant terms of the coefficients of `f ∈ 𝔮` give a
  polynomial over `ℚ̄` vanishing at `c`.

So `Spec R[Y]` is not catenary (Bouvier–Dobbs–Fontana: `R` is integrally closed but not Prüfer). -/

namespace R_123

/-- `ψ : R[Y] → R`, `Y ↦ 0`. -/
noncomputable def psi : R_123[X] →+* R_123 := evalRingHom 0

theorem psi_C (a : R_123) : psi (C a) = a := by simp [psi]

theorem psi_surjective : Function.Surjective psi := fun a => ⟨C a, psi_C a⟩

/-- `(Y) = ker ψ`. -/
noncomputable def Q : Ideal R_123[X] := RingHom.ker psi

/-- `𝔐 = ψ⁻¹(𝔪)`. -/
noncomputable def MM : Ideal R_123[X] := Ideal.comap psi (maximalIdeal R_123)

instance Q_isPrime : Q.IsPrime := RingHom.ker_isPrime _
instance MM_isPrime : MM.IsPrime := Ideal.comap_isPrime _ _

theorem x_mem_m : x_123 ∈ maximalIdeal R_123 := R_123_mem_maximalIdeal.mpr (by simp [x_123])

theorem Q_lt_MM : Q < MM := by
  refine lt_of_le_of_ne (fun f hf => ?_) fun h => ?_
  · change psi f ∈ maximalIdeal R_123
    rw [(RingHom.mem_ker).mp hf]; exact zero_mem _
  · have : C x_123 ∈ MM := by
      change psi (C x_123) ∈ maximalIdeal R_123; rw [psi_C]; exact x_mem_m
    rw [← h] at this
    have h0 : psi (C x_123) = 0 := this
    rw [psi_C] at h0
    exact x_123_ne_zero h0

/-- `Q ⋖ 𝔐`: primes above `Q` are primes of `R`, which has only `0` and `𝔪`. -/
theorem Q_covBy_MM : (⟨Q, inferInstance⟩ : PrimeSpectrum R_123[X]) ⋖ ⟨MM, inferInstance⟩ := by
  refine ⟨Q_lt_MM, fun P hQP hPM => ?_⟩
  have hQP' : Q < P.asIdeal := hQP
  have hPM' : P.asIdeal < MM := hPM
  have hker : RingHom.ker psi ≤ P.asIdeal := hQP'.le
  have hPB : (Ideal.map psi P.asIdeal).IsPrime :=
    Ideal.map_isPrime_of_surjective psi_surjective hker
  have hcomap : Ideal.comap psi (Ideal.map psi P.asIdeal) = P.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ psi_surjective]
    exact sup_eq_left.mpr (by rw [← RingHom.ker_eq_comap_bot]; exact hker)
  set I := Ideal.map psi P.asIdeal
  by_cases hI : I = ⊥
  · rw [hI, ← RingHom.ker_eq_comap_bot] at hcomap
    exact hQP'.ne hcomap
  · have hle : maximalIdeal R_123 ≤ I := maximalIdeal_le_of_prime hI
    have heq : I = maximalIdeal R_123 := le_antisymm (le_maximalIdeal hPB.ne_top) hle
    rw [heq] at hcomap
    exact hPM'.ne hcomap.symm

/-- `R[Y] ⊆ K[Y]`, `K = Frac R`. -/
abbrev K : Type := FractionRing R_123

theorem under_C_Q : Ideal.comap (C : R_123 →+* R_123[X]) Q = ⊥ := by
  refine eq_bot_iff.mpr fun a ha => ?_
  have : psi (C a) = 0 := ha
  rw [psi_C] at this
  exact (Ideal.mem_bot).mpr this

theorem bot_lt_Q : (⊥ : Ideal R_123[X]) < Q := by
  refine bot_lt_iff_ne_bot.mpr fun h => ?_
  have hf : (X : R_123[X]) ∈ Q := by change psi X = 0; simp [psi]
  rw [h, Ideal.mem_bot] at hf
  exact X_ne_zero hf

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
/-- `⊥ ⋖ Q`: a prime inside `Q` meets `R` in `0`, so it comes from `K[Y]`, a PID. -/
theorem bot_covBy_Q :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R_123[X]) ⋖ ⟨Q, inferInstance⟩ := by
  let M : Submonoid R_123[X] :=
    Submonoid.map (C : R_123 →+* R_123[X]) (nonZeroDivisors R_123)
  have hloc : IsLocalization M K[X] := Polynomial.isLocalization _ _
  have hMle : M ≤ nonZeroDivisors R_123[X] := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (C_ne_zero.mpr (nonZeroDivisors.ne_zero ha))
  have hdisj : ∀ P : Ideal R_123[X], P ≤ Q → Disjoint (M : Set R_123[X]) P := by
    intro P hP
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ haP
    have : a ∈ Ideal.comap (C : R_123 →+* R_123[X]) Q := hP haP
    rw [under_C_Q, Ideal.mem_bot] at this
    exact nonZeroDivisors.ne_zero ha this
  refine ⟨bot_lt_Q, fun P hbP hPQ => ?_⟩
  have hP' : P.asIdeal < Q := hPQ
  have hb : (⊥ : Ideal R_123[X]) < P.asIdeal := hbP
  have hPd := hdisj P.asIdeal hP'.le
  have hQd := hdisj Q le_rfl
  have hPm : (Ideal.map (algebraMap R_123[X] K[X]) P.asIdeal).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M _ _ P.isPrime hPd
  have hQm : (Ideal.map (algebraMap R_123[X] K[X]) Q).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M _ _ inferInstance hQd
  have hPc := IsLocalization.under_map_of_isPrime_disjoint M K[X] P.isPrime hPd
  have hQc := IsLocalization.under_map_of_isPrime_disjoint M K[X] Q_isPrime hQd
  have hne : Ideal.map (algebraMap R_123[X] K[X]) P.asIdeal ≠ ⊥ := by
    intro h
    rw [h, Ideal.under, Ideal.comap_bot_of_injective _ (IsLocalization.injective _ hMle)] at hPc
    exact hb.ne hPc
  have heq := (hPm.isMaximal hne).eq_of_le hQm.ne_top (Ideal.map_mono hP'.le)
  apply hP'.ne
  rw [← hPc, ← hQc, heq]

/-- `ρ : R[Y] → ℂ⟦X⟧`, `Y ↦ c`. -/
noncomputable def rho : R_123[X] →+* PowerSeries ℂ :=
  eval₂RingHom R_123.subtype (PowerSeries.C cTrans)

/-- `𝔮 = ker ρ`. -/
noncomputable def q : Ideal R_123[X] := RingHom.ker rho

instance q_isPrime : q.IsPrime := RingHom.ker_isPrime _

theorem bot_lt_q : (⊥ : Ideal R_123[X]) < q := by
  refine bot_lt_iff_ne_bot.mpr fun h => ?_
  have hf : (C x_123 * X - C cx_123 : R_123[X]) ∈ q := by
    change rho _ = 0
    simp only [rho, coe_eval₂RingHom, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X]
    change (PowerSeries.X : PowerSeries ℂ) * PowerSeries.C cTrans - PowerSeries.C cTrans * PowerSeries.X = 0
    ring
  rw [h, Ideal.mem_bot] at hf
  have := congrArg (fun f : R_123[X] => f.coeff 1) hf
  simp only [coeff_sub, coeff_C_mul_X, coeff_C, one_ne_zero, ite_false, sub_zero,
    coeff_zero] at this
  exact x_123_ne_zero this

/-- A polynomial over `ℚ̄` vanishing at the transcendental `cTrans` is zero. -/
theorem eq_zero_of_aeval_cTrans {g : (↥L_123)[X]} (hg : aeval cTrans g = 0) : g = 0 := by
  by_contra hne
  have hcL : IsAlgebraic ↥L_123 cTrans := ⟨g, hne, hg⟩
  have halg : Algebra.IsAlgebraic ℚ ↥L_123 := algebraicClosure.isAlgebraic ℚ ℂ
  have hint : Algebra.IsIntegral ℚ ↥L_123 := Algebra.IsAlgebraic.isIntegral
  exact cTrans_transcendental (isIntegral_trans _ hcL.isIntegral).isAlgebraic

theorem q_le_mapC : q ≤ Ideal.map (C : R_123 →+* R_123[X]) (maximalIdeal R_123) := by
  intro f hf
  rw [Ideal.mem_map_C_iff]
  have hρ : rho f = 0 := hf
  have hcc : aeval cTrans (f.map (algebraMap R_123 L_123)) = 0 := by
    rw [aeval_map_algebraMap, aeval_def]
    have := congrArg (PowerSeries.constantCoeff (R := ℂ)) hρ
    rw [rho, coe_eval₂RingHom, hom_eval₂, map_zero, PowerSeries.constantCoeff_C] at this
    exact this
  have h0 := eq_zero_of_aeval_cTrans hcc
  intro n
  have := congrArg (fun p => p.coeff n) h0
  simp only [coeff_map, coeff_zero] at this
  rw [R_123_mem_maximalIdeal]
  exact congrArg Subtype.val this

theorem q_lt_mapC : q < Ideal.map (C : R_123 →+* R_123[X]) (maximalIdeal R_123) := by
  refine lt_of_le_of_ne q_le_mapC fun h => ?_
  have hx : C x_123 ∈ Ideal.map (C : R_123 →+* R_123[X]) (maximalIdeal R_123) :=
    Ideal.mem_map_of_mem _ x_mem_m
  rw [← h] at hx
  have h0 : rho (C x_123) = 0 := hx
  simp only [rho, coe_eval₂RingHom, eval₂_C] at h0
  exact x_123_ne_zero (Subtype.ext h0)

theorem mapC_lt_MM : Ideal.map (C : R_123 →+* R_123[X]) (maximalIdeal R_123) < MM := by
  refine lt_of_le_of_ne (Ideal.map_le_iff_le_comap.mpr fun a ha => ?_) fun he => ?_
  · change psi (C a) ∈ maximalIdeal R_123
    rw [psi_C]; exact ha
  · have hX : (X : R_123[X]) ∈ MM := by
      change psi X ∈ maximalIdeal R_123; simp [psi]
    rw [← he, Ideal.mem_map_C_iff] at hX
    have h1 := hX 1
    rw [coeff_X_one] at h1
    exact (maximalIdeal.isMaximal R_123).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem not_isUniversallyCatenaryRing : ¬ IsUniversallyCatenaryRing R_123 := by
  intro h
  have hcat := h R_123[X] inferInstance
  let b : PrimeSpectrum R_123[X] := ⟨⊥, Ideal.isPrime_bot⟩
  let qQ : PrimeSpectrum R_123[X] := ⟨Q, inferInstance⟩
  let m : PrimeSpectrum R_123[X] := ⟨MM, inferInstance⟩
  let q' : PrimeSpectrum R_123[X] := ⟨q, inferInstance⟩
  let n' : PrimeSpectrum R_123[X] :=
    ⟨Ideal.map C (maximalIdeal R_123), Ideal.isPrime_map_C_of_isPrime⟩
  have hbq : b ⋖ qQ := bot_covBy_Q
  have hqm : qQ ⋖ m := Q_covBy_MM
  have hbp : b < q' := bot_lt_q
  have hpn : q' < n' := q_lt_mapC
  have hnm : n' < m := mapC_lt_MM
  let s : LTSeries (PrimeSpectrum R_123[X]) :=
    LTSeries.mk 2 ![b, qQ, m] (Fin.strictMono_iff_lt_succ.mpr fun i => by
      fin_cases i
      · exact hbq.lt
      · exact hqm.lt)
  have hs : IsSaturatedChain b m s := ⟨rfl, rfl, fun i => by
    fin_cases i
    · exact hbq
    · exact hqm⟩
  let t : LTSeries (PrimeSpectrum R_123[X]) :=
    LTSeries.mk 3 ![b, q', n', m] (Fin.strictMono_iff_lt_succ.mpr fun i => by
      fin_cases i
      · exact hbp
      · exact hpn
      · exact hnm)
  have := hcat.length_le_of_isSaturatedChain hs t rfl rfl
  change 3 ≤ 2 at this
  omega

end R_123

/-- **`RING_000123` is not universally catenary** (`PROP_000132`). -/
@[dart_ring_property]
theorem not_P_132_R_123 : ¬ P_132 R_123 := by
  rintro ⟨_, h⟩
  exact R_123.not_isUniversallyCatenaryRing h

end DartLean
