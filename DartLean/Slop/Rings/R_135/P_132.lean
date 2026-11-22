module

public import DartLean.Slop.RingProperties.P_132.Def
public import DartLean.Slop.Dimension.CatenaryChainBound
public import DartLean.Slop.Rings.R_135.Dimension

@[expose] public section

open Polynomial

namespace DartLean

universe u

namespace R_135

variable (prm : R_135.Param.{u})

/-- `A ∩ 𝔫B ⊆ 𝔪B`: an element `c + r` of `A` lying in `𝔫B` has `c = 0`. -/
theorem mem_mB_of_mem_A_of_mem_nB {a : B_135 prm} (ha : a ∈ A_135 prm) (hn : a ∈ nB prm) :
    a ∈ mB prm := by
  obtain ⟨c, r, hr, rfl⟩ := ha
  rw [jacobson_eq] at hr
  by_cases hc : c = 0
  · simpa [hc] using hr.1
  · exfalso
    have hcn : kToB_135 prm c ∈ nB prm := by simpa using (nB prm).sub_mem hn hr.2
    exact (nB_isPrime prm).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hcn ((IsUnit.mk0 c hc).map (kToB_135 prm)))

/-- `ψ : A[t] → B`, `t ↦ x`; surjective since `B = A + A·x`. -/
noncomputable def psi (prm : R_135.Param.{u}) : (A_135 prm)[X] →+* B_135 prm :=
  eval₂RingHom (algebraMap (A_135 prm) (B_135 prm)) (xB prm)

theorem psi_C (a : A_135 prm) : psi prm (C a) = a := by
  rw [psi, coe_eval₂RingHom, eval₂_C]; rfl

theorem psi_X : psi prm X = xB prm := by simp [psi]

theorem psi_surjective : Function.Surjective (psi prm) := by
  intro β
  obtain ⟨a, ha, c, rfl⟩ := exists_eq_add_mul_xB prm β
  refine ⟨C ⟨a, ha⟩ + C ⟨_, kToB_mem_A prm c⟩ * X, ?_⟩
  rw [map_add, map_mul, psi_C, psi_C, psi_X]

/-- `Q = ker ψ`. -/
noncomputable def Q (prm : R_135.Param.{u}) : Ideal (A_135 prm)[X] := RingHom.ker (psi prm)

/-- `𝔐 = ψ⁻¹(𝔪B)`. -/
noncomputable def MM (prm : R_135.Param.{u}) : Ideal (A_135 prm)[X] :=
  Ideal.comap (psi prm) (mB prm)

instance Q_isPrime : (Q prm).IsPrime := RingHom.ker_isPrime _
instance MM_isPrime : (MM prm).IsPrime := Ideal.comap_isPrime _ _

theorem X_mem_MM : (X : (A_135 prm)[X]) ∈ MM prm := by
  change psi prm X ∈ mB prm
  rw [psi_X]; exact xB_mem_mB prm

theorem xB_ne_zero : xB prm ≠ 0 := by
  intro h
  apply x_ne_zero prm
  apply algebraMap_RB_injective prm
  rw [map_zero]; exact h

theorem Q_lt_MM : Q prm < MM prm := by
  refine lt_of_le_of_ne (fun f hf => ?_) fun h => ?_
  · change psi prm f ∈ mB prm
    rw [(RingHom.mem_ker).mp hf]; exact zero_mem _
  · have := X_mem_MM prm
    rw [← h] at this
    exact xB_ne_zero prm (by rw [← psi_X]; exact this)

/-- `Q ⋖ 𝔐`: primes of `A[t]` above `Q` are primes of `B = A[t]/Q`, and inside `𝔪B` there are
only `0` and `𝔪B` (`R_𝔪` is a DVR). -/
theorem Q_covBy_MM :
    (⟨Q prm, inferInstance⟩ : PrimeSpectrum (A_135 prm)[X]) ⋖ ⟨MM prm, inferInstance⟩ := by
  refine ⟨Q_lt_MM prm, fun P hQP hPM => ?_⟩
  have hQP' : Q prm < P.asIdeal := hQP
  have hPM' : P.asIdeal < MM prm := hPM
  have hker : RingHom.ker (psi prm) ≤ P.asIdeal := hQP'.le
  have hPB : (Ideal.map (psi prm) P.asIdeal).IsPrime :=
    Ideal.map_isPrime_of_surjective (psi_surjective prm) hker
  have hcomap : Ideal.comap (psi prm) (Ideal.map (psi prm) P.asIdeal) = P.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ (psi_surjective prm)]
    exact sup_eq_left.mpr (by rw [← RingHom.ker_eq_comap_bot]; exact hker)
  have hle : Ideal.map (psi prm) P.asIdeal ≤ mB prm :=
    Ideal.map_le_iff_le_comap.mpr hPM'.le
  set I := Ideal.map (psi prm) P.asIdeal
  have hIR : Ideal.comap (algebraMap (R_135T prm) (B_135 prm)) I ≤ m_135 prm := by
    rw [← under_mB]; exact Ideal.comap_mono hle
  have hmapI : Ideal.map (algebraMap (R_135T prm) (B_135 prm))
      (Ideal.comap (algebraMap (R_135T prm) (B_135 prm)) I) = I :=
    IsLocalization.map_under (S_135 prm) (B_135 prm) I
  rcases prime_le_m prm _ hIR with h | h
  · rw [h, Ideal.map_bot] at hmapI
    rw [← hmapI] at hcomap
    exact hQP'.ne (by rw [← hcomap]; rfl)
  · rw [h] at hmapI
    rw [← hmapI] at hcomap
    exact hPM'.ne hcomap.symm

/-- `A[t] ⊆ K[t]`, `K = Frac A`. -/
abbrev K (prm : R_135.Param.{u}) : Type u := FractionRing (A_135 prm)

theorem under_C_Q : Ideal.comap (C : A_135 prm →+* (A_135 prm)[X]) (Q prm) = ⊥ := by
  refine eq_bot_iff.mpr fun a ha => ?_
  have : psi prm (C a) = 0 := ha
  rw [psi_C] at this
  exact (Ideal.mem_bot).mpr (Subtype.ext this)

/-- `x(x − 1)` as an element of `A`. -/
noncomputable def w1A (prm : R_135.Param.{u}) : A_135 prm := ⟨_, w1_mem_A prm⟩

theorem bot_lt_Q : (⊥ : Ideal (A_135 prm)[X]) < Q prm := by
  refine bot_lt_iff_ne_bot.mpr fun h => ?_
  have hf : (X ^ 2 - X - C (w1A prm) : (A_135 prm)[X]) ∈ Q prm := by
    change psi prm _ = 0
    simp only [map_sub, map_pow, psi_X, psi_C, w1A]
    ring
  rw [h, Ideal.mem_bot] at hf
  have := congrArg (fun f : (A_135 prm)[X] => f.coeff 2) hf
  simp [coeff_X] at this

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
/-- `⊥ ⋖ Q`: a prime of `A[t]` inside `Q` meets `A` in `0`, so it comes from `K[t]`, a PID, where
nonzero primes are maximal. -/
theorem bot_covBy_Q :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (A_135 prm)[X]) ⋖ ⟨Q prm, inferInstance⟩ := by
  let M : Submonoid (A_135 prm)[X] :=
    Submonoid.map (C : A_135 prm →+* (A_135 prm)[X]) (nonZeroDivisors (A_135 prm))
  have hloc : IsLocalization M (K prm)[X] := Polynomial.isLocalization _ _
  have hMle : M ≤ nonZeroDivisors (A_135 prm)[X] := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (C_ne_zero.mpr (nonZeroDivisors.ne_zero ha))
  have hdisj : ∀ P : Ideal (A_135 prm)[X], P ≤ Q prm → Disjoint (M : Set (A_135 prm)[X]) P := by
    intro P hP
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ haP
    have : a ∈ Ideal.comap (C : A_135 prm →+* (A_135 prm)[X]) (Q prm) := hP haP
    rw [under_C_Q, Ideal.mem_bot] at this
    exact nonZeroDivisors.ne_zero ha this
  refine ⟨bot_lt_Q prm, fun P hbP hPQ => ?_⟩
  have hP' : P.asIdeal < Q prm := hPQ
  have hb : (⊥ : Ideal (A_135 prm)[X]) < P.asIdeal := hbP
  have hPd := hdisj P.asIdeal hP'.le
  have hQd := hdisj (Q prm) le_rfl
  have hPm : (Ideal.map (algebraMap (A_135 prm)[X] (K prm)[X]) P.asIdeal).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M _ _ P.isPrime hPd
  have hQm : (Ideal.map (algebraMap (A_135 prm)[X] (K prm)[X]) (Q prm)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M _ _ inferInstance hQd
  have hPc := IsLocalization.under_map_of_isPrime_disjoint M (K prm)[X] P.isPrime hPd
  have hQc := IsLocalization.under_map_of_isPrime_disjoint M (K prm)[X] (Q_isPrime prm) hQd
  have hne : Ideal.map (algebraMap (A_135 prm)[X] (K prm)[X]) P.asIdeal ≠ ⊥ := by
    intro h
    rw [h, Ideal.under, Ideal.comap_bot_of_injective _ (IsLocalization.injective _ hMle)] at hPc
    exact hb.ne hPc
  have heq := (hPm.isMaximal hne).eq_of_le hQm.ne_top (Ideal.map_mono hP'.le)
  apply hP'.ne
  rw [← hPc, ← hQc, heq]

theorem map_C_lt {I J : Ideal (A_135 prm)} (h : I < J) :
    Ideal.map (C : A_135 prm →+* (A_135 prm)[X]) I < Ideal.map C J := by
  refine lt_of_le_of_ne (Ideal.map_mono h.le) fun he => ?_
  obtain ⟨a, haJ, haI⟩ := IsConcreteLE.exists_of_lt h
  have : C a ∈ Ideal.map (C : A_135 prm →+* (A_135 prm)[X]) I :=
    he ▸ Ideal.mem_map_of_mem _ haJ
  rw [Ideal.mem_map_C_iff] at this
  exact haI (by simpa using this 0)

theorem map_C_nA_lt_MM : Ideal.map (C : A_135 prm →+* (A_135 prm)[X]) (nA prm) < MM prm := by
  refine lt_of_le_of_ne (Ideal.map_le_iff_le_comap.mpr fun a ha => ?_) fun he => ?_
  · change psi prm (C a) ∈ mB prm
    rw [psi_C]
    exact mem_mB_of_mem_A_of_mem_nB prm a.property ha
  · have := X_mem_MM prm
    rw [← he, Ideal.mem_map_C_iff] at this
    have h1 := this 1
    rw [coeff_X_one] at h1
    exact (nA_isPrime prm).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- **`A = k + rad(B)` is not universally catenary**: in `A[t]`, the two chains
`0 ⊊ Q ⊊ 𝔐` (saturated, `Q = ker(t ↦ x)`, `𝔐 = ψ⁻¹(𝔪B)`) and `0 ⊊ 𝔭_A[t] ⊊ 𝔫_A[t] ⊊ 𝔐` run
between the same pair, which is impossible in a catenary order. -/
theorem not_isUniversallyCatenaryRing_A : ¬ IsUniversallyCatenaryRing (A_135 prm) := by
  intro h
  have hcat := h (A_135 prm)[X] inferInstance
  let b : PrimeSpectrum (A_135 prm)[X] := ⟨⊥, Ideal.isPrime_bot⟩
  let q : PrimeSpectrum (A_135 prm)[X] := ⟨Q prm, inferInstance⟩
  let m : PrimeSpectrum (A_135 prm)[X] := ⟨MM prm, inferInstance⟩
  let p' : PrimeSpectrum (A_135 prm)[X] :=
    ⟨Ideal.map C (pA prm), Ideal.isPrime_map_C_of_isPrime⟩
  let n' : PrimeSpectrum (A_135 prm)[X] :=
    ⟨Ideal.map C (nA prm), Ideal.isPrime_map_C_of_isPrime⟩
  have hbq : b ⋖ q := bot_covBy_Q prm
  have hqm : q ⋖ m := Q_covBy_MM prm
  have hbp : b < p' := by
    change ⊥ < Ideal.map C (pA prm)
    have := map_C_lt prm (bot_lt_pA prm)
    rwa [Ideal.map_bot] at this
  have hpn : p' < n' := map_C_lt prm (pA_lt_nA prm)
  have hnm : n' < m := map_C_nA_lt_MM prm
  let s : LTSeries (PrimeSpectrum (A_135 prm)[X]) :=
    LTSeries.mk 2 ![b, q, m] (Fin.strictMono_iff_lt_succ.mpr fun i => by
      fin_cases i
      · exact hbq.lt
      · exact hqm.lt)
  have hs : IsSaturatedChain b m s := ⟨rfl, rfl, fun i => by
    fin_cases i
    · exact hbq
    · exact hqm⟩
  let t : LTSeries (PrimeSpectrum (A_135 prm)[X]) :=
    LTSeries.mk 3 ![b, p', n', m] (Fin.strictMono_iff_lt_succ.mpr fun i => by
      fin_cases i
      · exact hbp
      · exact hpn
      · exact hnm)
  have := hcat.length_le_of_isSaturatedChain hs t rfl rfl
  change 3 ≤ 2 at this
  omega

end R_135

/-- **`PROP_000132` (universally catenary) fails for `RING_000135`** (Stacks 02JE):
`R_135.not_isUniversallyCatenaryRing_A`. -/
@[dart_ring_property]
theorem not_P_132_R_135 (prm : R_135.Param.{u}) : ¬ P_132 (R_135 prm) := by
  rintro ⟨hc, h⟩
  exact R_135.not_isUniversallyCatenaryRing_A prm h

end DartLean
