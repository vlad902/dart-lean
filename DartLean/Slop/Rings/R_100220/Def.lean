module

public import DartLean.Slop.Rings.R_100099.Def
public import DartLean.Slop.RingProperties.P_138.Def
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

/-!
# An N-2 valuation domain `W` whose power series ring `W⟦X⟧` is not N-1

This file refutes `MP_14` for `P_138` (N-2 / Japanese).  The rank-`ω` Hahn valuation domain
`V = R_100099.V` of `DartLean/Slop/Rings/R_100099/ColexHahnValuationRing.lean` already has `V⟦X⟧` not N-1
(`R_100099.not_module_finite_integralClosure`), but proving `V` itself N-2 would need the
defectlessness of Hahn fields.  Instead we pass to

  `R_100220 = W :=` a valuation subring of `L = AlgebraicClosure (Frac V)` dominating `V`

(`IsLocalRing.exists_factor_valuationRing`).  Then:

* `W` is N-2 for trivial reasons (`P_138_of_isAlgClosed_fractionRing`): its fraction field is
  algebraically closed, so every finite extension of it is trivial, and `W` is integrally closed.
* `W ∩ Frac V = V` (`mem_V_of_mem_W`, from domination), and every `0 ≠ c ∈ W` has a power
  `cᵏ` (`k ≥ 1`) of the same `W`-value as some `a ∈ (Frac V)ˣ` (the maximum of the valuations
  of the monomials of an algebraic relation of `c` is attained twice).  Hence
  `⋂ₘ t^{εₘ}·W = 0` (`not_forall_dvd`), exactly as `⋂ₘ t^{εₘ}·V = 0`.
* The escaping family `w̃ₘ` of `R_100099` maps into `W⟦X⟧`, and the conductor argument
  runs verbatim over any domain with such a family (`not_finite_of_escaping`, a generic engine).

## Main results

* `R_100220.not_finite_of_escaping` — generic: an "escaping family" of square roots forces
  the integral closure of `D⟦X⟧` in its fraction field to be non-finite.
* `R_100220.P_138_of_isAlgClosed_fractionRing` — integrally closed + algebraically closed
  fraction field `⟹` N-2.
* `P_138_R_100220` — `W` is N-2.
* `R_100220.not_module_finite_integralClosure_W` — `W⟦X⟧` is not N-1.
-/

noncomputable section

namespace DartLean
namespace R_100220

open PowerSeries

universe u

/-! ## The generic engine -/

section Engine

variable {D : Type*} [CommRing D]

/-- The `X^{j+1}`-coefficient of `c·w`, when `c` has order `≥ j`. -/
theorem coeff_succ_mul_of_lt {c w : D⟦X⟧} {j : ℕ} (hlt : ∀ i < j, coeff i c = 0) :
    coeff (j + 1) (c * w) = coeff j c * coeff 1 w + coeff (j + 1) c * coeff 0 w := by
  classical
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  rw [Finset.sum_eq_zero (fun i hi => by rw [hlt i (Finset.mem_range.mp hi), zero_mul])]
  simp

/-- **Generic escaping-family criterion.**  Let `D` be a domain with elements `bₘ`, `dₘ ≠ 0`, `u`
and power series `w̃ₘ ∈ D⟦X⟧` with `w̃ₘ² = dₘ²(bₘ² + X)`, `w̃ₘ(0) = dₘbₘ` and
`[X]w̃ₘ · bₘ · u = dₘ`.  If no nonzero element of `D` is divisible by every `bₘ`, then the
integral closure of `D⟦X⟧` in its fraction field is not a finite module. -/
theorem not_finite_of_escaping [IsDomain D] (wt : ℕ → D⟦X⟧) (d b : ℕ → D) (u : D)
    (hsq : ∀ m, wt m * wt m = C (d m ^ 2) * (C (b m ^ 2) + X))
    (hd : ∀ m, d m ≠ 0)
    (h0 : ∀ m, coeff 0 (wt m) = d m * b m)
    (h1 : ∀ m, coeff 1 (wt m) * b m * u = d m)
    (hsep : ∀ c : D, c ≠ 0 → ∃ m, ¬ b m ∣ c) :
    ¬ Module.Finite D⟦X⟧ (integralClosure D⟦X⟧ (FractionRing D⟦X⟧)) := by
  classical
  intro hfin
  obtain ⟨c, hc, hall⟩ := R_100099.exists_common_denominator (FractionRing D⟦X⟧)
    (integralClosure D⟦X⟧ (FractionRing D⟦X⟧))
  have hCd : ∀ m, (C (d m) : D⟦X⟧) ∈ nonZeroDivisors D⟦X⟧ := fun m =>
    mem_nonZeroDivisors_of_ne_zero fun h => hd m (by simpa using congrArg (coeff 0) h)
  have key : ∀ m, ∃ a : D⟦X⟧, c * wt m = C (d m) * a := by
    intro m
    set w : FractionRing D⟦X⟧ := IsLocalization.mk' _ (wt m) ⟨C (d m), hCd m⟩
    have hw : w * algebraMap D⟦X⟧ _ (C (d m)) = algebraMap D⟦X⟧ _ (wt m) :=
      IsLocalization.mk'_spec _ _ _
    have hne : algebraMap D⟦X⟧ (FractionRing D⟦X⟧) (C (d m)) ≠ 0 := by
      simp only [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective D⟦X⟧ (FractionRing D⟦X⟧))]
      exact nonZeroDivisors.coe_ne_zero ⟨_, hCd m⟩
    have hsqw : w ^ 2 = algebraMap D⟦X⟧ _ (C (b m ^ 2) + X) := by
      refine mul_right_cancel₀ (pow_ne_zero 2 hne) ?_
      rw [← mul_pow, hw, ← map_pow, ← map_pow, ← map_mul]
      congr 1
      rw [pow_two (wt m), hsq]
      simp only [map_pow]
      ring
    have hint : IsIntegral D⟦X⟧ w :=
      ⟨Polynomial.X ^ 2 - Polynomial.C (C (b m ^ 2) + X),
        Polynomial.monic_X_pow_sub_C _ two_ne_zero, by simp [hsqw]⟩
    obtain ⟨a, ha⟩ := hall w hint
    refine ⟨a, IsFractionRing.injective D⟦X⟧ (FractionRing D⟦X⟧) ?_⟩
    rw [map_mul, map_mul, ← hw, ← mul_assoc, ha]
    exact mul_comm _ _
  have hex : ∃ n, coeff n c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hc (PowerSeries.ext hcon)
  have hj : coeff (Nat.find hex) c ≠ 0 := Nat.find_spec hex
  have hjlt : ∀ i < Nat.find hex, coeff i c = 0 := fun i hi => not_not.mp (Nat.find_min hex hi)
  set j := Nat.find hex
  obtain ⟨m, hm⟩ := hsep _ hj
  obtain ⟨a, ha⟩ := key m
  have hcoeff := congrArg (coeff (j + 1)) ha
  rw [coeff_succ_mul_of_lt hjlt, coeff_C_mul, h0] at hcoeff
  refine hm ⟨coeff (j + 1) a * u - coeff (j + 1) c * b m * u, mul_left_cancel₀ (hd m) ?_⟩
  linear_combination (b m * u) * hcoeff - coeff j c * h1 m

end Engine

/-! ## N-2 from an algebraically closed fraction field -/

/-- An integrally closed domain whose fraction field is algebraically closed is N-2: every finite
extension of the fraction field is trivial, so the integral closure is `⊥`. -/
theorem P_138_of_isAlgClosed_fractionRing (R : Type u) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsAlgClosed (FractionRing R)] : P_138.left R := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro L _ _ _ _ hfd
  have : Algebra.IsIntegral (FractionRing R) L := Algebra.IsIntegral.of_finite _ _
  have hsurj := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := FractionRing R) (K := L)).2
  have hbot : integralClosure R L = ⊥ := by
    refine eq_bot_iff.2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := hsurj x
    have hy : IsIntegral R y :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom R (FractionRing R) L)
        (algebraMap (FractionRing R) L).injective).1 hx
    obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hy
    exact ⟨z, IsScalarTower.algebraMap_apply R (FractionRing R) L z⟩
  rw [hbot]
  exact Subalgebra.finite_bot

/-! ## The dominating valuation ring `W` -/

open R_100099

/-- `L = ` an algebraic closure of `Frac V = R_100099.K`. -/
abbrev L : Type u := AlgebraicClosure K.{u}

/-- `V ↪ K ↪ L`. -/
def ι : V.{u} →+* L.{u} := (algebraMap K.{u} L.{u}).comp V.{u}.subtype

theorem ι_injective : Function.Injective ι.{u} :=
  (algebraMap K.{u} L.{u}).injective.comp Subtype.val_injective

theorem exists_W : ∃ (W : ValuationSubring L.{u}) (h : ∀ x, ι x ∈ W.toSubring),
    IsLocalHom (ι.{u}.codRestrict W.toSubring h) :=
  IsLocalRing.exists_factor_valuationRing ι.{u}

/-- **The witness.**  A valuation subring of `L` dominating `V`. -/
def W : ValuationSubring L.{u} := exists_W.{u}.choose

end R_100220

/-- **R_100220**: a valuation ring of `(Frac V)^alg` dominating the rank-`ω` valuation ring `V`. -/
abbrev R_100220.{u} : Type u := R_100220.W.{u}

namespace R_100220

open PowerSeries R_100099

universe u

theorem ι_mem (x : V.{u}) : ι x ∈ W.{u}.toSubring := exists_W.{u}.choose_spec.choose x

/-- `V → W`. -/
def ιW : V.{u} →+* W.{u} := ι.{u}.codRestrict W.{u}.toSubring ι_mem

instance : IsLocalHom ιW.{u} := exists_W.{u}.choose_spec.choose_spec

@[simp] theorem coe_ιW (x : V.{u}) : ((ιW x : W.{u}) : L.{u}) = algebraMap K L (x : K.{u}) := rfl

theorem ιW_injective : Function.Injective ιW.{u} := fun _ _ h =>
  ι_injective (congrArg Subtype.val h)

/-- **Domination gives `W ∩ K = V`.** -/
theorem mem_V_of_mem_W {x : K.{u}} (hx : algebraMap K.{u} L.{u} x ∈ W.{u}) : x ∈ V.{u} := by
  by_contra hxV
  have hx0 : x ≠ 0 := by rintro rfl; exact hxV V.zero_mem
  have hinv : x⁻¹ ∈ V.{u} := (V.{u}.mem_or_inv_mem x).resolve_left hxV
  have hu : IsUnit (ιW (⟨x⁻¹, hinv⟩ : V.{u})) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap K.{u} L.{u} x, hx⟩, Subtype.ext ?_⟩
    simp [hx0]
  obtain ⟨z, hz⟩ := (isUnit_of_map_unit ιW.{u} _ hu).exists_right_inv
  have hz' : x⁻¹ * (z : K.{u}) = 1 := congrArg Subtype.val hz
  have : (z : K.{u}) = x := by
    rw [← one_mul (z : K.{u}), ← mul_inv_cancel₀ hx0, mul_assoc, hz', mul_one]
  exact hxV (this ▸ z.property)

/-- `bₘ = t^{εₘ}` in `W`. -/
def bW (m : ℕ) : W.{u} := ιW (R_100099.bb.{u} m)

/-- The valuation-theoretic core: if `wv(a) = wv(c)^k` with `k ≥ 1`, `0 ≠ a ∈ K`, then `c` is not
divisible by every `bₘ`. -/
theorem not_forall_dvd_of_pow {c : W.{u}} {a : K.{u}} (ha : a ≠ 0) {k : ℕ} (hk : k ≠ 0)
    (heq : W.{u}.valuation (algebraMap K.{u} L.{u} a) = W.{u}.valuation (c : L.{u}) ^ k)
    (hall : ∀ m, bW.{u} m ∣ c) : False := by
  have hmem : ∀ m, a * (T (eps m) 1)⁻¹ ∈ V.{u} := by
    intro m
    obtain ⟨e, he⟩ := hall m
    have hb : ((bW.{u} m : W.{u}) : L.{u}) = algebraMap K.{u} L.{u} (T (eps m) 1) := rfl
    have hT : (T.{u} (eps m) 1) ≠ 0 := T_ne_zero _ one_ne_zero
    have hbv : W.{u}.valuation ((bW.{u} m : W.{u}) : L.{u}) ≤ 1 := W.{u}.valuation_le_one _
    have hcv : W.{u}.valuation (c : L.{u}) ≤ W.{u}.valuation ((bW.{u} m : W.{u}) : L.{u}) := by
      rw [he]
      push_cast
      rw [map_mul]
      calc _ = W.{u}.valuation ((bW.{u} m : W.{u}) : L.{u}) * 1 := (mul_one _).symm
        _ ≥ _ := by gcongr; exact W.{u}.valuation_le_one e
    have hkv : W.{u}.valuation (c : L.{u}) ^ k ≤ W.{u}.valuation ((bW.{u} m : W.{u}) : L.{u}) := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [pow_succ]
      calc _ ≤ 1 * W.{u}.valuation ((bW.{u} m : W.{u}) : L.{u}) := by
            gcongr
            · exact pow_le_one' (hcv.trans hbv) _
        _ = _ := one_mul _
    apply mem_V_of_mem_W
    rw [← W.{u}.valuation_le_one_iff, map_mul, map_inv₀, ← hb, map_mul, map_inv₀, heq]
    have hb0 : W.{u}.valuation ((bW.{u} m : W.{u}) : L.{u}) ≠ 0 := by
      rw [Valuation.ne_zero_iff, hb, map_ne_zero_iff _ (algebraMap K.{u} L.{u}).injective]
      exact hT
    calc _ ≤ W.{u}.valuation ((bW.{u} m : W.{u}) : L.{u}) *
          (W.{u}.valuation ((bW.{u} m : W.{u}) : L.{u}))⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hb0
  obtain ⟨m, hm⟩ := exists_gt_support a.order
  have hT : (T.{u} (eps m) 1) ≠ 0 := T_ne_zero _ one_ne_zero
  have h1 : (0 : WithTop Γ) ≤ v.{u} (a * (T (eps m) 1)⁻¹) := hmem m
  have h2 : v.{u} a = v.{u} (a * (T (eps m) 1)⁻¹) + ((eps m : Γ) : WithTop Γ) := by
    rw [← v_T (eps m) one_ne_zero, ← AddValuation.map_mul, mul_assoc, inv_mul_cancel₀ hT,
      mul_one]
  have h3 : ((eps m : Γ) : WithTop Γ) ≤ ((a.order : Γ) : WithTop Γ) := by
    rw [← HahnSeries.addVal_apply_of_ne ha]
    change _ ≤ v.{u} a
    rw [h2]
    calc ((eps m : Γ) : WithTop Γ) = 0 + ((eps m : Γ) : WithTop Γ) := (zero_add _).symm
      _ ≤ _ := by gcongr
  exact absurd hm (not_lt.2 (sub_nonneg.2 (WithTop.coe_le_coe.1 h3)))

/-- **`⋂ₘ bₘ·W = 0`.**  A nonzero `c ∈ W` is algebraic over `K`; in an algebraic relation
`Σ pᵢcⁱ = 0` the largest `W`-value of a monomial is attained at two indices `i > j`, so
`wv(cⁱ⁻ʲ) = wv(pⱼ/pᵢ)` and `not_forall_dvd_of_pow` applies. -/
theorem exists_not_dvd (c : W.{u}) (hc : c ≠ 0) : ∃ m, ¬ bW.{u} m ∣ c := by
  classical
  by_contra hall
  push Not at hall
  have hcL : (c : L.{u}) ≠ 0 := fun h => hc (Subtype.ext h)
  obtain ⟨p, hp0, hpc⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K.{u}) (c : L.{u})
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hpc
  set wv := W.{u}.valuation
  set f : ℕ → L.{u} := fun i => algebraMap K.{u} L.{u} (p.coeff i) * (c : L.{u}) ^ i with hf
  have hf0 : ∀ i ∈ p.support, wv (f i) ≠ 0 := by
    intro i hi
    rw [Valuation.ne_zero_iff]
    refine mul_ne_zero ?_ (pow_ne_zero _ hcL)
    rw [map_ne_zero_iff _ (algebraMap K.{u} L.{u}).injective]
    exact Polynomial.mem_support_iff.1 hi
  obtain ⟨j, hj, hjmax⟩ := p.support.exists_max_image (fun i => wv (f i))
    (Polynomial.nonempty_support_iff.2 hp0)
  obtain ⟨i, hi, hij, heq⟩ : ∃ i ∈ p.support, i ≠ j ∧ wv (f i) = wv (f j) := by
    by_contra hno
    push Not at hno
    have := Valuation.map_sum_eq_of_lt wv hj (f := f) fun i hi =>
      lt_of_le_of_ne (hjmax i (Finset.mem_sdiff.1 hi).1)
        (hno i (Finset.mem_sdiff.1 hi).1 (by simpa using (Finset.mem_sdiff.1 hi).2))
    rw [hpc, map_zero] at this
    exact hf0 j hj this.symm
  -- from `wv(f i) = wv(f j)` with `j < i`, extract `wv(pⱼ/pᵢ) = wv(c)^(i-j)`
  have aux : ∀ i j, i ∈ p.support → j ∈ p.support → j < i → wv (f i) = wv (f j) → False := by
    intro i j hi hj hji heq
    have hpi : p.coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
    have hpj : p.coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
    refine not_forall_dvd_of_pow (a := p.coeff j / p.coeff i) (div_ne_zero hpj hpi)
      (k := i - j) (by omega) ?_ hall
    have hcj : wv (c : L.{u}) ^ j ≠ 0 := pow_ne_zero _ (by rwa [Valuation.ne_zero_iff])
    have hpiv : wv (algebraMap K.{u} L.{u} (p.coeff i)) ≠ 0 := by
      rw [Valuation.ne_zero_iff, map_ne_zero_iff _ (algebraMap K.{u} L.{u}).injective]
      exact hpi
    simp only [hf, map_mul, map_pow] at heq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hji
    change wv _ = wv _ ^ _
    rw [show j + k + 1 - j = k + 1 by omega, map_div₀, map_div₀, div_eq_iff hpiv]
    refine mul_right_cancel₀ hcj ?_
    rw [← heq, show j + k + 1 = (k + 1) + j by omega, pow_add]
    ac_rfl
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux j i hj hi h heq.symm
  · exact aux i j hi hj h heq

/-! ## `W` is N-2 -/

instance : IsAlgClosed (FractionRing W.{u}) :=
  IsAlgClosed.of_ringEquiv L.{u} _ (FractionRing.algEquiv W.{u} L.{u}).symm.toRingEquiv

/-! ## `W⟦X⟧` is not N-1 -/

/-- The unit `2 ∈ V`. -/
def two : V.{u} := ⟨T 0 2, T_mem_V le_rfl _⟩

theorem wc_zero_eq (m : ℕ) : R_100099.wc.{u} m 0 = R_100099.dd m * R_100099.bb m := by
  refine Subtype.ext ?_
  simp only [R_100099.coe_wc, MulMemClass.coe_mul, R_100099.coe_dd,
    R_100099.coe_bb, T_mul_T, R_100099.gam_zero, mul_one]
  congr 1
  simp [R_100099.wexp]

theorem wc_one_eq (m : ℕ) :
    R_100099.wc.{u} m 1 * R_100099.bb m * two = R_100099.dd m := by
  refine Subtype.ext ?_
  simp only [R_100099.coe_wc, MulMemClass.coe_mul, R_100099.coe_dd,
    R_100099.coe_bb, two, T_mul_T, R_100099.gam_one]
  congr 1
  · simp only [R_100099.wexp]
    norm_num
  · norm_num

/-- **`W⟦X⟧` is not N-1**: the image in `W⟦X⟧` of the escaping family `w̃ₘ` has no common
denominator, because `⋂ₘ bₘ·W = 0` (`exists_not_dvd`). -/
theorem not_module_finite_integralClosure_W :
    ¬ Module.Finite R_100220.{u}⟦X⟧
      (integralClosure R_100220.{u}⟦X⟧ (FractionRing R_100220.{u}⟦X⟧)) := by
  refine not_finite_of_escaping (fun m => PowerSeries.map ιW (R_100099.wt m))
    (fun m => ιW (R_100099.dd m)) (fun m => bW m) (ιW two) (fun m => ?_) (fun m => ?_)
    (fun m => ?_) (fun m => ?_) exists_not_dvd
  · rw [← map_mul, R_100099.wt_sq]
    simp [bW]
  · exact fun h => R_100099.dd_ne_zero m (ιW_injective (h.trans (map_zero _).symm))
  · rw [coeff_map, R_100099.coeff_wt, wc_zero_eq, map_mul]
    rfl
  · rw [coeff_map, R_100099.coeff_wt, bW, ← map_mul, ← map_mul, wc_one_eq]

end R_100220

/-- **`W` is N-2**: integrally closed with algebraically closed fraction field. -/
theorem P_138_R_100220.{u} : P_138 R_100220.{u} :=
  R_100220.P_138_of_isAlgClosed_fractionRing R_100220.{u}

end DartLean
