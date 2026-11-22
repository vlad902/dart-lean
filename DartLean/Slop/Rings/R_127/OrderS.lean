module

public import DartLean.Slop.Rings.R_127.TotalOrder
public import DartLean.Slop.Rings.R_127.ModXRational

@[expose] public section

namespace DartLean

universe u

/-! # `𝔪_Sᴺ = (x, y)ᴺK[[x, y]] ∩ S` for `RING_000127`

`R_127.Ord.mem_pow_of_hasOrd`: if `s ∈ S` has `toA s ∈ (x, y)ᴺ` (`HasOrd N`), then `s ∈ 𝔪_Sᴺ`.
Induction on `N`: modulo `x`, `toA s` is a rational power series `p/q` (`R_127.isRat_toA`)
of `y`-order `≥ N + 1`, so `y^{N+1} ∣ p`; then `s·q(y) − y^{N+1}p'(y)` dies modulo `x` in
`K⟦x⟧⟦y⟧`, hence is `x·s₁` in `S` (`R_127.N.xS_dvd_of_xA_dvd`), and `s₁` has order `≥ N`
(cancel `x`, of order `1`). -/

namespace R_127.Ord

open Polynomial R_127.N IsLocalRing

variable (prm : R_127.Param.{u})

/-- A polynomial in `y`, as an element of `S`. -/
noncomputable def polyS (p : (R_127k prm)[X]) : S_127 prm :=
  algebraMap (R_127T prm) (S_127 prm) ⟨aeval (R_127.Core.yA _) p, aeval_yA_mem prm.w p⟩

/-- `S → K⟦y⟧`, `x ↦ 0`. -/
noncomputable def ρ : S_127 prm →+* PowerSeries (R_127k prm) := (modX _).comp (toA prm)

theorem ρ_polyS (p : (R_127k prm)[X]) : ρ prm (polyS prm p) = (p : PowerSeries _) := by
  have := congrArg (fun f => f p) (modX_comp_aeval_yA (k := R_127k prm))
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at this
  rw [ρ, RingHom.comp_apply, polyS, toA_algebraMap]
  exact this

theorem ρ_yS : ρ prm (yS prm) = PowerSeries.X := by
  simp [ρ, toA_yS, R_127.Core.yA]

theorem isUnit_polyS {q : (R_127k prm)[X]} (hq : q.coeff 0 ≠ 0) : IsUnit (polyS prm q) := by
  have hqI : (⟨aeval (R_127.Core.yA _) q, aeval_yA_mem prm.w q⟩ : R_127T prm) ∉ I_127 prm := by
    rw [mem_I_iff]
    change R_127.Core.aug _ (aeval _ q) ≠ 0
    rw [aug_aeval_yA]; exact hq
  exact IsLocalization.map_units (S_127 prm) (⟨_, hqI⟩ : (I_127 prm).primeCompl)

theorem hasOrd_pow {a : R_127.Core.A (R_127k prm)} (ha : HasOrd 1 a) (n : ℕ) : HasOrd n (a ^ n) := by
  induction n with
  | zero => exact fun i j h => absurd h (by omega)
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem maximalIdeal_le_comap : maximalIdeal (S_127 prm) ≤ (JI (R_127k prm) 1).comap (toA prm) := by
  rw [maximalIdeal_eq_span, Ideal.span_le]
  rintro _ (rfl | rfl)
  · change HasOrd 1 (toA prm (xS prm)); rw [toA_xS]; exact hasOrd_xA
  · change HasOrd 1 (toA prm (yS prm)); rw [toA_yS]; exact hasOrd_yA

/-- `toA (𝔪_Sᴺ) ⊆ (x, y)ᴺ`. -/
theorem hasOrd_toA_of_mem {n : ℕ} {s : S_127 prm} (hs : s ∈ maximalIdeal (S_127 prm) ^ n) :
    HasOrd n (toA prm s) := by
  have h1 : maximalIdeal (S_127 prm) ^ n ≤ ((JI (R_127k prm) 1) ^ n).comap (toA prm) :=
    (Ideal.pow_right_mono (maximalIdeal_le_comap prm) n).trans (Ideal.le_comap_pow _ n)
  exact JI_pow_le n (h1 hs)

/-- **`(x, y)ᴺK[[x, y]] ∩ S = 𝔪_Sᴺ`.** -/
theorem mem_pow_of_hasOrd (N : ℕ) :
    ∀ s : S_127 prm, HasOrd N (toA prm s) → s ∈ maximalIdeal (S_127 prm) ^ N := by
  induction N with
  | zero => intro s _; simp
  | succ N ih =>
    intro s hs
    obtain ⟨p, q, hq0, hpq⟩ := R_127.isRat_toA prm s
    have hf : ∀ j < N + 1, PowerSeries.coeff j (ρ prm s) = 0 := fun j hj => by
      rw [ρ, RingHom.comp_apply, PowerSeries.coeff_map]
      exact hs.coeff_zero hj
    have hp : X ^ (N + 1) ∣ p := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      have := congrArg (PowerSeries.coeff d) hpq
      rw [Polynomial.coeff_coe] at this
      rw [← this, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ij hij => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      have := hf ij.2 (by omega)
      change _ * PowerSeries.coeff ij.2 (ρ prm s) = 0
      rw [this, mul_zero]
    obtain ⟨p', rfl⟩ := hp
    have hker : xS prm ∣ s * polyS prm q - yS prm ^ (N + 1) * polyS prm p' := by
      apply xS_dvd_of_xA_dvd
      rw [xA_dvd_iff]
      change ρ prm _ = 0
      have hpq' : (q : PowerSeries (R_127k prm)) * ρ prm s = ((X ^ (N + 1) * p' : (R_127k prm)[X]) :
          PowerSeries (R_127k prm)) := hpq
      rw [map_sub, map_mul, map_mul, map_pow, ρ_polyS, ρ_polyS, ρ_yS, mul_comm, hpq']
      simp
    obtain ⟨s1, hs1⟩ := hker
    have hQ : HasOrd (N + 1) (toA prm (s * polyS prm q)) := by
      rw [map_mul, mul_comm]; exact hs.mul_left _
    have hY : HasOrd (N + 1) (toA prm (yS prm ^ (N + 1) * polyS prm p')) := by
      rw [map_mul, mul_comm, map_pow, toA_yS]
      exact (hasOrd_pow prm hasOrd_yA (N + 1)).mul_left _
    have hord : HasOrd (N + 1) (toA prm s1 * R_127.Core.xA (R_127k prm)) := by
      have := hQ.sub hY
      rw [← map_sub, hs1, map_mul, toA_xS, mul_comm] at this
      exact this
    have h2 := ih s1 (hord.of_mul_right not_hasOrd_two_xA)
    have hsQ : s * polyS prm q ∈ maximalIdeal (S_127 prm) ^ (N + 1) := by
      have e : s * polyS prm q = yS prm ^ (N + 1) * polyS prm p' + xS prm * s1 := by
        rw [← hs1]; ring
      rw [e]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _
        (Ideal.pow_mem_pow (yS_mem_maximalIdeal prm) _)) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul (xS_mem_maximalIdeal prm) h2
    obtain ⟨u, hu⟩ := isUnit_polyS prm hq0
    have e : s = s * polyS prm q * ↑u⁻¹ := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [e]
    exact Ideal.mul_mem_right _ _ hsQ

end R_127.Ord

end DartLean
