module

public import DartLean.RingProperties.P_114.Def
public import DartLean.Slop.Rings.R_138.Zeta

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # `RING_000138` is not a UFD

Nishimura's `A` (Example 2.5 with `K₀ = ℚ`, `n = 3`, `F(Z₁,Z₂) = Z₁Z₂`) is a normal Noetherian
local domain that is **not** factorial.  The obstruction is the relation `F`: with
`p₁ = z₁ + z₂ + z₃` (Heitmann's first `p`, so `q₁ = p₁`),

  `z₁z₂ ≡ z_{1,1}z_{2,1} = q₁·α₁ (mod p₁)`, hence `p₁ ∣ z₁z₂` in `A`

(`p_dvd_za_mul_za_138`).  In a UFD this forces either a non-unit common divisor of `p₁` and
`z₁`, or `p₁ ∣ z₂`.  Both contradict `dim_K 𝔪/𝔪² = 3`, in the transported form
`exists_coeff_relation_A_138`: an identity `λ = v·μ` between `S`-linear forms `λ, μ` in
`z₁,z₂,z₃` (with `v ∈ A`) forces the coefficient vector of `λ` to be proportional to that of
`μ` modulo `N`, up to a factor `u ∉ N`.

* A non-unit `y` with `y ∣ z₁` and `y ∣ p₁`: write `z₁ = y·u`.  If `u ∈ 𝔪` then `z₁ ∈ 𝔪²`; if
  `u` is a unit then `p₁ = z₁·v`, and `(1,1,1)` is not proportional to `(1,0,0)`.
* `p₁ ∣ z₂`: `z₂ = p₁·v`, and `(0,1,0)` is not proportional to `(1,1,1)`.

On the completion this is visible directly: `Â ≅ K[[ζ₁,ζ₂,ζ₃]]/(ζ₁ζ₂)`, and `p₁Â` is the
intersection of the two non-principal height-one primes `(ζ₁, p₁)Â` and `(ζ₂, p₁)Â`. -/

/-- `p₁ = q₁ = z₁ + z₂ + z₃` divides `z₁z₂` in `A`: `z₁z₂ ≡ z_{1,1}z_{2,1} = q₁α₁ (mod q₁)`. -/
theorem p_dvd_za_mul_za_138 :
    toA_138 (q_138 0) ∣ toA_138 (za_138 0 * za_138 1) := by
  have hG : toA_138 (G_138 1) = toA_138 (q_138 0) *
      algebraMap Bsub_138 R_138 ⟨alpha_138 0, alpha_mem_Bsub_138 0⟩ := by
    rw [toA_138_apply, toB_G_succ_138 0, pow_one, map_mul, ← toA_138_apply]
  have he : za_138 0 * za_138 1 = G_138 1 - q_138 0 *
      (aa_138 0 0 * za_138 1 + aa_138 1 0 * za_138 0 + aa_138 0 0 * aa_138 1 0 * q_138 0) := by
    simp only [G_138, F_138, zz_138_succ, zz_138_zero, zero_add, pow_one]
    ring
  rw [he, map_sub, hG, map_mul]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)

/-- An identity `λ = v·μ` in `A` between `S`-linear forms with coefficient vectors `c` and `d`
forces `u·c ≡ w·d (mod N)` with `u ∉ N`. -/
theorem exists_coeff_relation_of_eq_mul_138 {c d : Fin 3 → S_138} {v : R_138}
    (h : toA_138 (∑ j, c j * za_138 j) = v * toA_138 (∑ j, d j * za_138 j)) :
    ∃ u w : S_138, u ∉ N_138 ∧ ∀ i, u * c i - w * d i ∈ N_138 :=
  exists_coeff_relation_A_138 (by rw [h, sub_self]; exact zero_mem _)

theorem sum_za_eq_za_138 (i : Fin 3) :
    ∑ j, (if j = i then (1 : S_138) else 0) * za_138 j = za_138 i := by
  simp

theorem sum_za_eq_q_138 : ∑ j, (fun _ => (1 : S_138)) j * za_138 j = q_138 0 := by
  simp [DartLean.q_138_zero_eq', Fin.sum_univ_three]

/-- **`RING_000138` is not a unique factorization domain** (`PROP_000114`), for Nishimura's
Example 2.5 with `F(Z₁,Z₂) = Z₁Z₂`: `p₁ = z₁ + z₂ + z₃` divides `z₁z₂` but shares no non-unit
factor with `z₁` and does not divide `z₂`. -/
@[dart_ring_property]
theorem not_P_114_R_138 : ¬ P_114 R_138 := by
  classical
  rintro ⟨_, _, hufm⟩
  have hdvd : toA_138 (q_138 0) ∣ toA_138 (za_138 0) * toA_138 (za_138 1) := by
    rw [← map_mul]; exact p_dvd_za_mul_za_138
  obtain ⟨y, w, hy, hw, hyw⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
  by_cases hyu : IsUnit y
  · -- `p₁ ∣ z₂`
    obtain ⟨v, hv⟩ : toA_138 (q_138 0) ∣ toA_138 (za_138 1) := by
      rw [hyw]; exact hyu.mul_left_dvd.2 hw
    have h := exists_coeff_relation_of_eq_mul_138 (c := fun j => if j = 1 then 1 else 0)
      (d := fun _ => 1) (v := v) (by rw [sum_za_eq_za_138, sum_za_eq_q_138, hv, mul_comm])
    obtain ⟨u, w', hu, hrel⟩ := h
    have h0 := hrel 0
    have h1 := hrel 1
    simp only [Fin.isValue, zero_ne_one, ite_false, mul_zero, zero_sub, mul_one, ite_true]
      at h0 h1
    have hw' : w' ∈ N_138 := by simpa using h0
    exact hu (by simpa using N_138.add_mem h1 hw')
  · -- a non-unit common divisor `y` of `p₁` and `z₁`
    obtain ⟨u, hu⟩ := hy
    have hym : y ∈ IsLocalRing.maximalIdeal R_138 := hyu
    by_cases huu : IsUnit u
    · obtain ⟨v, hv⟩ : toA_138 (za_138 0) ∣ toA_138 (q_138 0) := by
        rw [hu, hyw]
        exact huu.mul_right_dvd.2 (dvd_mul_right _ _)
      obtain ⟨u', w', hu', hrel⟩ := exists_coeff_relation_of_eq_mul_138 (c := fun _ => 1)
        (d := fun j => if j = 0 then 1 else 0) (v := v)
        (by rw [sum_za_eq_za_138, sum_za_eq_q_138, hv, mul_comm])
      have h1 := hrel 1
      simp only [Fin.isValue, one_ne_zero, ite_false, mul_one, mul_zero, sub_zero] at h1
      exact hu' h1
    · have hum : u ∈ IsLocalRing.maximalIdeal R_138 := huu
      obtain ⟨u', w', hu', hrel⟩ := exists_coeff_relation_A_138
        (c := fun j => if j = 0 then 1 else 0) (d := fun _ => 0) (v := 0) (by
          rw [sum_za_eq_za_138, zero_mul, sub_zero, hu, pow_two]
          exact Ideal.mul_mem_mul hym hum)
      have h0 := hrel 0
      simp only [ite_true, mul_one, mul_zero, sub_zero] at h0
      exact hu' h0

end DartLean
