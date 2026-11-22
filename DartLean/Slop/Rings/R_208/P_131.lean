module

public import DartLean.Slop.Rings.R_208.P_141
public import DartLean.Slop.Rings.R_208.PiValuationNotCatenaryUnit

@[expose] public section

open Polynomial

namespace DartLean

/-! # `RING_000208` is not catenary (`PROP_000131`, **lacks**)

`R ↠ V = ∏_𝒰 ℚ[x]` (`R_208.J1.ψ`: kill every `yᵢ`, then pass to the ultraproduct).  In `V`, with
`π = x`, the primes `Q_e = {a | ∀ n, n·eᵢ ≤ ord_x(aᵢ) 𝒰-a.e.}` give `Q_h < Q_1` with no saturated
chain between them: primes below `Q_1` are totally ordered because any two polynomials become
comparable for divisibility after multiplying one by a polynomial prime to `x`
(`x^k a' ∣ x^l b' · a'` for `k ≤ l`) — the valuation ring `V_M` of the write-up, without
localizing (`PiValCat.exists_noCover_ultra'`).  The obstruction pulls back along `ψ`
(`noCover_comap`). -/

namespace R_208

open R_208.J1

theorem X_prime (n : ℕ) : Prime ((fun _ : ℕ => (X : Polynomial ℚ)) n) := Polynomial.prime_X

theorem X_fin (n : ℕ) (a : A n) (ha : a ≠ 0) :
    FiniteMultiplicity ((fun _ : ℕ => (X : Polynomial ℚ)) n) a :=
  FiniteMultiplicity.of_prime_left Polynomial.prime_X ha

theorem hval (n : ℕ) (a b : A n) :
    ∃ u, ¬ (fun _ : ℕ => (X : Polynomial ℚ)) n ∣ u ∧ (a ∣ b * u ∨ b ∣ a * u) := by
  have h1 : ¬ (X : Polynomial ℚ) ∣ 1 := fun h => Polynomial.not_isUnit_X (isUnit_of_dvd_one h)
  by_cases ha : a = 0
  · exact ⟨1, h1, Or.inr (by rw [ha, zero_mul]; exact dvd_zero _)⟩
  by_cases hb : b = 0
  · exact ⟨1, h1, Or.inl (by rw [hb, zero_mul]; exact dvd_zero _)⟩
  obtain ⟨a', ha', hna⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd a ha 0
  obtain ⟨b', hb', hnb⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd b hb 0
  simp only [map_zero, sub_zero] at ha' hb' hna hnb
  set k := a.rootMultiplicity 0
  set l := b.rootMultiplicity 0
  rcases le_total k l with hkl | hlk
  · refine ⟨a', hna, Or.inl ⟨X ^ (l - k) * b', ?_⟩⟩
    rw [hb', ha']
    conv_lhs => rw [show l = k + (l - k) by omega, pow_add]
    ring
  · refine ⟨b', hnb, Or.inr ⟨X ^ (k - l) * a', ?_⟩⟩
    rw [hb', ha']
    conv_lhs => rw [show k = l + (k - l) by omega, pow_add]
    ring

end R_208

open R_208.J1 R_208 in
/-- **`RING_000208` is not catenary.** -/
@[dart_ring_property]
theorem not_P_131_R_208 : ¬ P_131 R_208 := by
  rintro ⟨_, hcat⟩
  obtain ⟨p, q, hpq, h⟩ := PiValCat.exists_noCover_ultra' (A := A) (fun _ => X) DartLean.PiIntJ1.Uf X_prime
    X_fin hval (h := id) tail
  obtain ⟨hpq', h'⟩ := noCover_comap ψ ψ_surjective hpq h
  exact not_isCatenaryOrder_of_noCover hpq' h' hcat

end DartLean
