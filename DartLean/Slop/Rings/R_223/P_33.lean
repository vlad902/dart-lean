module

public import DartLean.Slop.Rings.R_223.Entries
public import DartLean.Slop.RingProperties.P_33.Def
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

@[expose] public section

namespace DartLean

open PowerSeries R_223 R_222

/-! # `R_223 = R_222⟦X⟧` is not NI (`PROP_000033`)

Let `s = ∑_d E_{d,d+1} X^d` (each coefficient a single matrix unit, so `s ∈ R_222⟦X⟧`), and split
it into its even part `a = ∑_{d even} E_{d,d+1} X^d` and odd part `b`.  Then `a² = b² = 0`, since
`E_{d,d+1} E_{d',d'+1} ≠ 0` needs `d' = d + 1`, of the other parity.  But `s` is not nilpotent: the
`(0, m)` entry of `sᵐ` is `X^{0 + 1 + ⋯ + (m-1)} ≠ 0`.  So the nilpotent elements are not closed
under addition. -/

namespace R_223.P33

/-- The coefficients of `s` restricted to degrees `d` with `p d`. -/
noncomputable def part (p : ℕ → Prop) [DecidablePred p] : R_223 :=
  PowerSeries.mk fun d => if p d then E d (d + 1) else 0

theorem part_mul_self (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ d, p d → ¬ p (d + 1)) : part p * part p = 0 := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_mul', map_zero]
  refine Finset.sum_eq_zero fun q _ => ?_
  simp only [part, coeff_mk]
  split_ifs with h1 h2
  · rw [E_mul_E (by omega) (by omega), ite_eq_right]
    intro h
    exact hp _ h1 (h ▸ h2)
  · rw [mul_zero]
  · rw [zero_mul]
  · rw [zero_mul]

theorem ent_s (k l : ℕ) :
    ent (part fun _ => True) k l = if l = k + 1 then X ^ k else 0 := by
  rw [part, ent_mk]
  ext n
  simp only [ite_true, coeff_mk, e_E (by omega : n ≤ n + 1)]
  split_ifs with h1 h2 h2
  · rw [coeff_X_pow, ite_eq_left (h1.1.symm)]
  · omega
  · rw [coeff_X_pow, ite_eq_right fun h => h1 ⟨h.symm, by omega⟩]
  · rw [map_zero]

theorem ent_s_pow (m : ℕ) : ent ((part fun _ => True) ^ m) 0 m ≠ 0 := by
  induction m with
  | zero =>
    rw [pow_zero, ent_one, ite_eq_left rfl]
    exact one_ne_zero
  | succ m ih =>
    rw [pow_succ, ent_mul, Finset.sum_eq_single m (fun k _ hk => by
      rw [ent_s, ite_eq_right (by omega), mul_zero]) (by simp), ent_s, ite_eq_left rfl]
    exact mul_ne_zero ih (pow_ne_zero _ X_ne_zero)

theorem part_add : part Even + part (fun d => ¬ Even d) = part fun _ => True := by
  refine PowerSeries.ext fun n => ?_
  rw [map_add]
  simp only [part, coeff_mk, ite_true]
  by_cases h : Even n <;> simp [h]

end R_223.P33

open R_223.P33 in
/-- `PROP_000033` for `RING_000223`: `a = ∑_{d even} E_{d,d+1} X^d` and `b = ∑_{d odd}` are
square-zero, but `a + b` is not nilpotent. -/
@[dart_ring_property]
theorem not_P_33_R_223 : ¬ P_33 R_223 := by
  rintro ⟨hadd, -, -⟩
  have ha : IsNilpotent (part Even) :=
    ⟨2, by rw [pow_two, part_mul_self _ fun d hd h => (Nat.even_add_one.mp h) hd]⟩
  have hb : IsNilpotent (part fun d => ¬ Even d) :=
    ⟨2, by rw [pow_two, part_mul_self _ fun d hd h => h (Nat.even_add_one.mpr hd)]⟩
  obtain ⟨m, hm⟩ := hadd _ _ ha hb
  rw [part_add] at hm
  exact ent_s_pow m (by rw [hm, ent_zero])

end DartLean
