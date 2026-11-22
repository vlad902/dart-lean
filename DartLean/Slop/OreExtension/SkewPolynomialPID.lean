module

public import Mathlib.Algebra.Polynomial.Div
public import DartLean.Slop.Divisibility.PrincipalIdealOfLeftDiv

/-! # Skew polynomials over a division ring are left PIDs

Skew polynomial ring over a division ring is a left PID. (The general
`isPrincipalIdealRing_of_leftDiv` lives in `Divisibility/PrincipalIdealOfLeftDiv.lean`.)
-/

@[expose] public section

namespace DartLean

open Polynomial



/-- Division with remainder in `D[X]` for `D` a (possibly noncommutative) division ring, with the
quotient written on the *left*: `p = d * g + r` with `deg r < deg g`.

This is the mirror image of Mathlib's `Polynomial.divByMonic`/`modByMonic`, which produce
`p = q * (p /ₘ q) + p %ₘ q` (quotient on the right); we work with it directly rather than
through `Dᵐᵒᵖ[X] ≃+* D[X]ᵐᵒᵖ`. The usual long-division step works verbatim without
commutativity: `leadingCoeff (z * g) = leadingCoeff z * leadingCoeff g` needs only
`NoZeroDivisors`, so `z = C (p.leadingCoeff * g.leadingCoeff⁻¹) * X ^ (p.natDegree - g.natDegree)`
cancels the leading term of `p`. -/
theorem _root_.Polynomial.exists_leftDiv {D : Type*} [DivisionRing D] (g : D[X]) (hg : g ≠ 0) (p : D[X]) :
    ∃ d r : D[X], p = d * g + r ∧ r.degree < g.degree := by
  have hgb : (⊥ : WithBot ℕ) < g.degree := bot_lt_iff_ne_bot.2 fun h => hg (degree_eq_bot.1 h)
  suffices H : ∀ (n : ℕ) (p : D[X]), p.degree < (n : WithBot ℕ) →
      ∃ d r : D[X], p = d * g + r ∧ r.degree < g.degree by
    exact H (p.natDegree + 1) p
      (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_self _))
  intro n
  induction n with
  | zero =>
    intro p hp
    rw [Nat.cast_zero, Nat.WithBot.lt_zero_iff, degree_eq_bot] at hp
    exact ⟨0, 0, by simp [hp], by simpa using hgb⟩
  | succ n ih =>
    intro p hp
    by_cases hlt : p.degree < g.degree
    · exact ⟨0, p, by simp, hlt⟩
    rw [not_lt] at hlt
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp only [degree_zero] at hlt
      exact absurd (le_bot_iff.1 hlt) hgb.ne'
    have hlcp : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp0
    have hlcg : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hg
    have hc : p.leadingCoeff * g.leadingCoeff⁻¹ ≠ 0 := mul_ne_zero hlcp (inv_ne_zero hlcg)
    set z : D[X] := C (p.leadingCoeff * g.leadingCoeff⁻¹) * X ^ (p.natDegree - g.natDegree) with hz
    have hzdeg : z.degree = ((p.natDegree - g.natDegree : ℕ) : WithBot ℕ) := by
      rw [hz, degree_C_mul_X_pow _ hc]
    have hnd : g.natDegree ≤ p.natDegree := natDegree_le_natDegree hlt
    have hzg : (z * g).degree = p.degree := by
      rw [degree_mul, hzdeg, degree_eq_natDegree hg, degree_eq_natDegree hp0,
        ← Nat.cast_add, Nat.sub_add_cancel hnd]
    have hzglc : (z * g).leadingCoeff = p.leadingCoeff := by
      rw [leadingCoeff_mul, hz, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one,
        inv_mul_cancel_right₀ hlcg]
    have hsub : (p - z * g).degree < p.degree := degree_sub_lt_left hzg.symm hp0 hzglc.symm
    have hpn : p.degree ≤ (n : WithBot ℕ) := by
      rw [degree_eq_natDegree hp0] at hp ⊢
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hp)
    obtain ⟨d, r, hdr, hrdeg⟩ := ih (p - z * g) (lt_of_lt_of_le hsub hpn)
    exact ⟨z + d, r, by rw [add_mul, add_assoc, ← hdr]; abel, hrdeg⟩

/-- Division with remainder in `D[X]` with the quotient written on the *right*:
`p = g * d + r`. This direction is Mathlib's `Polynomial.modByMonic_add_div` (stated for any
`[Ring R]`) after rescaling `g` by the inverse of its leading coefficient to make it monic. -/
theorem _root_.Polynomial.exists_rightDiv {D : Type*} [DivisionRing D] (g : D[X]) (hg : g ≠ 0) (p : D[X]) :
    ∃ d r : D[X], p = g * d + r ∧ r.degree < g.degree := by
  have hc0 : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hg
  have hmon : (g * C g.leadingCoeff⁻¹).Monic := by
    unfold Polynomial.Monic
    rw [leadingCoeff_mul, leadingCoeff_C, mul_inv_cancel₀ hc0]
  have hdeg : (g * C g.leadingCoeff⁻¹).degree = g.degree := by
    rw [degree_mul, degree_C (inv_ne_zero hc0), add_zero]
  refine ⟨C g.leadingCoeff⁻¹ * (p /ₘ (g * C g.leadingCoeff⁻¹)), p %ₘ (g * C g.leadingCoeff⁻¹),
    ?_, ?_⟩
  · rw [← mul_assoc, add_comm]
    exact (modByMonic_add_div p _).symm
  · rw [← hdeg]; exact degree_modByMonic_lt p hmon

/-- `D[X]` is a left principal ideal ring for any (possibly noncommutative) division ring `D`. -/
theorem _root_.Polynomial.isPrincipalIdealRing (D : Type*) [DivisionRing D] :
    IsPrincipalIdealRing D[X] := by
  classical
  refine isPrincipalIdealRing_of_leftDiv Polynomial.natDegree fun g hg p => ?_
  obtain ⟨d, r, hpr, hrd⟩ := Polynomial.exists_leftDiv g hg p
  exact ⟨d, r, hpr, if hr0 : r = 0 then Or.inl hr0 else Or.inr (natDegree_lt_natDegree hr0 hrd)⟩

/-- `D[X]` is also a *right* principal ideal ring, i.e. `D[X]ᵐᵒᵖ` is a left principal ideal ring. -/
theorem _root_.Polynomial.isPrincipalIdealRing_op (D : Type*) [DivisionRing D] :
    IsPrincipalIdealRing D[X]ᵐᵒᵖ := by
  refine isPrincipalIdealRing_of_leftDiv (fun x => (MulOpposite.unop x).natDegree)
    fun g hg p => ?_
  have hg0 : MulOpposite.unop g ≠ 0 := fun h => hg (MulOpposite.unop_injective h)
  obtain ⟨d, r, hpr, hrd⟩ :=
    Polynomial.exists_rightDiv (MulOpposite.unop g) hg0 (MulOpposite.unop p)
  refine ⟨MulOpposite.op d, MulOpposite.op r, MulOpposite.unop_injective (by simpa using hpr), ?_⟩
  by_cases hr0 : r = 0
  · exact Or.inl (by simp [hr0])
  · exact Or.inr (by simpa using natDegree_lt_natDegree hr0 hrd)

end DartLean
