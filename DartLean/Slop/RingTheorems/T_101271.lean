module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.Annihilators.McCoyKaschQuasiDuo

@[expose] public section

universe u

namespace DartLean

/-! # `T_101271` — left Bezout ∧ right McCoy ⟹ Armendariz

**Proof** (no published source is known; the proof is this project's own).  Let
`f = ∑_{i ≤ m} aᵢ xⁱ` and `g = ∑ bⱼ xʲ` with `f g = 0`.

1. Left Bezout: `∑ R aᵢ = R d`, so `aᵢ = uᵢ d` and `d = ∑ cᵢ aᵢ`.  Put `e = ∑ cᵢ uᵢ`; then
   `e d = d`.
2. `U = ∑ uᵢ xⁱ` satisfies `f = U · d`, so `U G = 0` for `G = d g`.
3. `H = U + (1 - e) x^{m+1}` also kills `G`: `x^{m+1}(1 - e) d g = 0`.
4. If `G ≠ 0`, then `H ≠ 0` (if all `uᵢ = 0` then `e = 0` and the top coefficient is `1`), and
   right McCoy gives `r ≠ 0` with `uᵢ r = 0` and `(1 - e) r = 0`; so
   `r = ∑ cᵢ uᵢ r + (1 - e) r = 0`, a contradiction.
5. So `d bⱼ = 0` and `aᵢ bⱼ = uᵢ d bⱼ = 0`.

Abelian-ness and semicommutativity are not used.  The same-side form (left Bezout ∧ left McCoy) is false.
`T_101271_right` is the mirror (right Bezout ∧ left McCoy).
-/

namespace BezoutMcCoyArmendariz

open Polynomial

variable {R : Type u} [Ring R]

/-- **Core of T_101271.** In a left Bezout ring satisfying the right McCoy sentence, `f g = 0`
forces every `aᵢ bⱼ = 0`. -/
theorem coeff_mul_coeff_eq_zero [IsBezout R]
    (hM : ∀ {f g : R[X]}, f ≠ 0 → g ≠ 0 → f * g = 0 → ∃ r : R, r ≠ 0 ∧ ∀ i, f.coeff i * r = 0)
    (f g : R[X]) (hfg : f * g = 0) (i j : ℕ) : f.coeff i * g.coeff j = 0 := by
  nontriviality R
  set m := f.natDegree
  set I : Ideal R := Ideal.span (Set.range fun k : Fin (m + 1) => f.coeff k) with hI
  have hIfg : I.FG := Submodule.fg_span (Set.finite_range _)
  obtain ⟨d, hd⟩ := IsBezout.isPrincipal_of_FG I hIfg
  have hcoeffI : ∀ k, f.coeff k ∈ I := by
    intro k
    by_cases hk : k ≤ m
    · exact Ideal.subset_span ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]; exact I.zero_mem
  have hu : ∀ k, ∃ v : R, v * d = f.coeff k := fun k => by
    have := hcoeffI k
    rw [hd] at this
    exact Ideal.mem_span_singleton'.mp this
  choose u hu using hu
  have hdI : d ∈ I := hd ▸ Submodule.mem_span_singleton_self d
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hdI
  set e : R := ∑ k : Fin (m + 1), c k * u k with he
  have hed : (1 - e) * d = 0 := by
    have : e * d = d := by
      rw [he, Finset.sum_mul]; conv_rhs => rw [← hc]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, hu, smul_eq_mul]
    rw [sub_mul, one_mul, this, sub_self]
  set U : R[X] := ∑ k ∈ Finset.range (m + 1), monomial k (u k) with hU
  have hUc : ∀ k, U.coeff k = if k < m + 1 then u k else 0 := by
    intro k
    simp [hU, Finsupp.single_apply]
  have hfU : f = U * C d := by
    ext k
    rw [coeff_mul_C, hUc]
    split_ifs with hk
    · exact (hu k).symm
    · rw [zero_mul]; exact coeff_eq_zero_of_natDegree_lt (by omega)
  set G : R[X] := C d * g with hG
  have hUG : U * G = 0 := by rw [hG, ← mul_assoc, ← hfU, hfg]
  set H : R[X] := U + C (1 - e) * X ^ (m + 1) with hH
  have hHG : H * G = 0 := by
    have : C (1 - e) * X ^ (m + 1) * (C d * g) = C ((1 - e) * d) * (X ^ (m + 1) * g) := by
      rw [C_mul, mul_assoc, ← mul_assoc (X ^ (m + 1)), X_pow_mul (p := C d)]
      simp only [mul_assoc]
    rw [hH, add_mul, hUG, zero_add, hG, this, hed, C_0, zero_mul]
  have hHc : ∀ k, H.coeff k = U.coeff k + if k = m + 1 then 1 - e else 0 := by
    intro k
    rw [hH, coeff_add, coeff_C_mul_X_pow]
  have hG0 : G = 0 := by
    by_contra hG0
    have hH0 : H ≠ 0 := by
      intro hH0
      have hu0 : ∀ k : Fin (m + 1), u k = 0 := fun k => by
        have h := hHc k
        have hk : (k : ℕ) ≠ m + 1 := by omega
        simp only [hH0, coeff_zero, hUc, k.isLt, hk, ite_true, ite_false, add_zero] at h
        exact h.symm
      have he0 : e = 0 := by simp [he, hu0]
      have h := hHc (m + 1)
      simp [hH0, hUc, he0] at h
    obtain ⟨r, hr, hHr⟩ := hM hH0 hG0 hHG
    apply hr
    have h1 : (1 - e) * r = 0 := by
      have h := hHr (m + 1)
      simpa [hHc, hUc] using h
    have h2 : ∀ k : Fin (m + 1), u k * r = 0 := fun k => by
      have h := hHr k
      have hk : (k : ℕ) ≠ m + 1 := by omega
      simpa [hHc, hUc, k.isLt, hk] using h
    calc r = e * r + (1 - e) * r := by noncomm_ring
      _ = 0 := by
        rw [h1, add_zero, he, Finset.sum_mul]
        exact Finset.sum_eq_zero fun k _ => by rw [mul_assoc, h2, mul_zero]
  have hdb : d * g.coeff j = 0 := by
    have := congrArg (fun p : R[X] => p.coeff j) hG0
    simpa [hG] using this
  rw [← hu i, mul_assoc, hdb, mul_zero]

end BezoutMcCoyArmendariz

variable {R : Type u} [Ring R]

/-- **T_101271** (matching `T_101271/LOG.yaml`, side codes `2:67 ∧ 3:156 ⟹ 0:155`):
*left Bezout ∧ right McCoy ⟹ Armendariz.* -/
@[dart_ring_theorem]
theorem T_101271 : P_67.left R ∧ P_156.right R → P_155 R := fun ⟨h67, h156⟩ =>
  haveI : IsBezout R := h67
  BezoutMcCoyArmendariz.coeff_mul_coeff_eq_zero
    (fun hf hg hfg => McCoyKaschQD.exists_mul_coeff_eq_zero_of_P_156_right h156 hf hg hfg)

/-- *right Bezout ∧ left McCoy ⟹ Armendariz* (mirror of `T_101271`). -/
theorem T_101271_right : P_67.right R ∧ P_156.left R → P_155 R := fun ⟨h67, h156⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_155).mpr <|
    T_101271 ⟨h67, RingProperty.right_op_of_left R h156⟩

end DartLean
