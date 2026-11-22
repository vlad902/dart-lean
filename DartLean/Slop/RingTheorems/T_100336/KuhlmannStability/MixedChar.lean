module

public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.MixedChar.Basis
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.EqualChar.NormalForm

@[expose] public section

/-!
# Degree-`p` extensions in mixed characteristic `(0, p)`

The infrastructure is in
`KuhlmannStability/MixedChar/`: `Basic` (the substitution `X = 1 + t θ`, Hensel's lemma for it,
Kuhlmann
2010 Lemma 2.10 / Corollary 2.11), `Normalize` (the normal form of a `1`-unit modulo `p`-th
powers, Proposition 4.13, against an abstract lifted Frobenius-closed basis `MixedData`),
`Coefficients`, `Generator`, `Basis` (construction of `MixedData`, Lemma 4.11: a discretely valued
coefficient field `K₀ ⊆ K` with `vK₀ = ℤ v(p)` and `κ(K₀) = κ(K)`, the discretely valued
`F₀ = K₀(x, y)` with `κ(F₀) = κ(N)`, a Frobenius-closed basis of `κ(N)/κ(K)`
(`exists_frobeniusClosed_basis'`) lifted to `F₀`,
and density of its `K`-span).
Reference: Kuhlmann 2010 §2.2 (Lemma 2.9, Lemma 2.10, Corollary 2.11: `p`-th roots of `1`-units,
`C^{p-1} = -p`), Lemma 4.11, Proposition 4.13 (Kummer normal form); since `K` is algebraically
closed the constants are `p`-th powers and the defect branch disappears.

Exported: `isDefectless_of_isGalois_of_charZero` — for `K` algebraically closed, `N` of
characteristic `0` with residue characteristic `p`, every Galois extension of degree `p` of an
inertially generated `N` is defectless.  Proof: `E = N(α)`, `α ^ p ∈ N` (Kummer, `ζ_p ∈ K`);
normalize `α ^ p` to a unit, then (unless its residue is not a `p`-th power) to a `1`-unit `u`;
by the normal form `u w ^ p = 1 + b` with `b` good; then either `η = (α w - 1)/C` is residually
Artin–Schreier, or `θ = e (α w - 1)` is residually a `p`-th root of a non-`p`-th power, so the
residue degree is `p = [E : N]`.
-/

universe u

namespace DartLean

open IsLocalRing Polynomial

variable (K : Type u) {N : Type u} [Field K] [IsAlgClosed K] [Field N] [Algebra K N]
  (O : ValuationSubring N) (p : ℕ) [Fact p.Prime] [CharZero N] [CharP (ResidueField O) p]

/-- **Kuhlmann 2010 Prop 4.13.** Kummer extensions of degree `p` of an inertially
generated `N` (residue characteristic `p`) are defectless. -/
theorem isDefectless_of_isGalois_of_charZero (hN : IsInertiallyGenerated K N O) (E : Type u)
    [Field E] [Algebra N E] [IsGalois N E] (hE : Module.finrank N E = p) :
    IsDefectless O E := by
  classical
  have hp := (Fact.out : p.Prime)
  have hp1 : 1 < p := hp.one_lt
  have : FiniteDimensional N E := Module.finite_of_finrank_pos (by omega)
  have hO := hN.gauss.complete
  obtain ⟨ϖ, D⟩ := exists_rankOneData hO
  have : CharZero K := (algebraMap K N).charZero
  -- the valuation subring of `E` over `O` and the residue algebra
  obtain ⟨W, hW⟩ := D.exists_valuationSubring_comap_eq (E := E)
  let : Algebra O W := (((algebraMap N E).comp (algebraMap O N)).codRestrict W.toSubring
    (fun r => (algebraMap_mem_iff W hW).2 r.property)).toAlgebra
  have hOW : ∀ r : O, ((algebraMap O W r : W) : E) = algebraMap N E r := fun _ => rfl
  have : IsLocalHom (algebraMap O W) := isLocalHom_of_comap hW hOW
  have hdone : ∀ θ (hθ : θ ∈ W),
      (minpoly (ResidueField O) (residue W ⟨θ, hθ⟩)).natDegree = p → IsDefectless O E :=
    fun θ hθ hdeg => isDefectless_of_residually_independent hO W hW hθ
      (residually_independent_of_minpoly hOW hθ (by rw [hdeg, hE]))
  have hvA : ∀ x : N, W.valuation (algebraMap N E x) ≤ 1 ↔ O.valuation x ≤ 1 :=
    fun x => valuation_algebraMap_le_one_iff hW
  have hvA' : ∀ x : N, W.valuation (algebraMap N E x) < 1 ↔ O.valuation x < 1 :=
    fun x => valuation_algebraMap_lt_one_iff hW
  -- a primitive `p`-th root of unity and `C` with `C ^ (p - 1) = -p`
  obtain ⟨ζ, hζ⟩ : ∃ ζ : K, IsPrimitiveRoot ζ p := by
    have : NeZero (p : K) := ⟨Nat.cast_ne_zero.2 hp.ne_zero⟩
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic p K)
      (by rw [degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.2 hp.pos).ne')
    exact ⟨ζ, (isRoot_cyclotomic_iff).1 hζ⟩
  have hζN := hζ.map_of_injective (algebraMap K N).injective
  have hζE := hζN.map_of_injective (algebraMap N E).injective
  obtain ⟨C₀, hC₀⟩ := IsAlgClosed.exists_pow_nat_eq (-(p : K)) (by omega : 0 < p - 1)
  set C := algebraMap K N C₀
  have hC : C ^ (p - 1) = -(p : N) := by rw [← map_pow, hC₀, map_neg, map_natCast]
  have hCv := valuation_C_lt_one (O := O) hC
  obtain ⟨B, hD⟩ := exists_mixedData K p hN
  -- the Kummer generator
  have hcyc : IsCyclic Gal(E/N) := isCyclic_of_prime_card (p := p) (by
    rw [IsGalois.card_aut_eq_finrank, hE])
  obtain ⟨α, ⟨a, ha⟩, hα⟩ := exists_root_adjoin_eq_top_of_isCyclic N E
    ⟨_, (mem_primitiveRoots (by omega)).2 (hE ▸ hζN)⟩
  rw [hE] at ha
  have hαN : α ∉ Set.range (algebraMap N E) := by
    rintro ⟨c, rfl⟩
    rw [IntermediateField.adjoin_simple_eq_bot_iff.2 (IntermediateField.algebraMap_mem _ c)] at hα
    have := (IntermediateField.bot_eq_top_iff_finrank_eq_one (F := N) (E := E)).1 hα
    omega
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, pow_eq_zero_iff (by omega)] at ha
    exact hαN ⟨0, by rw [ha, map_zero]⟩
  -- normalize `a` to a unit
  obtain ⟨c, hc0, hac, hca⟩ := hN.gauss.value_eq a ha0
  obtain ⟨e₁, he₁⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
  have he₁0 : e₁ ≠ 0 := by rintro rfl; rw [zero_pow hp.ne_zero] at he₁; exact hc0 he₁.symm
  set c' := algebraMap K N c
  have hc'0 : c' ≠ 0 := (_root_.map_ne_zero _).2 hc0
  set a₁ := a / c'
  have ha₁v : O.valuation a₁ = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 hac) ?_
    have h2 := (O.valuation_le_one_iff _).2 hca
    have hne : O.valuation a₁ ≠ 0 := (_root_.map_ne_zero _).2 (div_ne_zero ha0 hc'0)
    rw [show c' / a = a₁⁻¹ by rw [inv_div], map_inv₀] at h2
    exact (inv_le_one₀ (pos_iff_ne_zero.2 hne)).1 h2
  have ha₁O : a₁ ∈ O := (O.valuation_le_one_iff _).1 ha₁v.le
  set e₁' := algebraMap N E (algebraMap K N e₁)
  have he₁'0 : e₁' ≠ 0 := by simp [e₁', he₁0]
  set α₁ := α / e₁'
  have hα₁ : α₁ ^ p = algebraMap N E a₁ := by
    rw [div_pow, ← ha, map_div₀, ← map_pow, ← map_pow, he₁]
  by_cases hres : ∀ z ∈ O, ¬ O.valuation (z ^ p - a₁) < 1
  · -- residually a `p`-th root of a non-`p`-th power
    have hθ : α₁ ∈ W := mem_of_pow_sub_mul_eq p hp1 (c := 0) (by simp)
      ((algebraMap_mem_iff W hW).2 ha₁O) (by rw [zero_mul, sub_zero, hα₁])
    exact hdone α₁ hθ (natDegree_minpoly_residue_of_pow hOW p hθ ha₁O
      (by rw [hα₁, sub_self, map_zero]; exact zero_lt_one) hres)
  push Not at hres
  obtain ⟨z, hzO, hz⟩ := hres
  have hzv : O.valuation z = 1 := by
    have h1 : O.valuation (z ^ p) = 1 := by
      have : z ^ p = a₁ + (z ^ p - a₁) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [ha₁v]; exact hz), ha₁v]
    rw [map_pow] at h1
    refine le_antisymm ((O.valuation_le_one_iff _).2 hzO) ?_
    by_contra hlt
    push Not at hlt
    exact absurd h1 (pow_lt_one₀ zero_le hlt hp.ne_zero).ne
  have hz0 : z ≠ 0 := by rintro rfl; rw [map_zero] at hzv; exact zero_ne_one hzv
  set u := a₁ / z ^ p
  have hu : O.valuation (u - 1) < 1 := by
    have : u - 1 = -(z ^ p - a₁) / z ^ p := by
      rw [show u = a₁ / z ^ p from rfl]; field_simp; ring
    rw [this, map_div₀, Valuation.map_neg, map_pow, hzv, one_pow, div_one]
    exact hz
  obtain ⟨w, b, hw0, hwb, hgood⟩ := exists_good hD hO hC hu
  -- `α' ^ p = 1 + b`
  set α' := α₁ / algebraMap N E z * algebraMap N E w
  have hα' : α' ^ p = algebraMap N E (1 + b) := by
    rw [← hwb, mul_pow, div_pow, hα₁, ← map_pow, ← map_pow, ← map_div₀, ← map_mul]
  have hα'N : α' ∉ Set.range (algebraMap N E) := by
    rintro ⟨y, hy⟩
    apply hαN
    refine ⟨y * z / w * algebraMap K N e₁, ?_⟩
    have hzE : algebraMap N E z ≠ 0 := (_root_.map_ne_zero _).2 hz0
    have hwE : algebraMap N E w ≠ 0 := (_root_.map_ne_zero _).2 hw0
    simp only [map_mul, map_div₀, hy, α', α₁, e₁']
    field_simp
    exact mul_div_cancel_right₀ α he₁'0
  have hroot : ∀ y : N, (algebraMap N E y) ^ p = α' ^ p → False := by
    intro y hy
    have hy0 : algebraMap N E y ≠ 0 := by
      intro h0
      rw [h0, zero_pow hp.ne_zero, eq_comm, pow_eq_zero_iff hp.ne_zero] at hy
      exact hα'N ⟨0, by rw [hy, map_zero]⟩
    obtain ⟨i, -, hi⟩ := hζE.eq_pow_of_pow_eq_one (ξ := α' / algebraMap N E y)
      (by rw [div_pow, ← hy, div_self (pow_ne_zero _ hy0)])
    apply hα'N
    refine ⟨algebraMap K N ζ ^ i * y, ?_⟩
    rw [map_mul, map_pow, hi]
    field_simp
  set CE := algebraMap N E C
  have hCE : CE ^ (p - 1) = -(p : E) := by rw [← map_pow, hC, map_neg, map_natCast]
  rcases hgood with hG1 | ⟨hρb, e, heO, hnot⟩
  · -- the residually Artin–Schreier case
    have hC0 : C ≠ 0 := by
      intro h0; rw [h0, zero_pow (by omega), eq_comm, neg_eq_zero] at hC
      exact (Nat.cast_ne_zero.2 hp.ne_zero) hC
    set A := b / C ^ p
    have hAO : A ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow,
        div_le_one₀ (pos_iff_ne_zero.2 (pow_ne_zero _ ((_root_.map_ne_zero _).2 hC0)))]
      exact hG1
    by_cases hz' : ∃ z ∈ O, O.valuation (z ^ p - z - A) < 1
    · exfalso
      obtain ⟨z, hzO, hz⟩ := hz'
      obtain ⟨η, -, hη⟩ := exists_kummer_root O p hO hC hCv hAO hzO hz
      refine hroot (1 + C * η) ?_
      rw [← map_pow, hη, hα', mul_div_cancel₀ _ (pow_ne_zero _ hC0)]
    replace hz' : ∀ z ∈ O, ¬ O.valuation (z ^ p - z - A) < 1 := fun z hz h => hz' ⟨z, hz, h⟩
    have hCE0 : CE ≠ 0 := (_root_.map_ne_zero _).2 hC0
    set η := (α' - 1) / CE
    have hkc : ∀ i, kummerCoeff p CE 1 i = algebraMap N E (kummerCoeff p C 1 i) := by
      intro i; simp [kummerCoeff, CE]
    have hηeq : η ^ p + ∑ i ∈ Finset.Ico 1 p, kummerCoeff p CE 1 i * η ^ i = algebraMap N E A := by
      have := kummer_identity p hCE (one_mul CE) η
      rw [mul_div_cancel₀ _ hCE0, add_sub_cancel, hα', map_add, map_one, add_sub_cancel_left]
        at this
      rw [map_div₀, map_pow, eq_div_iff (pow_ne_zero _ hCE0), mul_comm]
      exact this
    have hkcv : ∀ i ∈ Finset.Ico 2 p, O.valuation (kummerCoeff p C 1 i) < 1 := by
      intro i hi
      obtain ⟨hi2, -⟩ := Finset.mem_Ico.1 hi
      simp only [kummerCoeff, one_pow, mul_one]
      rw [neg_mul, Valuation.map_neg, map_mul, map_pow]
      calc O.valuation ((p.choose i / p : ℕ) : N) * O.valuation C ^ (i - 1) ≤
            1 * O.valuation C ^ (i - 1) := mul_le_mul_left (valuation_natCast_le_one O _) _
        _ = O.valuation C ^ (i - 1) := one_mul _
        _ < 1 := pow_lt_one₀ zero_le hCv (by omega)
    have hkcle : ∀ i ∈ Finset.Ico 1 p, W.valuation (kummerCoeff p CE 1 i) ≤ 1 := by
      intro i hi
      rw [hkc, hvA]
      rcases eq_or_ne i 1 with rfl | hi1
      · rw [kummerCoeff_one, Valuation.map_neg, map_one]
      · exact (hkcv i (Finset.mem_Ico.2 ⟨by have := (Finset.mem_Ico.1 hi).1; omega,
          (Finset.mem_Ico.1 hi).2⟩)).le
    have hηW : η ∈ W := (W.valuation_le_one_iff _).1
      (valuation_le_one_of_pow_add_sum_eq W hp.pos hkcle ((hvA A).2
        ((O.valuation_le_one_iff _).2 hAO)) hηeq)
    refine hdone η hηW (natDegree_minpoly_residue_of_artinSchreier' hOW p hηW hAO ?_ hz')
    have hsplit : η ^ p - η - algebraMap N E A =
        -∑ i ∈ Finset.Ico 2 p, kummerCoeff p CE 1 i * η ^ i := by
      rw [← hηeq, Finset.sum_eq_sum_Ico_succ_bot hp1, kummerCoeff_one]; ring
    rw [hsplit, Valuation.map_neg]
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [map_mul, hkc]
    calc W.valuation (algebraMap N E (kummerCoeff p C 1 i)) * W.valuation (η ^ i) ≤
          W.valuation (algebraMap N E (kummerCoeff p C 1 i)) * 1 :=
          mul_le_mul_right ((W.valuation_le_one_iff _).2 (W.pow_mem hηW i)) _
      _ < 1 := by rw [mul_one, hvA']; exact hkcv i hi
  · -- the residually purely inseparable case
    set e' := algebraMap K N e
    set A := e' ^ p * b
    have hAv : O.valuation A = 1 := by
      refine le_antisymm ((O.valuation_le_one_iff _).2 heO) ?_
      by_contra hlt
      push Not at hlt
      exact hnot 0 O.zero_mem (by rw [zero_pow hp.ne_zero, zero_sub, Valuation.map_neg]; exact hlt)
    have he'0 : e' ≠ 0 := by
      intro h0
      have : A = 0 := by simp only [A, h0, zero_pow hp.ne_zero, zero_mul]
      rw [this, map_zero] at hAv; exact zero_ne_one hAv
    -- `v (C e') < 1`
    have hCe : O.valuation (C * e') < 1 := by
      have hb0 : O.valuation b ≠ 0 := (lt_of_le_of_lt zero_le hρb).ne'
      have h1 : O.valuation (C * e') ^ p * O.valuation b = O.valuation C ^ p := by
        rw [map_mul, mul_pow, mul_assoc, ← map_pow O.valuation e' p, ← map_mul,
          show e' ^ p * b = A from rfl, hAv, mul_one]
      by_contra hcon
      push Not at hcon
      have : O.valuation b ≤ O.valuation C ^ p := by
        rw [← h1]; exact le_mul_of_one_le_left zero_le (one_le_pow₀ hcon)
      exact absurd hρb (not_lt.2 this)
    set eE := algebraMap N E e'
    have heE0 : eE ≠ 0 := (_root_.map_ne_zero _).2 he'0
    set rE := CE * eE
    set θ := eE * (α' - 1)
    have hkc : ∀ i, kummerCoeff p CE rE i = algebraMap N E (kummerCoeff p C (C * e') i) := by
      intro i; simp [kummerCoeff, CE, rE, eE]
    have hθeq : θ ^ p + ∑ i ∈ Finset.Ico 1 p, kummerCoeff p CE rE i * θ ^ i =
        algebraMap N E A := by
      have := kummer_identity p hCE (t := eE⁻¹) (by rw [mul_assoc, mul_inv_cancel₀ heE0, mul_one])
        θ
      rw [← mul_assoc, inv_mul_cancel₀ heE0, one_mul, add_sub_cancel, hα', map_add, map_one,
        add_sub_cancel_left, inv_pow] at this
      rw [map_mul, map_pow]
      rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ heE0)] at this
      exact this
    have hkcv : ∀ i ∈ Finset.Ico 1 p, O.valuation (kummerCoeff p C (C * e') i) < 1 := by
      intro i hi
      obtain ⟨hi1, hip⟩ := Finset.mem_Ico.1 hi
      simp only [kummerCoeff]
      rw [neg_mul, neg_mul, Valuation.map_neg, map_mul, map_mul, map_pow, map_pow]
      calc O.valuation ((p.choose i / p : ℕ) : N) * O.valuation C ^ (i - 1) *
            O.valuation (C * e') ^ (p - i) ≤ 1 * 1 * O.valuation (C * e') ^ (p - i) :=
            mul_le_mul_left (mul_le_mul' (valuation_natCast_le_one O _)
              (pow_le_one₀ zero_le hCv.le)) _
        _ = O.valuation (C * e') ^ (p - i) := by rw [one_mul, one_mul]
        _ < 1 := pow_lt_one₀ zero_le hCe (by omega)
    have hθW : θ ∈ W := (W.valuation_le_one_iff _).1
      (valuation_le_one_of_pow_add_sum_eq W hp.pos (fun i hi => by
        rw [hkc, hvA]; exact (hkcv i hi).le) ((hvA A).2 hAv.le) hθeq)
    refine hdone θ hθW (natDegree_minpoly_residue_of_pow hOW p hθW heO ?_ hnot)
    have hsplit : θ ^ p - algebraMap N E A =
        -∑ i ∈ Finset.Ico 1 p, kummerCoeff p CE rE i * θ ^ i := by
      rw [← hθeq]; ring
    rw [hsplit, Valuation.map_neg]
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [map_mul, hkc]
    calc W.valuation (algebraMap N E (kummerCoeff p C (C * e') i)) * W.valuation (θ ^ i) ≤
          W.valuation (algebraMap N E (kummerCoeff p C (C * e') i)) * 1 :=
          mul_le_mul_right ((W.valuation_le_one_iff _).2 (W.pow_mem hθW i)) _
      _ < 1 := by rw [mul_one, hvA']; exact hkcv i hi

end DartLean
