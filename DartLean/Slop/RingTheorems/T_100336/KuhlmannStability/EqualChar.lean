module

public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.EqualChar.NormalForm

@[expose] public section

/-!
# Degree-`p` extensions in equal characteristic `p`

The infrastructure is in
`KuhlmannStability/EqualChar/` (`Basic`: valuation independence, density, `𝔪 ⊆ ℘`, defectlessness
from a
residually generating element; `ArtinSchreier`; `Representatives`: Lemma 4.10 / 4.9 as
`ReprData`; `NormalForm`: Lemma 4.8 and the normal forms).
Reference: Kuhlmann 2010 Lemma 4.9, Lemma 4.10, Proposition 4.12 (residue-transcendental case;
since `K` is algebraically closed every constant `c` lies in `℘(K)`, so the branches with a
defect extension `L|K` disappear), and §3 / Prop 3.1 for the purely inseparable step.

Setting: `K` algebraically closed of characteristic `p`, `N` inertially generated over `K`
(`IsInertiallyGenerated K N O`).  Exported:

* `isDefectless_of_isGalois_of_charP` — every Galois (Artin–Schreier) extension `E/N` of degree `p`
  is defectless.  Proof: embed `κ(N)` in `N` (Lemma 4.10: field of representatives of `κ(K)` in
  `K`, then Hensel), `R = K ⊗ κ(N)` is dense; normalize `ϑ^p - ϑ = Σ cᵢ uᵢ` with `uᵢ` from a
  Frobenius-closed basis (`exists_frobeniusClosed_basis'`), no `uᵢ ≠ 1` a `p`-th power, no constant
  term; then either the
  residue extension is purely inseparable of degree `p` or residually Artin–Schreier of degree `p`.
* `isDefectless_of_isPurelyInseparable_of_charP` — the purely inseparable extension of degree `p`
  is `N(x^{1/p})` (`[N : N^p] = p`, `x̄` a `p`-basis of `κ(N)`), residue degree `p`.
-/

universe u

namespace DartLean

open IsLocalRing Polynomial

variable (K : Type u) {N : Type u} [Field K] [IsAlgClosed K] [Field N] [Algebra K N]
  (O : ValuationSubring N) (p : ℕ) [Fact p.Prime] [CharP N p]

/-- **Kuhlmann 2010 Prop 4.12.** Artin–Schreier extensions of an inertially generated `N`
are defectless. -/
theorem isDefectless_of_isGalois_of_charP (hN : IsInertiallyGenerated K N O) (E : Type u)
    [Field E] [Algebra N E] [IsGalois N E] (hE : Module.finrank N E = p) :
    IsDefectless O E := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have : FiniteDimensional N E := Module.finite_of_finrank_pos (by omega)
  have hO := hN.gauss.complete
  obtain ⟨ϖ, D⟩ := exists_rankOneData hO
  have hϖv : O.valuation ϖ < 1 := by
    have h1 := (O.valuation_le_one_iff ϖ).2 D.mem
    refine lt_of_le_of_ne h1 fun h => D.inv_notMem ?_
    rw [← O.valuation_le_one_iff, map_inv₀, h, inv_one]
  have : CharP E p := charP_of_injective_algebraMap (algebraMap N E).injective p
  obtain ⟨k, L, hR⟩ := exists_reprData hN p
  have : IsAlgClosed k := hR.isAlgClosed
  have : CharP L p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2
    ((algebraMap L N).injective (by simp))
  obtain ⟨B, -, hBp, hBli, hBspan, hBroot⟩ := exists_frobeniusClosed_basis' k L p hR.funField
  -- an Artin–Schreier generator, normalized (Kuhlmann 2010, Proposition 4.12)
  obtain ⟨α, hαN, a₀, ha₀⟩ := exists_artinSchreier_generator p hE
  obtain ⟨r, hrR, hr⟩ := hR.dense a₀ ϖ D.ne_zero
  obtain ⟨d, hdsupp, hd⟩ := exists_evB_sub_mem hR p hBspan (artinSchreierHom N p).range
    (exists_evB_artinSchreier p hBroot) r hrR
  obtain ⟨y₁, -, hy₁⟩ := exists_pow_sub_self_eq O hO p (lt_of_le_of_lt hr hϖv)
  obtain ⟨y₂, hy₂⟩ := hd
  have hy₂' : y₂ ^ p - y₂ = r - evB B d := hy₂
  set ϑ := α - algebraMap N E (y₁ + y₂) with hϑdef
  have hϑ : ϑ ^ p - ϑ = algebraMap N E (evB B d) := by
    have hY : (y₁ + y₂) ^ p - (y₁ + y₂) = a₀ - evB B d := by
      rw [add_pow_char]; linear_combination hy₁ + hy₂'
    have hY' : (algebraMap N E (y₁ + y₂)) ^ p - algebraMap N E (y₁ + y₂) =
        algebraMap N E a₀ - algebraMap N E (evB B d) := by
      rw [← map_pow, ← map_sub, ← map_sub, hY]
    rw [hϑdef, sub_pow_char]
    linear_combination ha₀ - hY'
  have hϑN : ϑ ∉ Set.range (algebraMap N E) := by
    rintro ⟨n, hn⟩
    exact hαN ⟨n + (y₁ + y₂), by rw [map_add, hn, hϑdef]; ring⟩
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
  -- case `v (evB B d) < 1`: the extension would split
  by_cases hsmall : O.valuation (evB B d) < 1
  · exfalso
    obtain ⟨y₃, -, hy₃⟩ := exists_pow_sub_self_eq O hO p hsmall
    set t := ϑ - algebraMap N E y₃
    have ht : t ^ p = t := by
      rw [sub_pow_char, ← map_pow, ← sub_eq_zero]
      have : ϑ ^ p - algebraMap N E (y₃ ^ p) - (ϑ - algebraMap N E y₃) =
          (ϑ ^ p - ϑ) - algebraMap N E (y₃ ^ p - y₃) := by rw [map_sub]; ring
      rw [this, hϑ, hy₃, sub_self]
    obtain ⟨i, hi⟩ := exists_zmod_eq_of_pow_eq_self p ht
    apply hϑN
    refine ⟨y₃ + ZMod.castHom (dvd_refl p) N i, ?_⟩
    rw [map_add, show algebraMap N E (ZMod.castHom (dvd_refl p) N i) =
      ZMod.castHom (dvd_refl p) E i from
      congrFun (congrArg DFunLike.coe (RingHom.ext_zmod ((algebraMap N E).comp
        (ZMod.castHom (dvd_refl p) N)) (ZMod.castHom (dvd_refl p) E))) i, ← hi]
    ring
  push Not at hsmall
  have hd0 : d.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    rw [Finsupp.support_eq_empty.1 h, evB_zero, map_zero] at hsmall
    exact absurd hsmall (not_le.2 zero_lt_one)
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image d.support
    (fun b => O.valuation (algebraMap K N (d b))) hd0
  have hvj : O.valuation (evB B d) = O.valuation (algebraMap K N (d j)) :=
    le_antisymm (valuation_evB_le hR d hjmax) (le_valuation_evB hR hBli d j hj)
  rcases eq_or_lt_of_le (hvj ▸ hsmall : (1 : O.ValueGroup) ≤ _) with h1 | h1
  · -- residually Artin–Schreier: `θ = ϑ`
    have hle : ∀ b, O.valuation (algebraMap K N (d b)) ≤ 1 := by
      intro b
      by_cases hb : b ∈ d.support
      · rw [h1]; exact hjmax b hb
      · rw [Finsupp.notMem_support_iff.1 hb, map_zero, map_zero] ; exact zero_le
    have hA : evB B d ∈ O := (O.valuation_le_one_iff _).1 (valuation_evB_le hR d fun b _ => hle b)
    have hθ : ϑ ∈ W := mem_of_pow_sub_mul_eq p hp1 (c := 1) (by simp)
      ((algebraMap_mem_iff W hW).2 hA) (by rw [one_mul, hϑ])
    refine hdone ϑ hθ (natDegree_minpoly_residue_of_artinSchreier hOW p hθ hA
      (by rw [hϑ, sub_self, map_zero]; exact zero_lt_one) ?_)
    exact not_lt_one_pow_sub_self hR p hBp hBli hBspan d hdsupp hle ⟨j, hj, h1.symm⟩
  · -- residually purely inseparable: `θ = e ϑ` with `e ^ p = (d j)⁻¹`
    obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (d j)⁻¹ (Fact.out : p.Prime).pos
    have hdj0 : d j ≠ 0 := Finsupp.mem_support_iff.1 hj
    have he0 : e ≠ 0 := by
      rintro rfl; rw [zero_pow (by omega), eq_comm, inv_eq_zero] at he; exact hdj0 he
    set e' := algebraMap K N e
    have hvdj0 : O.valuation (algebraMap K N (d j)) ≠ 0 :=
      (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hdj0)
    have hve : O.valuation e' ^ p = (O.valuation (algebraMap K N (d j)))⁻¹ := by
      rw [← map_pow, ← map_pow, he, map_inv₀, map_inv₀]
    have hve1 : O.valuation e' < 1 := by
      have : O.valuation e' ^ p < 1 := by rw [hve]; exact inv_lt_one_of_one_lt₀ h1
      by_contra hcon
      exact absurd this (not_lt.2 (one_le_pow₀ (not_lt.1 hcon)))
    set d₂ : B →₀ K := e ^ p • d with hd₂
    have hd₂supp : d₂.support = d.support := Finsupp.support_smul_eq (pow_ne_zero _ he0)
    have hevB₂ : evB B d₂ = e' ^ p * evB B d := by rw [hd₂, evB_smul, map_pow]
    have hd₂le : ∀ b, O.valuation (algebraMap K N (d₂ b)) ≤ 1 := by
      intro b
      rw [hd₂, Finsupp.smul_apply, smul_eq_mul, map_mul, map_mul, map_pow, map_pow, hve]
      by_cases hb : b ∈ d.support
      · rw [inv_mul_le_one₀ (pos_iff_ne_zero.2 hvdj0)]; exact hjmax b hb
      · rw [Finsupp.notMem_support_iff.1 hb, map_zero, map_zero, mul_zero] ; exact zero_le
    have hd₂j : O.valuation (algebraMap K N (d₂ j)) = 1 := by
      rw [hd₂, Finsupp.smul_apply, smul_eq_mul, map_mul, map_mul, map_pow, map_pow, hve,
        inv_mul_cancel₀ hvdj0]
    have hA : evB B d₂ ∈ O :=
      (O.valuation_le_one_iff _).1 (valuation_evB_le hR d₂ fun b _ => hd₂le b)
    set θ := algebraMap N E e' * ϑ with hθdef
    have hθeq : θ ^ p - algebraMap N E (e' ^ (p - 1)) * θ = algebraMap N E (evB B d₂) := by
      rw [hevB₂, map_mul, ← hϑ, hθdef, map_pow, map_pow, mul_pow]
      have : (algebraMap N E e') ^ (p - 1) * (algebraMap N E e' * ϑ) =
          (algebraMap N E e') ^ p * ϑ := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp1.le]
      rw [this]; ring
    have hcv : W.valuation (algebraMap N E (e' ^ (p - 1))) < 1 := by
      rw [hvA', map_pow]; exact pow_lt_one₀ zero_le hve1 (by omega)
    have hθ : θ ∈ W := mem_of_pow_sub_mul_eq p hp1 hcv.le
      ((algebraMap_mem_iff W hW).2 hA) hθeq
    refine hdone θ hθ (natDegree_minpoly_residue_of_pow hOW p hθ hA ?_ ?_)
    · have : θ ^ p - algebraMap N E (evB B d₂) = algebraMap N E (e' ^ (p - 1)) * θ := by
        rw [← hθeq]; ring
      rw [this, map_mul]
      calc _ ≤ W.valuation (algebraMap N E (e' ^ (p - 1))) * 1 :=
            mul_le_mul_right ((W.valuation_le_one_iff _).2 hθ) _
        _ < 1 := by rw [mul_one]; exact hcv
    · refine not_lt_one_pow_sub hR p hBp hBli hBspan d₂ (hd₂supp ▸ hdsupp) hd₂le
        ⟨j, hd₂supp ▸ hj, hd₂j⟩

/-- **Kuhlmann 2010 Prop 3.1, degree `p`.** The purely inseparable extension of degree `p`
of an inertially generated `N` is defectless. -/
theorem isDefectless_of_isPurelyInseparable_of_charP (hN : IsInertiallyGenerated K N O)
    (E : Type u) [Field E] [Algebra N E] [IsPurelyInseparable N E]
    (hE : Module.finrank N E = p) : IsDefectless O E := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have : FiniteDimensional N E := Module.finite_of_finrank_pos (by omega)
  have hO := hN.gauss.complete
  obtain ⟨ϖ, D⟩ := exists_rankOneData hO
  have hϖv : O.valuation ϖ < 1 := by
    have h1 := (O.valuation_le_one_iff ϖ).2 D.mem
    refine lt_of_le_of_ne h1 fun h => D.inv_notMem ?_
    rw [← O.valuation_le_one_iff, map_inv₀, h, inv_one]
  have : CharP E p := charP_of_injective_algebraMap (algebraMap N E).injective p
  obtain ⟨k, L, hR⟩ := exists_reprData hN p
  have : IsAlgClosed k := hR.isAlgClosed
  have : CharP L p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2
    ((algebraMap L N).injective (by simp))
  obtain ⟨B, -, hBp, hBli, hBspan, hBroot⟩ := exists_frobeniusClosed_basis' k L p hR.funField
  -- `E = N(β)`, `β ^ p = a₀ ∈ N`, `a₀ ∉ N ^ p`
  obtain ⟨β, hβN⟩ : ∃ β : E, β ∉ Set.range (algebraMap N E) := by
    by_contra h
    push Not at h
    have : (⊥ : IntermediateField N E) = ⊤ := by
      rw [eq_top_iff]; intro z _
      obtain ⟨n, hn⟩ := h z
      rw [← hn]; exact IntermediateField.algebraMap_mem _ n
    rw [IntermediateField.bot_eq_top_iff_finrank_eq_one, hE] at this
    omega
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : N, β ^ p = algebraMap N E a₀ := by
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C N p β
    have hint : IsIntegral N β := Algebra.IsIntegral.isIntegral β
    have hdeg : p ^ n ≤ p := by
      have := minpoly.natDegree_le (A := N) β
      rwa [hy, natDegree_X_pow_sub_C, hE] at this
    have hroot : β ^ p ^ n = algebraMap N E y := by
      have := minpoly.aeval N β
      rw [hy, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at this
      exact this
    rcases n with _ | _ | n
    · exact absurd ⟨y, by rw [← hroot, pow_zero, pow_one]⟩ hβN
    · exact ⟨y, by rw [← hroot, pow_one]⟩
    · exfalso
      have : p < p ^ (n + 1 + 1) :=
        calc p = p ^ 1 := (pow_one p).symm
          _ < _ := Nat.pow_lt_pow_right hp1 (by omega)
      omega
  have hnotpow : ∀ n : N, n ^ p ≠ a₀ := by
    intro n hn
    apply hβN
    refine ⟨n, ?_⟩
    have : (β - algebraMap N E n) ^ p = 0 := by
      rw [sub_pow_char, ha₀, ← map_pow, hn, sub_self]
    exact (sub_eq_zero.1 (pow_eq_zero_iff (by omega) |>.1 this)).symm
  obtain ⟨ε, hε0, hε⟩ := exists_lt_valuation_sub_pow hO p hnotpow
  -- normal form of `a₀` modulo `N ^ p`, to precision `ε ϖ`
  obtain ⟨r, hrR, hr⟩ := hR.dense a₀ (ε * ϖ) (mul_ne_zero hε0 D.ne_zero)
  obtain ⟨d, hdsupp, hd⟩ := exists_evB_sub_mem hR p hBspan (frobenius N p).range.toAddSubgroup
    (exists_evB_frobenius p hBroot) r hrR
  obtain ⟨s, hs⟩ := hd
  have hs' : s ^ p = r - evB B d := hs
  have hvε : O.valuation ε ≠ 0 := (_root_.map_ne_zero _).2 hε0
  have hrsmall : O.valuation (a₀ - r) < O.valuation ε := by
    refine lt_of_le_of_lt hr ?_
    rw [map_mul]
    calc O.valuation ε * O.valuation ϖ < O.valuation ε * 1 :=
          mul_lt_mul_of_pos_left hϖv (pos_iff_ne_zero.2 hvε)
      _ = O.valuation ε := mul_one _
  have hsplit : a₀ - s ^ p = evB B d + (a₀ - r) := by rw [hs']; ring
  have hvev : O.valuation (evB B d) = O.valuation (a₀ - s ^ p) := by
    have : evB B d = (a₀ - s ^ p) - (a₀ - r) := by rw [hsplit]; ring
    rw [this, Valuation.map_sub_eq_of_lt_left _ (lt_trans hrsmall (hε s))]
  have hev_gt : O.valuation (a₀ - r) < O.valuation (evB B d) := by
    rw [hvev]; exact lt_trans hrsmall (hε s)
  have hd0 : d.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    rw [Finsupp.support_eq_empty.1 h, evB_zero, map_zero] at hev_gt
    exact absurd hev_gt (not_lt.2 zero_le)
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image d.support
    (fun b => O.valuation (algebraMap K N (d b))) hd0
  have hvj : O.valuation (evB B d) = O.valuation (algebraMap K N (d j)) :=
    le_antisymm (valuation_evB_le hR d hjmax) (le_valuation_evB hR hBli d j hj)
  have hdj0 : d j ≠ 0 := Finsupp.mem_support_iff.1 hj
  have hvdj0 : O.valuation (algebraMap K N (d j)) ≠ 0 :=
    (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hdj0)
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (d j)⁻¹ (Fact.out : p.Prime).pos
  have he0 : e ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega), eq_comm, inv_eq_zero] at he; exact hdj0 he
  set e' := algebraMap K N e
  have hve : O.valuation e' ^ p = (O.valuation (algebraMap K N (d j)))⁻¹ := by
    rw [← map_pow, ← map_pow, he, map_inv₀, map_inv₀]
  set d₂ : B →₀ K := e ^ p • d with hd₂
  have hd₂supp : d₂.support = d.support := Finsupp.support_smul_eq (pow_ne_zero _ he0)
  have hevB₂ : evB B d₂ = e' ^ p * evB B d := by rw [hd₂, evB_smul, map_pow]
  have hd₂le : ∀ b, O.valuation (algebraMap K N (d₂ b)) ≤ 1 := by
    intro b
    rw [hd₂, Finsupp.smul_apply, smul_eq_mul, map_mul, map_mul, map_pow, map_pow, hve]
    by_cases hb : b ∈ d.support
    · rw [inv_mul_le_one₀ (pos_iff_ne_zero.2 hvdj0)]; exact hjmax b hb
    · rw [Finsupp.notMem_support_iff.1 hb, map_zero, map_zero, mul_zero] ; exact zero_le
  have hd₂j : O.valuation (algebraMap K N (d₂ j)) = 1 := by
    rw [hd₂, Finsupp.smul_apply, smul_eq_mul, map_mul, map_mul, map_pow, map_pow, hve,
      inv_mul_cancel₀ hvdj0]
  have hA : evB B d₂ ∈ O :=
    (O.valuation_le_one_iff _).1 (valuation_evB_le hR d₂ fun b _ => hd₂le b)
  set m := e' ^ p * (a₀ - r) with hm
  have hmv : O.valuation m < 1 := by
    rw [hm, map_mul, map_pow, hve, inv_mul_lt_one₀ (pos_iff_ne_zero.2 hvdj0), ← hvj]
    exact hev_gt
  -- `θ = e (β - s)` has residue a `p`-th root of a non-`p`-th power
  obtain ⟨W, hW⟩ := D.exists_valuationSubring_comap_eq (E := E)
  let : Algebra O W := (((algebraMap N E).comp (algebraMap O N)).codRestrict W.toSubring
    (fun r => (algebraMap_mem_iff W hW).2 r.property)).toAlgebra
  have hOW : ∀ r : O, ((algebraMap O W r : W) : E) = algebraMap N E r := fun _ => rfl
  have : IsLocalHom (algebraMap O W) := isLocalHom_of_comap hW hOW
  set θ := algebraMap N E e' * (β - algebraMap N E s) with hθdef
  have hθp : θ ^ p = algebraMap N E (evB B d₂ + m) := by
    have : θ ^ p = algebraMap N E (e' ^ p * (a₀ - s ^ p)) := by
      rw [hθdef, mul_pow, sub_pow_char, ha₀]
      simp only [map_mul, map_sub, map_pow]
    rw [this, hsplit, mul_add, hevB₂, hm]
  have hθ : θ ∈ W := mem_of_pow_sub_mul_eq p hp1 (c := 0) (by simp)
    ((algebraMap_mem_iff W hW).2 (add_mem hA ((O.valuation_le_one_iff _).1 hmv.le)))
    (by rw [zero_mul, sub_zero, hθp])
  refine isDefectless_of_residually_independent hO W hW hθ
    (residually_independent_of_minpoly hOW hθ ?_)
  rw [natDegree_minpoly_residue_of_pow hOW p hθ hA ?_
    (not_lt_one_pow_sub hR p hBp hBli hBspan d₂ (hd₂supp ▸ hdsupp) hd₂le
      ⟨j, hd₂supp ▸ hj, hd₂j⟩), hE]
  rw [hθp, map_add, add_sub_cancel_left, valuation_algebraMap_lt_one_iff hW]
  exact hmv

end DartLean
