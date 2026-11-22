module

public import DartLean.Slop.Rings.R_115.SkewInversePolynomials
public import Mathlib.Algebra.Module.Injective

@[expose] public section

namespace DartLean

open Finset

universe u

/-! # Dischinger–Müller (9): `E_S` is **not** injective

F. Dischinger and W. Müller, *Left PF is not right PF*, Comm. Algebra **14** (1986), 1223–1227.

Their argument (p. 1224 items (1)–(2), p. 1226 item (9)) is: choose an `α(K)`-complement `U` of
`α(K)` in `K` and `0 ≠ vᵢ ∈ αⁱ⁻¹(U)`; then `I = ⊕_{i≥1} vᵢXⁱS` is a **free** right ideal of
countably infinite rank, `E_S = ⋃ X⁻ⁱS` is countably but not finitely generated, so the
epimorphism `I_S ↠ E_S` does not lift through `S_S` and `E_S` is not injective.

The formalisation below is the same example with two simplifications, both of which shorten the
proof considerably.

* **`U` is `ker β`.**  `AlphaSection.ofInjective` builds `β = α⁻¹π`, so `β u = 0` iff `π u = 0`
  iff `u ∈ U`; and `β ∘ α = id` (`AlphaSection.map_alpha`, given `β 1 = 1`).  The paper's
  decomposition (1) is then replaced by `iterate_alpha_eq_zero_of_sum_eq_zero` below: if
  `∑ᵢ αⁱ(zᵢ) = 0` with every `β zᵢ = 0`, then every `zᵢ = 0`.  One induction, applying `β` to
  peel off the bottom term, and no vector-space language at all.
* **No epimorphism and no "not finitely generated".**  Injectivity is used in Mathlib's own
  extension form, so it is enough to exhibit an injective map `u` out of the free module
  `ℕ →₀ Sᵐᵒᵖ` (freeness of the paper's `I`) together with a map `g` into `E` that no extension
  along `u` can realise.  Taking `g` to send the `i`-th basis vector to `X⁻⁽ⁱ⁺¹⁾` and unwinding
  `h(−) = (h 1)·(−)`, the obstruction is visible at one coefficient: `e₀ · vᵢXⁱ⁺¹` has vanishing
  `X⁻⁽ⁱ⁺¹⁾`-coefficient as soon as `i` exceeds `e₀`'s finite support, while `X⁻⁽ⁱ⁺¹⁾` has
  coefficient `1` there.  This is the paper's "`E_S` is not finitely generated", localised.

`1 < n` (Dischinger–Müller's hypothesis on `[K : α(K)]`, `docs/definition_deviations.md` row
`R_115`) enters exactly as `u ≠ 0`, i.e. `α` not surjective. -/

namespace LeftSkewPowerSeries

variable {A : Type*} [Ring A] {α : A →+* A}

/-- The monomial `v·xʲ` of `A[[x; α]]`. -/
def monomial (j : ℕ) (v : A) : LeftSkewPowerSeries A α := ⟨fun d => if d = j then v else 0⟩

@[simp] theorem coeff_monomial (j : ℕ) (v : A) (d : ℕ) :
    (monomial j v : LeftSkewPowerSeries A α).coeff d = if d = j then v else 0 := rfl

/-- Multiplying a monomial by a series on the right: `(v xʲ)·f = ∑ₙ v·αʲ(f_{n-j}) xⁿ`. -/
theorem coeff_monomial_mul (j : ℕ) (v : A) (f : LeftSkewPowerSeries A α) (n : ℕ) :
    ((monomial j v : LeftSkewPowerSeries A α) * f).coeff n
      = if j ≤ n then v * (⇑α)^[j] (f.coeff (n - j)) else 0 := by
  rw [coeff_mul]
  by_cases hj : j ≤ n
  · rw [Finset.sum_eq_single (j, n - j)]
    · simp [hj]
    · rintro ⟨p, q⟩ hpq hne
      rw [Finset.mem_antidiagonal] at hpq
      have hp : p ≠ j := by
        rintro rfl
        exact hne (by simp only [Prod.mk.injEq, true_and]; omega)
      simp [hp]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr (show j + (n - j) = n by omega)) hmem
  · rw [Finset.sum_eq_zero, ite_eq_right hj]
    rintro ⟨p, q⟩ hpq
    rw [Finset.mem_antidiagonal] at hpq
    have hp : p ≠ j := by omega
    simp [hp]

end LeftSkewPowerSeries

namespace AlphaSection

variable {K : Type*} [Field K] {α : K →+* K}

theorem map_neg (β : AlphaSection K α) (x : K) : β (-x) = -β x := by
  have h := β.map_add x (-x)
  rw [add_neg_cancel, β.map_zero] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h.symm)

theorem map_sub (β : AlphaSection K α) (x y : K) : β (x - y) = β x - β y := by
  rw [sub_eq_add_neg, β.map_add, map_neg, ← sub_eq_add_neg]

/-- **`β` is a section of `α`**: `β(α k) = k`, as soon as `β 1 = 1`.  (Dischinger–Müller's
`β = α⁻¹π` satisfies `β 1 = 1` — see `ofInjective_one`.) -/
theorem map_alpha (β : AlphaSection K α) (h1 : β 1 = 1) (k : K) : β (α k) = k := by
  have h := β.map_mul_alpha 1 k
  rwa [one_mul, h1, one_mul] at h

/-- Dischinger–Müller's own `β = α⁻¹π` sends `1` to `1`, since `1 ∈ α(K)` is fixed by `π`. -/
theorem ofInjective_one (hα : Function.Injective α) :
    (AlphaSection.ofInjective α hα) (1 : K) = 1 := by
  refine hα ?_
  rw [map_one]
  have hone : ((1 : α.fieldRange) : K) = 1 := rfl
  calc α ((AlphaSection.ofInjective α hα) (1 : K))
      = ((AlphaSection.proj α (1 : K) : α.fieldRange) : K) :=
        AlphaSection.alpha_invFun_proj α 1
    _ = ((1 : α.fieldRange) : K) := by rw [← hone, AlphaSection.proj_coe]
    _ = 1 := hone

/-- **`ker β ≠ 0` as soon as `α` is not surjective** — the paper's `U ≠ 0`.  Given `k ∉ α(K)`,
the element `u = k - α(β k)` is nonzero and killed by `β`. -/
theorem exists_ne_zero_map_eq_zero {β : AlphaSection K α} (h1 : β 1 = 1) {k : K}
    (hk : k ∉ Set.range α) : ∃ u : K, u ≠ 0 ∧ β u = 0 := by
  refine ⟨k - α (β k), fun h => hk ⟨β k, (sub_eq_zero.mp h).symm⟩, ?_⟩
  rw [map_sub, map_alpha β h1, sub_self]

/-- **The paper's decomposition (1), in kernel form.**  If `∑_{i<N} αⁱ(zᵢ) = 0` and every `zᵢ`
lies in `ker β`, then every `zᵢ` vanishes: applying `β` peels off the bottom term, because
`β ∘ αⁱ⁺¹ = αⁱ` on `ker β`'s ambient field and `β z₀ = 0`. -/
theorem iterate_alpha_eq_zero_of_sum_eq_zero {β : AlphaSection K α} (h1 : β 1 = 1) :
    ∀ (N : ℕ) (z : ℕ → K), (∀ i, β (z i) = 0) →
      ∑ i ∈ Finset.range N, (⇑α)^[i] (z i) = 0 → ∀ i, i < N → z i = 0 := by
  intro N
  induction N with
  | zero => intro z _ _ i hi; omega
  | succ N ih =>
    intro z hz hsum i hi
    rw [Finset.sum_range_succ'] at hsum
    have hbeta : ∑ j ∈ Finset.range N, (⇑α)^[j] (z (j + 1)) = 0 := by
      have hb := congrArg (fun x => β x) hsum
      simp only [β.map_zero] at hb
      rw [β.map_add] at hb
      have h0 : β ((⇑α)^[0] (z 0)) = 0 := by simpa using hz 0
      rw [h0, add_zero] at hb
      have hstep : ∀ j ∈ Finset.range N,
          β ((⇑α)^[j + 1] (z (j + 1))) = (⇑α)^[j] (z (j + 1)) := by
        intro j _
        rw [Function.iterate_succ_apply', map_alpha β h1]
      have hsum' := β.iterate_map_sum 1 (Finset.range N) (fun j => (⇑α)^[j + 1] (z (j + 1)))
      simp only [Function.iterate_one] at hsum'
      rw [hsum'] at hb
      rw [← hb]
      exact (Finset.sum_congr rfl hstep).symm
    have hrest : ∀ j, j < N → z (j + 1) = 0 := ih (fun j => z (j + 1)) (fun j => hz (j + 1)) hbeta
    have hz0 : z 0 = 0 := by
      have hz1 : ∑ j ∈ Finset.range N, (⇑α)^[j + 1] (z (j + 1)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [hrest j (Finset.mem_range.mp hj)]
        simp [Function.iterate_fixed]
      rw [hz1, zero_add] at hsum
      simpa using hsum
    rcases i with _ | j
    · exact hz0
    · exact hrest j (by omega)

end AlphaSection

namespace SkewInversePoly

open LeftSkewPowerSeries

variable {K : Type u} [Field K] {α : K →+* K} {β : AlphaSection K α}

/-- Dischinger–Müller's family `vᵢ Xⁱ⁺¹` with `vᵢ = αⁱ(u)`, `u ∈ ker β \ {0}`, as elements of
`Sᵐᵒᵖ`. -/
noncomputable def dmFam (u : K) (i : ℕ) : (LeftSkewPowerSeries K α)ᵐᵒᵖ :=
  MulOpposite.op (LeftSkewPowerSeries.monomial (i + 1) ((⇑α)^[i] u))

/-- **Freeness of the paper's right ideal `I = ⊕_{i≥1} vᵢXⁱS`** (items (1)–(2), p. 1224), in the
form actually used: the induced map from the free module `ℕ →₀ Sᵐᵒᵖ` is injective. -/
theorem dmFam_linearCombination_injective (hα : Function.Injective α) (h1 : β 1 = 1) {u : K}
    (hu : u ≠ 0) (hβu : β u = 0) :
    Function.Injective (Finsupp.linearCombination (LeftSkewPowerSeries K α)ᵐᵒᵖ
      (dmFam (α := α) u)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro f hf
  -- the `d`-th coefficient of the (unopped) relation vanishes
  have key : ∀ d : ℕ, ∑ i ∈ f.support,
      ((LeftSkewPowerSeries.monomial (i + 1) ((⇑α)^[i] u) : LeftSkewPowerSeries K α)
        * MulOpposite.unop (f i)).coeff d = 0 := by
    intro d
    let ev : (LeftSkewPowerSeries K α)ᵐᵒᵖ →+ K :=
      { toFun := fun r => (MulOpposite.unop r).coeff d
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hev := congrArg (fun r => ev r) hf
    simp only [map_zero] at hev
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hev
    rw [← hev]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  -- every coefficient of every `a i` vanishes
  have hzero : ∀ i ∈ f.support, ∀ m : ℕ, (MulOpposite.unop (f i)).coeff m = 0 := by
    intro i hi m
    set N : ℕ := f.support.sup id + 1 with hN
    have hiN : i < N := by
      have hle : i ≤ f.support.sup id := Finset.le_sup (f := id) hi
      omega
    set d : ℕ := m + i + 1 with hd
    set z : ℕ → K := fun j => if j + 1 ≤ d then u * α ((MulOpposite.unop (f j)).coeff (d - j - 1)) else 0 with hz
    have hβz : ∀ j, β (z j) = 0 := by
      intro j
      rw [hz]
      by_cases hj : j + 1 ≤ d
      · simp only [ite_eq_left hj]
        rw [β.map_mul_alpha, hβu, zero_mul]
      · simp [hj]
    have hterm : ∀ j : ℕ, (⇑α)^[j] (z j)
        = ((LeftSkewPowerSeries.monomial (j + 1) ((⇑α)^[j] u) : LeftSkewPowerSeries K α)
            * MulOpposite.unop (f j)).coeff d := by
      intro j
      rw [coeff_monomial_mul, hz]
      by_cases hj : j + 1 ≤ d
      · simp only [ite_eq_left hj]
        rw [show d - (j + 1) = d - j - 1 from by omega, Function.iterate_succ_apply,
          ← _root_.iterate_map_mul α]
      · simp only [ite_eq_right hj]
        rw [_root_.iterate_map_zero α]
    have hsum : ∑ j ∈ Finset.range N, (⇑α)^[j] (z j) = 0 := by
      rw [Finset.sum_congr rfl (fun j _ => hterm j)]
      rw [← key d]
      refine (Finset.sum_subset ?_ ?_).symm
      · intro j hj
        rw [Finset.mem_range]
        have hle : j ≤ f.support.sup id := Finset.le_sup (f := id) hj
        omega
      · intro j _ hjs
        have haj : MulOpposite.unop (f j) = (0 : LeftSkewPowerSeries K α) := by
          rw [Finsupp.notMem_support_iff.mp hjs]
          rfl
        rw [haj, mul_zero]
        rfl
    have hzi := AlphaSection.iterate_alpha_eq_zero_of_sum_eq_zero h1 N z hβz hsum i hiN
    rw [hz] at hzi
    simp only [ite_eq_left (show i + 1 ≤ d by omega)] at hzi
    rcases mul_eq_zero.mp hzi with h | h
    · exact absurd h hu
    · have hc := hα (show α ((MulOpposite.unop (f i)).coeff (d - i - 1)) = α 0 by simp [h])
      rw [show d - i - 1 = m from by omega] at hc
      exact hc
  -- hence `f = 0`
  refine Finsupp.ext fun i => ?_
  by_cases hi : i ∈ f.support
  · refine MulOpposite.unop_injective ?_
    exact LeftSkewPowerSeries.ext fun m => by simpa using hzero i hi m
  · simpa using (Finsupp.notMem_support_iff.mp hi)

/-- **Dischinger–Müller (9)**: with `α` injective but not surjective (`u ≠ 0` in `ker β`), the
bimodule `E = [X⁻¹]K` is **not injective as a right `S`-module**, `S = K[[X; α]]`. -/
theorem not_injective_op (hα : Function.Injective α) (h1 : β 1 = 1) {u : K} (hu : u ≠ 0)
    (hβu : β u = 0) :
    ¬ Module.Injective (LeftSkewPowerSeries K α)ᵐᵒᵖ (SkewInversePoly K α β) := by
  intro hinj
  obtain ⟨h, hh⟩ := hinj.out
    (Finsupp.linearCombination (LeftSkewPowerSeries K α)ᵐᵒᵖ (dmFam (α := α) u))
    (dmFam_linearCombination_injective hα h1 hu hβu)
    (Finsupp.linearCombination (LeftSkewPowerSeries K α)ᵐᵒᵖ
      (fun i : ℕ => (single (i + 1) 1 : SkewInversePoly K α β)))
  -- `h` is right multiplication by `e₀ = h 1`, so it sends `vᵢXⁱ⁺¹` to `e₀ · vᵢXⁱ⁺¹`
  have hval : ∀ i : ℕ, rightAct (h 1) (LeftSkewPowerSeries.monomial (i + 1) ((⇑α)^[i] u))
      = (single (i + 1) 1 : SkewInversePoly K α β) := by
    intro i
    have h1i := hh (Finsupp.single i (1 : (LeftSkewPowerSeries K α)ᵐᵒᵖ))
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      one_smul] at h1i
    have hsm : h (dmFam (α := α) u i) = dmFam (α := α) u i • h 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hsm] at h1i
    rw [← h1i, dmFam, op_smul_def]
  -- but past `e₀`'s finite support that coefficient is `0`
  set N : ℕ := (h 1).bound with hN
  have hbd : ∀ j, N < j → (h 1).coeff j = 0 := fun j hj => coeff_eq_zero_of_bound_lt hj
  have hzero : (rightAct (h 1)
      (LeftSkewPowerSeries.monomial (N + 2) ((⇑α)^[N + 1] u))).coeff (N + 2) = 0 := by
    rw [coeff_rightAct _ hbd]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Finset.mem_range] at hd
    rw [coeff_monomial, ite_eq_right (by omega), mul_zero, β.iterate_map_zero]
  rw [hval (N + 1)] at hzero
  rw [coeff_single, ite_eq_left rfl] at hzero
  exact one_ne_zero hzero

end SkewInversePoly

end DartLean
