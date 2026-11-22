module

public import DartLean.Slop.Rings.R_100229.KerrPowerSeriesOre
public import DartLean.Slop.FreeField.UniversalField
public import Mathlib.Algebra.Algebra.Subalgebra.Directed
public import DartLean.RingProperties.P_69.Def
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

@[expose] public section

namespace DartLean.R_100229

open DartLean.FreeField DartLean.R_118.Witness PowerSeries

/-! # Kerr's power-series Ore counterexample, part 4: the witness

`Rinf = ⋃ₖ R_k` is an Ore domain (`P_69_left_Rinf`) whose power series ring is not Ore
(`not_P_94_left_powerSeries_Rinf`).  `exists_witness` packages this for an actual free field. -/

variable {K : Type} [DivisionRing K] [CharZero K] {ι : R_118.Witness.FA ℚ →+* K}

variable (ι) in
/-- Kerr's ring `R = ⋃ₖ R_k` (left-handed). -/
noncomputable def Rinf : Subalgebra ℚ K := ⨆ k, Rk ι k

theorem mem_Rinf_iff {a : K} : a ∈ Rinf ι ↔ ∃ k, a ∈ Rk ι k := by
  rw [Rinf, ← SetLike.mem_coe, Subalgebra.coe_iSup_of_directed (Rk_mono ι).directed_le,
    Set.mem_iUnion]
  rfl

theorem Rk_le_Rinf (k : ℕ) : Rk ι k ≤ Rinf ι := le_iSup (Rk ι) k

theorem exists_level (s : Finset ℕ) (f : ℕ → K) (hf : ∀ i ∈ s, f i ∈ Rinf ι) (m₀ : ℕ) :
    ∃ m, m₀ ≤ m ∧ ∀ i ∈ s, f i ∈ Rk ι m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨m₀, le_rfl, by simp⟩
  | insert i s _ ih =>
    obtain ⟨m, hm, hs⟩ := ih fun l hl => hf l (Finset.mem_insert_of_mem hl)
    obtain ⟨k, hk⟩ := mem_Rinf_iff.1 (hf i (Finset.mem_insert_self i s))
    refine ⟨max m k, le_trans hm (le_max_left _ _), fun l hl => ?_⟩
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact Rk_mono ι (le_max_right _ _) hk
    · exact Rk_mono ι (le_max_left _ _) (hs l hl)

variable (hK : IsUniversalFieldOfFractions K ι)
include hK

omit [CharZero K] in
theorem gen_ne_zero (k j : ℕ) : gen ι k j ≠ 0 := fun h =>
  FreeAlgebra.ι_ne_zero (R := ℚ) (k, j) (hK.injective (h.trans (map_zero ι).symm))

/-! ### `Rinf` is a (left) Ore domain -/

theorem P_69_left_Rinf : P_69.left (Rinf ι) := by
  refine ⟨inferInstance, OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.2 ?_⟩
  intro r s
  have hs0 : (s : Rinf ι) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  by_cases hr0 : r = 0
  · exact ⟨0, 1, by simp [hr0]⟩
  obtain ⟨m, -, hm⟩ := exists_level (ι := ι) {0, 1}
    (fun i => if i = 0 then ((r : Rinf ι) : K) else (((s : Rinf ι)) : K))
    (by intro i _; split_ifs <;> exact Subtype.property _) 0
  have hr : ((r : Rinf ι) : K) ∈ Rk ι m := by simpa using hm 0 (by simp)
  have hs : (((s : Rinf ι)) : K) ∈ Rk ι m := by simpa using hm 1 (by simp)
  have hrK : ((r : Rinf ι) : K) ≠ 0 := fun h => hr0 (Subtype.ext h)
  have hsK : (((s : Rinf ι)) : K) ≠ 0 := fun h => hs0 (Subtype.ext h)
  let s' : Rinf ι := ⟨gen ι m 2 * ((r : Rinf ι) : K)⁻¹,
    Rk_le_Rinf (m + 1) (z_mul_inv_mem ι hr hrK)⟩
  let r' : Rinf ι := ⟨gen ι m 2 * (((s : Rinf ι)) : K)⁻¹,
    Rk_le_Rinf (m + 1) (z_mul_inv_mem ι hs hsK)⟩
  have hs'0 : s' ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    simp only [s', ZeroMemClass.coe_zero] at this
    exact mul_ne_zero (gen_ne_zero hK m 2) (inv_ne_zero hrK) this
  refine ⟨r', ⟨s', mem_nonZeroDivisors_of_ne_zero hs'0⟩, Subtype.ext ?_⟩
  simp only [s', r', MulMemClass.coe_mul]
  rw [inv_mul_cancel_right₀ hrK, inv_mul_cancel_right₀ hsK]

/-! ### `Rinf⟦t⟧` is not (left) Ore -/

omit hK in
theorem gen_mem_Rinf {i j : ℕ} (hj : j = 0 ∨ j = 1) : gen ι i j ∈ Rinf ι :=
  Rk_le_Rinf (i + 1) (gen_mem ι hj)

omit hK in
/-- The coefficient of `t^{a+n}` in `W · Σ gᵢ tⁱ`, when `W` has order `≥ a`. -/
theorem coeff_mul_mk {R : Type*} [Ring R] (W : R⟦X⟧) (g : ℕ → R) {a : ℕ}
    (hW : ∀ i < a, coeff i W = 0) (n : ℕ) :
    coeff (a + n) (W * PowerSeries.mk g) =
      coeff a W * g n + ∑ q ∈ Finset.range n, coeff (a + n - q) W * g q := by
  rw [coeff_mul]
  have e : ∑ p ∈ Finset.antidiagonal (a + n), coeff p.1 W * coeff p.2 (PowerSeries.mk g) =
      ∑ p ∈ Finset.antidiagonal (a + n),
        (fun p : ℕ × ℕ => coeff p.2 W * g p.1) p.swap := by
    simp
  rw [e, Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ => coeff p.2 W * g p.1),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show (a + n).succ = (n + 1) + a by omega, Finset.sum_range_add, Finset.sum_range_succ]
  have htail : ∑ i ∈ Finset.range a, coeff (a + n - (n + 1 + i)) W * g (n + 1 + i) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [hW _ (by simp at hi; omega), zero_mul]
  simp only at htail ⊢
  rw [htail, add_zero, show a + n - n = a by omega, add_comm]

theorem not_P_94_left_powerSeries_Rinf : ¬ P_94.left (Rinf ι)⟦X⟧ := by
  intro hOre
  let xs : (Rinf ι)⟦X⟧ := PowerSeries.mk fun i => ⟨gen ι i 0, gen_mem_Rinf (Or.inl rfl)⟩
  let ys : (Rinf ι)⟦X⟧ := PowerSeries.mk fun i => ⟨gen ι i 1, gen_mem_Rinf (Or.inr rfl)⟩
  have hys : ys ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    simp only [ys, coeff_mk, map_zero] at this
    exact gen_ne_zero hK 0 1 (congrArg Subtype.val this)
  obtain ⟨v, u, huv⟩ := OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.1 hOre xs
    ⟨ys, mem_nonZeroDivisors_of_ne_zero hys⟩
  -- `u * xs = v * ys` with `u ≠ 0`
  set U : (Rinf ι)⟦X⟧ := (u : (Rinf ι)⟦X⟧)
  have hU0 : U ≠ 0 := nonZeroDivisors.coe_ne_zero u
  classical
  have hex : ∃ i, coeff i U ≠ 0 ∨ coeff i v ≠ 0 := by
    by_contra h
    push Not at h
    exact hU0 (PowerSeries.ext fun i => by simpa using (h i).1)
  set a := Nat.find hex
  have ha : coeff a U ≠ 0 ∨ coeff a v ≠ 0 := Nat.find_spec hex
  have hmin : ∀ i < a, coeff i U = 0 ∧ coeff i v = 0 := fun i hi => by
    have := Nat.find_min hex hi
    push Not at this
    exact this
  obtain ⟨n, -, hn⟩ := exists_level (ι := ι) {0, 1}
    (fun i => if i = 0 then ((coeff a U : Rinf ι) : K) else ((coeff a v : Rinf ι) : K))
    (by intro i _; split_ifs <;> exact Subtype.property _) 0
  have hUa : ((coeff a U : Rinf ι) : K) ∈ Rk ι n := by simpa using hn 0 (by simp)
  have hVa : ((coeff a v : Rinf ι) : K) ∈ Rk ι n := by simpa using hn 1 (by simp)
  -- the coefficient of `t^{a+n}`, in `K`
  have hcoef := congrArg (fun w => ((coeff (a + n) w : Rinf ι) : K)) huv
  simp only at hcoef
  rw [coeff_mul_mk U _ (fun i hi => (hmin i hi).1), coeff_mul_mk v _ (fun i hi => (hmin i hi).2)]
    at hcoef
  simp only [AddMemClass.coe_add, MulMemClass.coe_mul, AddSubmonoidClass.coe_finsetSum]
    at hcoef
  -- a common level `m ≥ n + 1` for all coefficients involved
  obtain ⟨m₁, hm₁, hU⟩ := exists_level (ι := ι) (Finset.range n)
    (fun q => ((coeff (a + n - q) U : Rinf ι) : K)) (fun _ _ => Subtype.property _) (n + 1)
  obtain ⟨m, hm, hV⟩ := exists_level (ι := ι) (Finset.range n)
    (fun q => ((coeff (a + n - q) v : Rinf ι) : K)) (fun _ _ => Subtype.property _) m₁
  set j := m - (n + 1)
  have hmj : n + 1 + j = m := by omega
  have hU' : ∀ q ∈ Finset.range n, ((coeff (a + n - q) U : Rinf ι) : K) ∈ Rk ι (n + 1 + j) :=
    fun q hq => hmj ▸ Rk_mono ι hm (hU q hq)
  have hV' : ∀ q ∈ Finset.range n, ((coeff (a + n - q) v : Rinf ι) : K) ∈ Rk ι (n + 1 + j) :=
    fun q hq => hmj ▸ hV q hq
  -- project with `Qd (n+1) j`
  have hproj : ∀ (c : K) (W : ℕ → K) (jj : ℕ), (jj = 0 ∨ jj = 1) → c ∈ Rk ι n →
      (∀ q ∈ Finset.range n, W q ∈ Rk ι (n + 1 + j)) →
      Qd ι (n + 1) j (c * gen ι n jj + ∑ q ∈ Finset.range n, W q * gen ι q jj) =
        c * gen ι n jj + ∑ q ∈ Finset.range n, Qd ι (n + 1) j (W q) * gen ι q jj := by
    intro c W jj hjj hc hW
    have hg : ∀ q < n + 1, gen ι q jj ∈ Rk ι (n + 1) := fun q hq => gen_mem_of_lt ι hq hjj
    have hcg : c * gen ι n jj ∈ Rk ι (n + 1) :=
      (Rk ι _).mul_mem (Rk_le_succ ι n hc) (hg n (by omega))
    have hterm : ∀ q ∈ Finset.range n, W q * gen ι q jj ∈ Rk ι (n + 1 + j) := fun q hq =>
      (Rk ι _).mul_mem (hW q hq)
        (Rk_mono ι (by omega) (hg q (by simp at hq; omega)))
    rw [Qd_add hK (Rk_mono ι (by omega) hcg) (Subalgebra.sum_mem _ hterm),
      Qd_of_mem hK hcg, Qd_sum hK _ _ hterm]
    refine congrArg _ (Finset.sum_congr rfl fun q hq => ?_)
    exact Qd_mul_right hK (hW q hq) (hg q (by simp at hq; omega))
  have heq := congrArg (Qd ι (n + 1) j) hcoef
  rw [hproj _ _ 0 (Or.inl rfl) hUa hU', hproj _ _ 1 (Or.inr rfl) hVa hV'] at heq
  have hQU : ∀ q < n, Qd ι (n + 1) j ((coeff (a + n - q) U : Rinf ι) : K) ∈ Rk ι (n + 1) :=
    fun q hq => Qd_mem hK (hU' q (Finset.mem_range.2 hq))
  have hQV : ∀ q < n, Qd ι (n + 1) j ((coeff (a + n - q) v : Rinf ι) : K) ∈ Rk ι (n + 1) :=
    fun q hq => Qd_mem hK (hV' q (Finset.mem_range.2 hq))
  have hu0 := core hK (Or.inl rfl) (Or.inr rfl) (by norm_num) hUa hVa _ _ hQU hQV heq
  have hv0 := core hK (Or.inr rfl) (Or.inl rfl) (by norm_num) hVa hUa _ _ hQV hQU heq.symm
  rcases ha with ha | ha
  · exact ha (Subtype.ext hu0)
  · exact ha (Subtype.ext hv0)

omit hK in
/-- **Kerr (1982), mirrored**: an Ore domain whose power series ring is not Ore. -/
theorem exists_witness : ∃ (R : Type) (_ : Ring R), P_69.left R ∧ ¬ P_94.left R⟦X⟧ := by
  obtain ⟨K, _, ι, hK⟩ := hasUniversalFieldOfFractions_freeAlgebra ℚ (ℕ × ℕ)
  have : CharZero K := charZero hK
  exact ⟨Rinf ι, inferInstance, P_69_left_Rinf hK, not_P_94_left_powerSeries_Rinf hK⟩

end DartLean.R_100229
