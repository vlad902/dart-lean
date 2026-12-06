module

public import DartLean.Slop.Rings.R_223.Entries
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import DartLean.Slop.RingTheorems.T_254
public import DartLean.Slop.Localization.OpNonZeroDivisors
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-! # `R_223` is right Ore but not left Ore (`PROP_000094`)

Read `t ∈ R_223 = R_222⟦X⟧` as an upper triangular `ω × ω` matrix over `ℚ⟦X⟧` (`R_223.ent`).

* **Not left Ore.**  Mathlib's `OreSet` is the left Ore condition `s' r = r' s`.  Take the regular
  element `s = D = diag(X, X², X³, …)` and `r = g`, the constant whose row `0` is all ones.  If
  `t g = b D` then row `0` gives `t₀₀ = b₀ⱼ X^{j+1}` for every `j`, so `t₀₀ = 0`; then
  `t E₀₀ = 0`, so `t` is not regular.
* **Right Ore.**  For regular `s` and any `a` we need regular `t` and some `b` with `a t = s b`.
  Every diagonal entry of a regular `s` is nonzero (`P94.ent_diag_ne_zero`), so each upper-left
  block `S_j` (rows/columns `0..j`) has determinant `δ_j ≠ 0`, and `δ_j c_j = X^{v_j}` for some
  `c_j`.  Column `j` of `b` is `X^{j+1} c_j adj(S_j) a_{·j}`, which solves
  `S_j b_{·j} = X^{N_j} a_{·j}` with `N_j = j + 1 + v_j`; take `t = diag(X^{N_j})`.  Column `j` of
  `b` is divisible by `X^{j+1}`, so each `X`-degree `d` of `b` has nonzero rows only below `d`,
  and likewise for `t` (`N_j > j`): both lie in `R_223`.  This matches DaRT's argument, which
  works over `ℚ((X))` instead of with adjugates. -/

/-! ## Helpers: building elements from entries, diagonal elements, regular elements

Helpers for the Ore cells of `R_223 = R_222⟦X⟧`.

* `ofE c` is the element of `R_222` with entries `c i j` on and above the diagonal, provided all
  rows from some point on vanish; `ofEnt P` is the element of `R_223` with entries `P i j`
  (`i ≤ j`), provided every `X`-degree has only finitely many nonzero rows.
* `diag p` is the diagonal element with entries `p i`; when all `p i ≠ 0` it is regular.
* A regular element of `R_223` has all diagonal entries nonzero: if `s_{mm} = 0`, the upper-left
  `(m+1) × (m+1)` block of `s` is a singular upper triangular matrix over the domain `ℚ⟦X⟧`, so it
  kills a nonzero vector `v`, and `s` kills the nonzero element with column `m` equal to `v`. -/

namespace DartLean

open R_222

namespace R_223.P94

open EndFinsupp PowerSeries Matrix

/-- The upper triangular endomorphism with entries `c i j` (`i ≤ j`). -/
noncomputable def endOfE (c : ℕ → ℕ → ℚ) : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun j => Finsupp.onFinset (Finset.range (j + 1))
      (fun i => if i ≤ j then c i j else 0) (fun i hi => by
        rw [Finset.mem_range]; by_contra h; exact hi (ite_eq_right (by omega)))

theorem entry_endOfE (c : ℕ → ℕ → ℚ) (i j : ℕ) :
    entry (endOfE c) i j = if i ≤ j then c i j else 0 := by
  simp only [endOfE, entry_def, Finsupp.linearCombination_single, one_smul,
    Finsupp.onFinset_apply]

theorem endOfE_mem {c : ℕ → ℕ → ℚ} {n : ℕ} (hc : ∀ i j, n ≤ i → c i j = 0) :
    endOfE c ∈ R_222Sub := by
  refine ⟨fun i j hji => by rw [entry_endOfE, ite_eq_right (by omega)], 0, n, fun i hi v => ?_⟩
  rw [zero_mul, endOfE, Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finsupp.smul_apply, Finsupp.onFinset_apply, hc i j hi, ite_self, smul_zero]

/-- The element of `R_222` with entries `c i j` (`i ≤ j`), all rows `≥ n` being zero. -/
noncomputable def ofE (c : ℕ → ℕ → ℚ) (n : ℕ) (hc : ∀ i j, n ≤ i → c i j = 0) : R_222 :=
  ⟨endOfE c, endOfE_mem hc⟩

theorem e_ofE (c : ℕ → ℕ → ℚ) (n : ℕ) (hc : ∀ i j, n ≤ i → c i j = 0) (i j : ℕ) :
    e (ofE c n hc) i j = if i ≤ j then c i j else 0 :=
  entry_endOfE c i j

/-- The element of `R_223` with entries `P i j` (`i ≤ j`); every `X`-degree must have only
finitely many nonzero rows. -/
noncomputable def ofEnt (P : ℕ → ℕ → ℚ⟦X⟧)
    (hP : ∀ d, ∃ n, ∀ i j, n ≤ i → coeff d (P i j) = 0) : R_223 :=
  PowerSeries.mk fun d => ofE (fun i j => coeff d (P i j)) (hP d).choose (hP d).choose_spec

theorem ent_ofEnt (P : ℕ → ℕ → ℚ⟦X⟧) (hP : ∀ d, ∃ n, ∀ i j, n ≤ i → coeff d (P i j) = 0)
    (i j : ℕ) : ent (ofEnt P hP) i j = if i ≤ j then P i j else 0 := by
  rw [ofEnt, ent_mk]
  ext d
  rw [coeff_mk, e_ofE]
  split_ifs <;> simp

/-- The diagonal element `diag(p 0, p 1, …)`. -/
noncomputable def diag (p : ℕ → ℚ⟦X⟧) (hp : ∀ d, ∃ n, ∀ i, n ≤ i → coeff d (p i) = 0) : R_223 :=
  ofEnt (fun i j => if i = j then p i else 0) fun d => by
    obtain ⟨n, hn⟩ := hp d
    exact ⟨n, fun i j hi => by split_ifs <;> simp [hn i hi]⟩

theorem ent_diag (p : ℕ → ℚ⟦X⟧) (hp : ∀ d, ∃ n, ∀ i, n ≤ i → coeff d (p i) = 0) (i j : ℕ) :
    ent (diag p hp) i j = if i = j then p i else 0 := by
  rw [diag, ent_ofEnt]
  split_ifs <;> first | rfl | omega

theorem ent_diag_mul (p : ℕ → ℚ⟦X⟧) (hp : ∀ d, ∃ n, ∀ i, n ≤ i → coeff d (p i) = 0)
    (y : R_223) (i j : ℕ) : ent (diag p hp * y) i j = p i * ent y i j := by
  rw [ent_mul, Finset.sum_eq_single i]
  · rw [ent_diag, ite_eq_left rfl]
  · intro k _ hk; rw [ent_diag, ite_eq_right (Ne.symm hk), zero_mul]
  · intro hi
    rw [Finset.mem_range] at hi
    rw [ent_eq_zero_of_lt y (by omega)]; simp

theorem ent_mul_diag (p : ℕ → ℚ⟦X⟧) (hp : ∀ d, ∃ n, ∀ i, n ≤ i → coeff d (p i) = 0)
    (y : R_223) (i j : ℕ) : ent (y * diag p hp) i j = ent y i j * p j := by
  rw [ent_mul, Finset.sum_eq_single j]
  · rw [ent_diag, ite_eq_left rfl]
  · intro k _ hk; rw [ent_diag, ite_eq_right hk, mul_zero]
  · intro hj; exact absurd (Finset.self_mem_range_succ j) hj

theorem diag_mem_nonZeroDivisors (p : ℕ → ℚ⟦X⟧)
    (hp : ∀ d, ∃ n, ∀ i, n ≤ i → coeff d (p i) = 0) (hp0 : ∀ i, p i ≠ 0) :
    diag p hp ∈ nonZeroDivisors R_223 := by
  refine mem_nonZeroDivisors_iff.mpr ⟨fun y hy => ent_ext fun i j => ?_,
    fun y hy => ent_ext fun i j => ?_⟩
  · have := congrArg (fun t => ent t i j) hy
    simp only [ent_diag_mul, ent_zero] at this
    rw [ent_zero]
    exact (mul_eq_zero.mp this).resolve_left (hp0 i)
  · have := congrArg (fun t => ent t i j) hy
    simp only [ent_mul_diag, ent_zero] at this
    rw [ent_zero]
    exact (mul_eq_zero.mp this).resolve_right (hp0 j)

/-- The upper-left `(m+1) × (m+1)` block of `s`, a matrix over `ℚ⟦X⟧`. -/
noncomputable def blk (s : R_223) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ⟦X⟧ :=
  fun i k => ent s i k

theorem blk_isUpperTriangular (s : R_223) (m : ℕ) : (blk s m).IsUpperTriangular :=
  fun _ _ h => ent_eq_zero_of_lt s h

theorem det_blk (s : R_223) (m : ℕ) : (blk s m).det = ∏ k ∈ Finset.range (m + 1), ent s k k := by
  rw [Matrix.det_of_isUpperTriangular (blk_isUpperTriangular s m)]
  exact Fin.prod_univ_eq_prod_range (fun k => ent s k k) (m + 1)

/-- Extend a vector on `Fin (m+1)` by zero. -/
noncomputable def ext0 {m : ℕ} (v : Fin (m + 1) → ℚ⟦X⟧) (k : ℕ) : ℚ⟦X⟧ :=
  if h : k < m + 1 then v ⟨k, h⟩ else 0

/-- Row `i ≤ m` of `s` against a vector supported on `0..m` is the `i`-th entry of `blk s m *ᵥ v`.
-/
theorem sum_ent_ext0 (s : R_223) {m : ℕ} (v : Fin (m + 1) → ℚ⟦X⟧) (i : Fin (m + 1)) :
    ∑ k ∈ Finset.range (m + 1), ent s i k * ext0 v k = (blk s m *ᵥ v) i := by
  rw [Matrix.mulVec, dotProduct, ← Fin.sum_univ_eq_sum_range (fun k => ent s i k * ext0 v k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ext0, blk, k.isLt]

theorem sum_ent_eq_zero_of_lt (s : R_223) (f : ℕ → ℚ⟦X⟧) {i m : ℕ} (h : m < i) :
    ∑ k ∈ Finset.range (m + 1), ent s i k * f k = 0 :=
  Finset.sum_eq_zero fun k hk => by
    rw [Finset.mem_range] at hk
    rw [ent_eq_zero_of_lt s (by omega), zero_mul]

/-- A regular element of `R_223` has all diagonal entries nonzero. -/
theorem ent_diag_ne_zero {s : R_223} (hs : s ∈ nonZeroDivisors R_223) (m : ℕ) :
    ent s m m ≠ 0 := by
  intro h0
  have hdet : (blk s m).det = 0 := by
    rw [det_blk]
    exact Finset.prod_eq_zero (Finset.self_mem_range_succ m) h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x : R_223 := ofEnt (fun i j => if j = m then ext0 v i else 0) fun d =>
    ⟨m + 1, fun i j hi => by
      split_ifs
      · rw [ext0, dite_eq_right (by omega), map_zero]
      · rw [map_zero]⟩
  have hx : ∀ i j, ent x i j = if j = m then ext0 v i else 0 := by
    intro i j
    rw [ent_ofEnt]
    split_ifs with h1 h2 h2 <;> first | rfl | (subst h2; rw [ext0, dite_eq_right (by omega)])
  have hsx : s * x = 0 := ent_ext fun i j => by
    rw [ent_mul, ent_zero]
    by_cases hj : j = m
    · subst hj
      simp only [hx]
      by_cases hi : i < j + 1
      · exact (sum_ent_ext0 s v ⟨i, hi⟩).trans (congrFun hMv _)
      · exact sum_ent_eq_zero_of_lt s _ (by omega)
    · simp [hx, hj]
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hv
  have hx0 := (mem_nonZeroDivisors_iff.mp hs).1 x hsx
  have := congrArg (fun t => ent t l m) hx0
  simp only [hx, ent_zero, ext0, dite_eq_left l.isLt] at this
  exact hl this

open MulOpposite

/-- The element of `R_222` whose row `0` is all ones and whose other rows vanish. -/
noncomputable def g0 : R_222 :=
  ofE (fun i _ => if i = 0 then 1 else 0) 1 fun _ _ hi => ite_eq_right (by omega)

theorem e_g0 (i j : ℕ) : e g0 i j = if i = 0 then 1 else 0 := by
  rw [g0, e_ofE]
  split_ifs <;> first | rfl | omega

/-- `g0` as a constant power series. -/
noncomputable def G : R_223 := (C g0 : R_222⟦X⟧)

/-- `diag(X, X², X³, …)`. -/
noncomputable def D : R_223 :=
  diag (fun i => X ^ (i + 1)) fun d => ⟨d, fun i hi => by rw [coeff_X_pow, ite_eq_right (by omega)]⟩

theorem D_mem : D ∈ nonZeroDivisors R_223 :=
  diag_mem_nonZeroDivisors _ _ fun _ => pow_ne_zero _ X_ne_zero

theorem not_left_ore {t b : R_223} (ht : t ∈ nonZeroDivisors R_223) (h : t * G = b * D) :
    False := by
  have h00 : ent t 0 0 = 0 := by
    ext m
    have hj := congrArg (fun u => ent u 0 m) h
    simp only [D] at hj
    rw [ent_mul_diag, ent_mul, Finset.sum_eq_single 0] at hj
    · rw [G, ent_C, e_g0, ite_eq_left rfl, map_one, mul_one] at hj
      rw [hj, map_zero, mul_comm, coeff_X_pow_mul', ite_eq_right (by omega)]
    · intro k _ hk
      rw [G, ent_C, e_g0, ite_eq_right hk, map_zero, mul_zero]
    · intro h0; simp at h0
  have hz : t * (show R_223 from C (E 0 0)) = 0 := ent_ext fun i j => by
    rw [ent_mul, ent_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [ent_C, e_E le_rfl]
    by_cases hk : k = 0
    · subst hk
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [h00, zero_mul]
      · rw [ent_eq_zero_of_lt t hi, zero_mul]
    · simp [hk]
  have h0 := congrArg (fun u => ent u 0 0) ((mem_nonZeroDivisors_iff.mp ht).1 _ hz)
  simp [ent_C, e_E, ent_zero] at h0

/-- The right Ore condition in `R_223`: for regular `s` and any `a` there are a regular `t` and
some `b` with `a t = s b`. -/
theorem right_ore (a s : R_223) (hs : s ∈ nonZeroDivisors R_223) :
    ∃ t ∈ nonZeroDivisors R_223, ∃ b : R_223, a * t = s * b := by
  have hdet (j : ℕ) : (blk s j).det ≠ 0 := by
    rw [det_blk]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => ent_diag_ne_zero hs k
  have hc (j : ℕ) : ∃ c : ℚ⟦X⟧, ∃ v : ℕ, (blk s j).det * c = X ^ v := by
    obtain ⟨u, hu⟩ : ∃ u, divXPowOrder (blk s j).det * u = 1 :=
      ⟨_, PowerSeries.mul_inv_cancel _ ((constantCoeff_divXPowOrder_eq_zero_iff).not.mpr (hdet j))⟩
    refine ⟨u, (blk s j).det.order.toNat, ?_⟩
    calc (blk s j).det * u
        = X ^ (blk s j).det.order.toNat * divXPowOrder (blk s j).det * u := by
          rw [X_pow_order_mul_divXPowOrder]
      _ = X ^ (blk s j).det.order.toNat := by rw [mul_assoc, hu, mul_one]
  choose c v hcv using hc
  let N : ℕ → ℕ := fun j => j + 1 + v j
  let β : (j : ℕ) → Fin (j + 1) → ℚ⟦X⟧ := fun j =>
    (X ^ (j + 1) * c j) • (adjugate (blk s j) *ᵥ fun k => ent a k j)
  have hβ (j : ℕ) : blk s j *ᵥ β j = (X : ℚ⟦X⟧) ^ N j • fun k : Fin (j + 1) => ent a k j := by
    simp only [β, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul]
    congr 1
    rw [mul_assoc, mul_comm (c j), hcv, ← pow_add]
  have hβd (j : ℕ) (k : Fin (j + 1)) (d : ℕ) (hd : d < j + 1) : coeff d (β j k) = 0 := by
    simp only [β, Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, coeff_X_pow_mul', ite_eq_right (by omega)]
  let t : R_223 := diag (fun j => X ^ N j) fun d =>
    ⟨d, fun i hi => by rw [coeff_X_pow, ite_eq_right (by simp only [N]; omega)]⟩
  let b : R_223 := ofEnt (fun i j => ext0 (β j) i) fun d => ⟨d, fun i j hi => by
    rw [ext0]
    split_ifs with h
    · exact hβd j _ d (by omega)
    · rw [map_zero]⟩
  refine ⟨t, diag_mem_nonZeroDivisors _ _ fun _ => pow_ne_zero _ X_ne_zero, b,
    ent_ext fun i j => ?_⟩
  rw [ent_mul_diag, ent_mul]
  have hb : ∑ k ∈ Finset.range (j + 1), ent s i k * ent b k j =
      ∑ k ∈ Finset.range (j + 1), ent s i k * ext0 (β j) k :=
    Finset.sum_congr rfl fun k hk => by
      rw [Finset.mem_range] at hk
      rw [ent_ofEnt, ite_eq_left (by omega)]
  rw [hb]
  by_cases hi : i < j + 1
  · rw [sum_ent_ext0 s (β j) ⟨i, hi⟩, hβ, Pi.smul_apply, smul_eq_mul, mul_comm]
  · rw [sum_ent_eq_zero_of_lt s _ (by omega), ent_eq_zero_of_lt a (by omega), zero_mul]

end R_223.P94

open R_223.P94 MulOpposite

/-- `R_223` is not left Ore (`PROP_000094`, left). -/
@[dart_ring_property]
theorem not_P_94_left_R_223 : ¬ P_94.left R_223 := by
  rintro ⟨inst⟩
  exact not_left_ore (inst.oreDenom G ⟨D, D_mem⟩).property
    (inst.ore_eq G ⟨D, D_mem⟩)

/-- `R_223` is right Ore (`PROP_000094`, right). -/
@[dart_ring_property]
theorem P_94_right_R_223 : P_94.right R_223 := by
  refine ⟨T_254Aux.oreSetOfExists fun r s => ?_⟩
  obtain ⟨t, ht, b, hab⟩ := right_ore r.unop s.val.unop (unop_mem_nonZeroDivisors s.property)
  exact ⟨⟨op t, op_mem_nonZeroDivisors ht⟩, op b, unop_injective hab⟩

end DartLean
