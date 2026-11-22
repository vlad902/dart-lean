module

public import DartLean.Slop.EventuallyToeplitz.ScalarCaseAux
public import DartLean.Slop.EventuallyToeplitz.ScalarColumn

@[expose] public section

namespace DartLean

namespace Ster2014

universe u v

/-! # Stage 7b, part 2: the non-power-series scalar case (milestones M4–M6)

J. Šter, *The clean property is not a Morita invariant*, J. Algebra **420** (2014) 15–38,
Theorem 6.2, pp. 35–37.  The two unit criteria of stage S4 (`UnitCriterion.lean`) enter as
hypotheses `hcrit`, `hcoe` (their exact statements), so that this file does not depend on S4's
proof state; `ScalarCase.lean` discharges them with `isUnit_of_blockTriangular` and
`isUnit_of_isUnit_coe`.
-/

open SterS P53 SterT54 ScalarAux Matrix

/-! ### Units from power series -/

section Units

variable {A : Type u} [Ring A] {F : Type v} [Field F] [Algebra F A]

/-- `toepL ψ` is a unit of `M_ℕ(A)` when `ψ` is a power series with `ψ₀ ≠ 0`. -/
theorem isUnit_toepS_of_isPS {ψ : LaurentSeries F} (hψ : IsPS ψ) (h0 : ψ.coeff 0 ≠ 0) :
    IsUnit (toepS ψ : ↥(sub A F)) := by
  have hinv := isPS_inv_of_coeff_zero_ne_zero hψ h0
  have hne : ψ ≠ 0 := fun h => h0 (by rw [h]; rfl)
  exact ⟨⟨toepS ψ, toepS ψ⁻¹,
    by rw [← toepS_mul_of_isPS hψ, mul_inv_cancel₀ hne, toepS_one],
    by rw [← toepS_mul_of_isPS hinv, inv_mul_cancel₀ hne, toepS_one]⟩, rfl⟩

theorem isUnit_toepL_of_isPS {ψ : LaurentSeries F} (hψ : IsPS ψ) (h0 : ψ.coeff 0 ≠ 0) :
    IsUnit (toepL A ψ) :=
  (isUnit_toepS_of_isPS (A := A) hψ h0).map (sub A F).subtype

end Units

/-- Block arithmetic: the only block `j` containing row `r + i k` (`r < k`) is `i`. -/
theorem blk_uniq {k r i j : ℕ} (hr : r < k) (h1 : j * k ≤ r + i * k)
    (h2 : r + i * k < j * k + k) : j = i := by
  rcases lt_trichotomy j i with h | h | h
  · have := Nat.mul_le_mul_right k (show j + 1 ≤ i by omega)
    rw [add_mul, one_mul] at this
    omega
  · exact h
  · have := Nat.mul_le_mul_right k (show i + 1 ≤ j by omega)
    rw [add_mul, one_mul] at this
    omega

/-! ### The non-power-series case -/

section Main

variable {R : Type u} [Ring R] [Nontrivial R] {F : Type v} [Field F] [Algebra F R]

/-- **Šter, Theorem 6.2, scalar case with `ψ(a) ∉ F⟦X⟧`** (pp. 35–37), `n = m + 1`,
`k = −order φ ≥ 1`. -/
theorem isCleanElem_scalar_of_order_neg (hR : IsClean R) {m : ℕ} (a b : Fin (m + 2) → R)
    (hab : ∀ i j, a i * b j = if i = j then 1 else 0) (hba : ∑ i, b i * a i = 1)
    (φ : LaurentSeries F) {k : ℕ} (hk : 0 < k) (hord : φ.order = -(k : ℤ))
    (hcrit : ∀ {M Υ : SterS.E R} {m p : ℕ}, IsUnit Υ →
      (∀ j, j < m → ∀ i, p ≤ i → entry M i j = 0) →
      (∀ i j, entry M (i + p) (j + m) = entry Υ i j) →
      ∀ (K' : Matrix (Fin m) (Fin p) R),
      K' * Matrix.of (fun (i : Fin p) (j : Fin m) => entry M i j) = 1 →
      Matrix.of (fun (i : Fin p) (j : Fin m) => entry M i j) * K' = 1 → IsUnit M)
    (hcoe : ∀ {x : ↥(sub R F)}, IsUnit (x : SterS.E R) → symbol R F x ≠ 0 → IsUnit x) :
    IsCleanElem (Matrix.scalar (Fin (m + 1)) (toepS φ : ↥(sub R F))) := by
  classical
  have hφ0 : φ ≠ 0 := by
    intro h
    rw [h, HahnSeries.order_zero] at hord
    omega
  have hlead : φ.coeff (-(k : ℤ)) ≠ 0 := by
    rw [← hord]
    exact fun h => hφ0 (HahnSeries.coeff_order_eq_zero.1 h)
  have hlow0 : ∀ z : ℤ, z < -(k : ℤ) → φ.coeff z = 0 := fun z hz =>
    HahnSeries.coeff_eq_zero_of_lt_order (by rw [hord]; exact hz)
  -- the blocks `T₀`, `T₁` of `a = toepS φ`
  set T₀F : Matrix (Fin k) (Fin k) F := Matrix.of fun p q => φ.coeff ((q : ℤ) - p - k)
  set T₀ : Matrix (Fin k) (Fin k) R :=
    Matrix.of fun p q => algebraMap F R (φ.coeff ((q : ℤ) - p - k)) with hT₀
  set T₁ : Matrix (Fin k) (Fin k) R :=
    Matrix.of fun p q => algebraMap F R (φ.coeff ((q : ℤ) - p)) with hT₁
  have hT₀F : IsUnit T₀F := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
    · refine isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun p _ => ?_)
      simpa [T₀F] using hlead
    · intro p q hpq
      exact hlow0 _ (by simp only [id] at hpq; have := Fin.lt_def.1 hpq; omega)
  have hT₀u : IsUnit T₀ := by
    have := hT₀F.map (algebraMap F R).mapMatrix
    convert this using 1
    ext p q
    simp [T₀, T₀F]
  obtain ⟨Tu, hTu⟩ := hT₀u
  -- `K`, `K'`, and `K_n = E + U`
  obtain ⟨K, K', hKK', hK'K⟩ := exists_blockIso a b hab hba k
  obtain ⟨E, U, hE, hU, hEU⟩ := hR.matrix k hk (K (Fin.last (m + 1)))
  obtain ⟨Uu, rfl⟩ := hU
  set U' : Matrix (Fin k) (Fin k) R := ↑Uu⁻¹
  set T₀' : Matrix (Fin k) (Fin k) R := ↑Tu⁻¹
  have hTT' : T₀ * T₀' = 1 := by rw [← hTu]; exact Tu.mul_inv
  have hT'T : T₀' * T₀ = 1 := by rw [← hTu]; exact Tu.inv_mul
  have hUU' : (Uu : Matrix (Fin k) (Fin k) R) * U' = 1 := Uu.mul_inv
  have hU'U : U' * (Uu : Matrix (Fin k) (Fin k) R) = 1 := Uu.inv_mul
  have hEE : E * E = E := hE
  set X1 : Matrix (Fin k) (Fin k) R := (K ⟨m + 1 - 1, by omega⟩ - T₁) * U' * E with hX1
  set Xs : Fin m → Matrix (Fin k) (Fin k) R := fun j => K ⟨j, by omega⟩ * U' * E with hXs
  set V : Matrix (Fin k) (Fin k) R := -(T₀ * U')
  set W : Matrix (Fin k) (Fin k) R := (1 - X1) * (-((Uu : Matrix (Fin k) (Fin k) R) * T₀'))
  have hX1E : X1 * E = X1 := by rw [hX1, Matrix.mul_assoc _ E E, hEE]
  have hXsE : ∀ j, Xs j * E = Xs j := fun j => by
    simp only [hXs]; rw [Matrix.mul_assoc _ E E, hEE]
  have hWVE : X1 + W * (V * E) = E := by
    have : W * (V * E) = (1 - X1) * E := by
      simp only [W, V, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc T₀' T₀, hT'T, Matrix.one_mul, ← Matrix.mul_assoc _ U', hUU',
        Matrix.one_mul]
    rw [this, Matrix.sub_mul, Matrix.one_mul, hX1E]
    abel
  -- Šter's `g` and `xᵢ`, as `2k × 2k` blocks
  set Cm : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R := fromBlocks X1 0 (V * E) 0
  set Rm : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R := fromBlocks 1 W 0 0
  set P : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R := fromBlocks E 0 0 0
  set Cx : Fin m → Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R := fun j => fromBlocks (Xs j) 0 0 0
  have hRC : Rm * Cm = P := by
    simp only [Rm, Cm, P, fromBlocks_multiply]
    simp [hWVE]
  have hCP : Cm * P = Cm := by
    simp only [Cm, P, fromBlocks_multiply]
    simp [hX1E, Matrix.mul_assoc, hEE]
  have hCxP : ∀ j, Cx j * P = Cx j := fun j => by
    simp only [Cx, P, fromBlocks_multiply]
    simp [hXsE]
  have hG : Cm * Rm = fromBlocks X1 (X1 * W) (V * E) (V * E * W) := by
    simp only [Cm, Rm, fromBlocks_multiply]
    simp
  have hGx : ∀ j, Cx j * Rm = fromBlocks (Xs j) (Xs j * W) 0 0 := fun j => by
    simp only [Cx, Rm, fromBlocks_multiply]
    simp
  set g : ↥(sub R F) := emb R F k (Cm * Rm) with hg_def
  set xs : Fin m → ↥(sub R F) := fun j => emb R F k (Cx j * Rm) with hxs_def
  have hg : g * g = g := by
    rw [hg_def, ← map_mul]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Rm, hRC, ← Matrix.mul_assoc, hCP]
  have hxg : ∀ j, xs j * g = xs j := fun j => by
    simp only [hxs_def, hg_def]
    rw [← map_mul]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Rm, hRC, ← Matrix.mul_assoc, hCxP]
  have hcx : ∀ j, cS R F k * xs j = 0 := fun j => by
    apply Subtype.ext
    refine ext_entry fun i q => ?_
    rw [entry_cS_mul]
    refine entry_emb_eq_zero_of_inr k (fun i' j' => ?_) (by omega) q
    rw [hGx]
    rcases j' with j' | j' <;> simp
  -- `c a` is the unit `toepS (X^k φ)`
  set ψk : LaurentSeries F := HahnSeries.single (k : ℤ) 1 * φ with hψk
  have hψk_coeff : ∀ z : ℤ, ψk.coeff z = φ.coeff (z - k) := fun z => by
    rw [hψk, show z = (z - k) + k by ring, HahnSeries.coeff_single_mul_add, one_mul]
    ring_nf
  have hψkPS : IsPS ψk := fun z hz => by rw [hψk_coeff]; exact hlow0 _ (by omega)
  have hψk0 : ψk.coeff 0 ≠ 0 := by rw [hψk_coeff]; simpa using hlead
  have hca : cS R F k * toepS φ = toepS ψk := by
    rw [cS, ← toepS_mul_of_isPS (isPS_single_nat k)]
  -- the element `x`
  set t : ↥(sub R F) := toepS φ
  set x : ↥(sub R F) := bS R F k ^ m * (t - g) -
    ∑ j : Fin m, bS R F k ^ (j : ℕ) * (1 - bS R F k * cS R F k) * xs j with hxdef
  have hxe : ∀ I q : ℕ, entry (x : SterS.E R) I q =
      (if m * k ≤ I then entry (toepL R φ) (I - m * k) q - entry (g : SterS.E R) (I - m * k) q
        else 0) -
      ∑ j : Fin m, (if (j : ℕ) * k ≤ I ∧ I < (j : ℕ) * k + k then
        entry (xs j : SterS.E R) (I - (j : ℕ) * k) q else 0) := by
    intro I q
    have hc : (x : SterS.E R) = ((bS R F k ^ m * (t - g) : ↥(sub R F)) : SterS.E R) -
        ∑ j : Fin m, ((bS R F k ^ (j : ℕ) * (1 - bS R F k * cS R F k) * xs j :
          ↥(sub R F)) : SterS.E R) := by
      simp only [hxdef, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum]
    rw [hc, entry_sub, entry_sum, entry_bS_pow_mul]
    congr 1
    (refine Finset.sum_congr rfl fun j _ => ?_; rw [entry_bS_pow_rho_mul])
  -- entries of `g` and `xᵢ`
  have hg_top : ∀ r q : Fin k, entry (g : SterS.E R) r q = X1 r q := fun r q => by
    rw [hg_def, entry_emb_of_lt k _ r.isLt q.isLt, hG]
    simp
  have hg_bot : ∀ r q : Fin k, entry (g : SterS.E R) (r + k) q = (V * E) r q := fun r q => by
    rw [hg_def, entry_emb_of_ge k _ (by omega) (by omega) q.isLt, hG]
    simp
  have hg_low : ∀ p q : ℕ, k + k ≤ p → entry (g : SterS.E R) p q = 0 := fun p q hp =>
    entry_emb_of_row_ge k _ hp q
  have hxs_top : ∀ j (r q : Fin k), entry (xs j : SterS.E R) r q = Xs j r q := fun j r q => by
    simp only [hxs_def]
    rw [entry_emb_of_lt k _ r.isLt q.isLt, hGx]
    simp
  -- the first `k` columns of `x`: Šter's column (`scalarCol`)
  have hcorner : ∀ (i : Fin (m + 2)) (r q : Fin k),
      entry (x : SterS.E R) (r + k * i) q = scalarCol K E U' T₀ T₁ i r q := by
    intro i r q
    have hr := r.isLt
    rw [hxe, mul_comm k (i : ℕ)]
    simp only [scalarCol]
    by_cases h1 : (i : ℕ) + 1 < m + 1
    · rw [ite_eq_left h1]
      have hlt : ¬ m * k ≤ r + i * k := by
        have := Nat.mul_le_mul_right k (show (i : ℕ) + 1 ≤ m by omega)
        rw [add_mul, one_mul] at this
        omega
      rw [ite_eq_right hlt, zero_sub, Finset.sum_eq_single ⟨i, by omega⟩]
      · rw [ite_eq_left ⟨by simp, by simp; omega⟩]
        simp only [Nat.add_sub_cancel]
        rw [hxs_top ⟨i, by omega⟩ r q, Matrix.neg_apply]
      · intro j _ hj
        rw [ite_eq_right]
        rintro ⟨c1, c2⟩
        exact hj (Fin.ext (blk_uniq r.isLt c1 c2))
      · simp
    · rw [ite_eq_right h1]
      have hsum : ∀ I : ℕ, m * k ≤ I → ∑ j : Fin m, (if (j : ℕ) * k ≤ I ∧ I < (j : ℕ) * k + k
          then entry (xs j : SterS.E R) (I - (j : ℕ) * k) q else 0) = 0 := by
        intro I hI
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [ite_eq_right]
        rintro ⟨_, c2⟩
        have := Nat.mul_le_mul_right k (show (j : ℕ) + 1 ≤ m by omega)
        rw [add_mul, one_mul] at this
        omega
      by_cases h2 : (i : ℕ) + 1 = m + 1
      · rw [ite_eq_left h2]
        have hi : (i : ℕ) = m := by omega
        rw [hi, ite_eq_left (by omega), hsum _ (by omega), sub_zero, Nat.add_sub_cancel, hg_top,
          entry_toepL]
        simp [T₁, X1, Matrix.sub_apply]
      · rw [ite_eq_right h2]
        have hi : (i : ℕ) = m + 1 := by omega
        have e1 : (r : ℕ) + (m + 1) * k - m * k = r + k := by rw [add_mul, one_mul]; omega
        rw [hi, ite_eq_left (by rw [add_mul, one_mul]; omega), hsum _ (by rw [add_mul, one_mul]; omega),
          sub_zero, e1, hg_bot, entry_toepL]
        simp only [V, T₀, Matrix.add_apply, Matrix.of_apply, Matrix.neg_mul,
          Matrix.neg_apply, sub_neg_eq_add, Matrix.mul_assoc]
        push_cast
        ring_nf
  -- rows `≥ (m+2) k` of the first `k` columns vanish
  have hmk : (m + 2) * k = m * k + k + k := by ring
  have hsum0 : ∀ I q : ℕ, m * k ≤ I → ∑ j : Fin m, (if (j : ℕ) * k ≤ I ∧ I < (j : ℕ) * k + k
      then entry (xs j : SterS.E R) (I - (j : ℕ) * k) q else 0) = 0 := by
    intro I q hI
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right]
    rintro ⟨_, c2⟩
    have := Nat.mul_le_mul_right k (show (j : ℕ) + 1 ≤ m by omega)
    rw [add_mul, one_mul] at this
    omega
  have hlowx : ∀ j, j < k → ∀ i, (m + 2) * k ≤ i → entry (x : SterS.E R) i j = 0 := by
    intro j hj i hi
    rw [hmk] at hi
    rw [hxe, ite_eq_left (by omega), hsum0 _ _ (by omega), sub_zero, hg_low _ _ (by omega), sub_zero,
      entry_toepL, hlow0 _ (by push_cast [Nat.cast_sub (show m * k ≤ i by omega)]; omega),
      map_zero]
  have htailx : ∀ i j, entry (x : SterS.E R) (i + (m + 2) * k) (j + k) =
      entry (toepL R ψk) i j := by
    intro i j
    rw [hmk, hxe, ite_eq_left (by omega), hsum0 _ _ (by omega), sub_zero, hg_low _ _ (by omega),
      sub_zero, entry_toepL, entry_toepL, hψk_coeff]
    congr 2
    push_cast [Nat.cast_sub (show m * k ≤ i + (m * k + k + k) by omega)]
    ring
  -- the corner is invertible (S7a)
  obtain ⟨c', hc1, hc2⟩ := scalarCol_iso (n := m + 1) (by omega) K K' hKK' hK'K hE hUU' hU'U hTT'
    hT'T (T₁ := T₁) hEU
  set col := scalarCol K E U' T₀ T₁ with hcol
  set e : Fin (m + 2) × Fin k ≃ Fin ((m + 2) * k) := finProdFinEquiv with he
  have hKc : (Matrix.of fun (I : Fin ((m + 2) * k)) (q : Fin k) => entry (x : SterS.E R) I q) =
      Matrix.of fun I q => col (e.symm I).1 (e.symm I).2 q := by
    ext I q
    obtain ⟨⟨i, r⟩, rfl⟩ := e.surjective I
    simp only [Matrix.of_apply, Equiv.symm_apply_apply]
    exact hcorner i r q
  set K'' : Matrix (Fin k) (Fin ((m + 2) * k)) R :=
    Matrix.of fun q I => c' (e.symm I).1 q (e.symm I).2
  have h1 : K'' * Matrix.of (fun (I : Fin ((m + 2) * k)) (q : Fin k) =>
      entry (x : SterS.E R) I q) = 1 := by
    rw [hKc, ← hc2]
    ext q q'
    simp only [K'', Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply]
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  have h2 : Matrix.of (fun (I : Fin ((m + 2) * k)) (q : Fin k) =>
      entry (x : SterS.E R) I q) * K'' = 1 := by
    rw [hKc]
    ext I J
    obtain ⟨⟨i, r⟩, rfl⟩ := e.surjective I
    obtain ⟨⟨i', r'⟩, rfl⟩ := e.surjective J
    simp only [K'', Matrix.mul_apply, Matrix.of_apply, Equiv.symm_apply_apply]
    have := congrFun (congrFun (hc1 i i') r) r'
    rw [Matrix.mul_apply] at this
    rw [this, Matrix.one_apply]
    simp only [e.injective.eq_iff, Prod.mk.injEq]
    by_cases hii : i = i'
    · subst hii
      simp [Matrix.one_apply]
    · simp [hii]
  have hxE : IsUnit (x : SterS.E R) :=
    hcrit (isUnit_toepL_of_isPS hψkPS hψk0) hlowx htailx K'' h1 h2
  -- the symbol of `x` is `X^{−mk} φ ≠ 0`
  have hsym : symbol R F x ≠ 0 := by
    have hg0 : symbol R F g = 0 := (symbol_eq_zero_iff _).2 ⟨_, rowsVanish_emb k _⟩
    have hx0 : ∀ j, symbol R F (xs j) = 0 := fun j =>
      (symbol_eq_zero_iff _).2 ⟨_, rowsVanish_emb k _⟩
    have : symbol R F x = HahnSeries.single (-(k : ℤ)) (1 : F) ^ m * φ := by
      simp only [hxdef, map_sub, map_mul, map_pow, map_sum, hg0, hx0, mul_zero,
        Finset.sum_const_zero, sub_zero, bS, t, symbol_toepS]
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ (HahnSeries.single_ne_zero one_ne_zero)) hφ0
  have hxu : IsUnit x := hcoe hxE hsym
  exact isCleanElem_scalar_of_data xs (cS_mul_bS k) hg hxg hcx
    (by rw [hca]; exact isUnit_toepS_of_isPS hψkPS hψk0) hxu

end Main

end Ster2014

end DartLean
