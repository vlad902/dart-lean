module

public import DartLean.Slop.EventuallyToeplitz.SterSShiftUnit

@[expose] public section

namespace DartLean

namespace Ster2014

universe u v

/-! # Stage 4: recognising units of `S(A, F)`

Stage **S4**.  Two general facts about `E A = M_ℕ(A)` (column-finite matrices, as
`Module.End Aᵐᵒᵖ (ℕ →₀ A)`) and `S(A, F) = SterS.sub A F`:

* `isUnit_of_isUnit_coe`: an element of `S(A, F)` that is a unit of `E A` and has nonzero symbol
  is a unit of `S(A, F)`.  (With `N = toepS (ψ x)⁻¹ ∈ S`, `N x − 1 ∈ ker ψ` has vanishing rows from
  some point on, hence so does `(N x − 1) x⁻¹ = N − x⁻¹`; so `x⁻¹ ∈ S`.)
* `isUnit_of_blockTriangular`: **the block-triangular criterion** — if `M` sends the first `m`
  coordinates into the first `p`, the `p × m` corner `K` of `M` is invertible (a two-sided inverse
  `m × p` matrix `K'`), and the part of `M` from column `m` / row `p` on is (a shift of) a unit
  `Υ`, then `M` is a unit of `E A`.  (`W = A^m ⊕ W_{≥m} → A^p ⊕ W_{≥p}` is `[[K, *], [0, Υ]]`.)

Used twice in Šter's scalar case (Thm 6.2, pp. 34–37): for the unit `u` with `ψ(u) = X^{−nk}`
(`Υ = 1`, `m = k`, `p = (n+1)k`, `K` from `C ≅ C^{n+1}`), and for the element `x`
(`Υ = toepL (X^k ψ(a))`, an invertible upper-triangular Toeplitz matrix).  With this criterion
Šter's auxiliary unit `v` (p. 36) is unnecessary.  Estimate 200–300 lines.
-/

open SterS

variable {A : Type u} [Ring A] {F : Type v} [Field F] [Algebra F A]

/-- A unit of `M_ℕ(A)` lying in `S(A, F)` with nonzero symbol is a unit of `S(A, F)`. -/
theorem isUnit_of_isUnit_coe [Nontrivial A] {x : ↥(sub A F)} (hx : IsUnit (x : E A))
    (hψ : symbol A F x ≠ 0) : IsUnit x := by
  obtain ⟨u, hu⟩ := hx
  set N : ↥(sub A F) := toepS (symbol A F x)⁻¹ with hNdef
  have h1 : symbol A F (N * x - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hNdef, symbol_toepS, inv_mul_cancel₀ hψ, sub_self]
  obtain ⟨n, hn⟩ := (symbol_eq_zero_iff _).1 h1
  have hcoe : ((N * x - 1 : ↥(sub A F)) : E A) = (N : E A) * x - 1 := rfl
  have h2 : RowsVanish n ((N : E A) - ((u⁻¹ : (E A)ˣ) : E A)) := by
    have := hn.mul_right ((u⁻¹ : (E A)ˣ) : E A)
    rw [hcoe] at this
    convert this using 1
    refine LinearMap.ext fun v => ?_
    have hv : (x : E A) (((u⁻¹ : (E A)ˣ) : E A) v) = v := by
      rw [← hu, ← mul_apply_eq_comp, u.mul_inv, one_apply_eq_self]
    simp [mul_apply_eq_comp, hv]
  have hmem : ((u⁻¹ : (E A)ˣ) : E A) ∈ sub A F := by
    have hN := N.property
    refine ⟨?_, ?_⟩
    · have := hN.1.add (isToeplitzTail_of_rowsVanish h2).neg
      rwa [show (N : E A) + -((N : E A) - ((u⁻¹ : (E A)ˣ) : E A)) = ((u⁻¹ : (E A)ˣ) : E A) by abel] at this
    · obtain ⟨h, hh⟩ := hN.2
      refine ⟨max h n, fun i j hi => ?_⟩
      have := h2.entry (le_of_max_le_right hi) j
      rw [entry_sub, sub_eq_zero] at this
      rw [← this]
      exact hh i j (le_of_max_le_left hi)
  refine ⟨⟨x, ⟨_, hmem⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
  · change (x : E A) * ((u⁻¹ : (E A)ˣ) : E A) = 1
    rw [← hu, u.mul_inv]
  · change ((u⁻¹ : (E A)ˣ) : E A) * x = 1
    rw [← hu, u.inv_mul]

/-- **Block-triangular unit criterion** in `M_ℕ(A)`: columns `< m` are supported in rows `< p`,
the `p × m` corner is invertible, and rows `≥ p` of columns `≥ m` form the unit `Υ` (re-indexed
by `i ↦ i + p`, `j ↦ j + m`).  Then `M` is a unit. -/
theorem isUnit_of_blockTriangular {M Υ : E A} {m p : ℕ} (hΥ : IsUnit Υ)
    (hlow : ∀ j, j < m → ∀ i, p ≤ i → entry M i j = 0)
    (htail : ∀ i j, entry M (i + p) (j + m) = entry Υ i j)
    (K' : Matrix (Fin m) (Fin p) A)
    (h1 : K' * Matrix.of (fun (i : Fin p) (j : Fin m) => entry M i j) = 1)
    (h2 : Matrix.of (fun (i : Fin p) (j : Fin m) => entry M i j) * K' = 1) :
    IsUnit M := by
  classical
  set K := Matrix.of (fun (i : Fin p) (j : Fin m) => entry M i j) with hK
  -- `Sm : e_k ↦ e_{k+m}`, `Dp : w ↦ (w_{i+p})_i`
  let Sm : E A := Finsupp.lmapDomain A Aᵐᵒᵖ (· + m)
  let Dm : W A →ₗ[Aᵐᵒᵖ] W A := Finsupp.lcomapDomain (· + m) (add_left_injective m)
  let Dp : W A →ₗ[Aᵐᵒᵖ] W A := Finsupp.lcomapDomain (· + p) (add_left_injective p)
  have hDm : ∀ w k, Dm w k = w (k + m) := fun w k => Finsupp.comapDomain_apply _ _ _ _
  have hDp : ∀ w k, Dp w k = w (k + p) := fun w k => Finsupp.comapDomain_apply _ _ _ _
  have hSm_hi : ∀ w k, Sm w (k + m) = w k := fun w k =>
    Finsupp.mapDomain_apply_of_injective (f := fun j : ℕ => j + m) (add_left_injective m) w k
  have hSm_lo : ∀ w k, k < m → Sm w k = 0 := fun w k hk =>
    Finsupp.mapDomain_of_notMem_range (f := fun j : ℕ => j + m) _ _ (by rintro ⟨j, hj⟩; simp at hj; omega)
  -- `Dp M Sm = Υ`
  have hΥ' : ∀ u, Dp (M (Sm u)) = Υ u := by
    intro u
    have : Dp ∘ₗ M ∘ₗ Sm = Υ := by
      refine ext_entry fun i j => ?_
      change Dp (M (Sm (e j))) i = entry Υ i j
      have hs : Sm (e j) = e (j + m) := by
        simp [Sm, e, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [hDp, hs, ← htail]
      rfl
    exact LinearMap.congr_fun this u
  -- `M` on `A^m`
  have hlowm : ∀ c : Fin m → A, lowOfFun m c = ∑ j : Fin m, MulOpposite.op (c j) • e (j : ℕ) := by
    intro c
    ext k
    rw [lowOfFun_apply, Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, e, Finsupp.single_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro b _ hb
        rw [ite_eq_right (fun (h : (b : ℕ) = k) => absurd (Fin.ext h) hb)]
        simp
      · simp
    · refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [ite_eq_right (fun (h : (j : ℕ) = k) => absurd (h ▸ j.isLt) hk)]
      simp
  have L1 : ∀ c : Fin m → A, M (lowOfFun m c) = lowOfFun p (K.mulVec c) := by
    intro c
    ext k
    rw [hlowm, map_sum, Finsupp.finsetSum_apply, lowOfFun_apply]
    simp only [map_smul, Finsupp.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    split_ifs with hk
    · simp [Matrix.mulVec, dotProduct, hK, entry_def]
    · exact Finset.sum_eq_zero fun j _ => by
        rw [← entry_def, hlow j j.isLt k (by omega), zero_mul]
  have lowOfFun_inj : ∀ {q : ℕ} (a b : Fin q → A), lowOfFun q a = lowOfFun q b → a = b := by
    intro q a b h
    funext i
    have := congrArg (fun w : W A => w (i : ℕ)) h
    simpa [lowOfFun_apply, i.isLt] using this
  have mem_low : ∀ {q : ℕ} (w : W A), (∀ i, q ≤ i → w i = 0) →
      w = lowOfFun q (fun i : Fin q => w i) := by
    intro q w hw
    ext k
    rw [lowOfFun_apply]
    split_ifs with hk
    · rfl
    · exact hw k (by omega)
  have hΥb := (Module.End.isUnit_iff Υ).1 hΥ
  refine (Module.End.isUnit_iff M).2 ⟨fun v w hvw => ?_, fun w => ?_⟩
  · -- injectivity, on `v - w`
    rw [← sub_eq_zero]
    set z := v - w
    have hz : M z = 0 := by rw [map_sub, hvw, sub_self]
    have hsplit : z - Sm (Dm z) = lowOfFun m (fun i : Fin m => (z - Sm (Dm z)) i) := by
      refine mem_low _ fun i hi => ?_
      obtain ⟨k, rfl⟩ : ∃ k, i = k + m := ⟨i - m, by omega⟩
      rw [Finsupp.sub_apply, hSm_hi, hDm, sub_self]
    set c := fun i : Fin m => (z - Sm (Dm z)) i
    have hz' : z = lowOfFun m c + Sm (Dm z) := by rw [← hsplit]; abel
    have hDz : Dm z = 0 := by
      apply hΥb.1
      rw [map_zero, ← hΥ', ← add_sub_cancel_left (M (lowOfFun m c)) (M (Sm (Dm z))),
        ← map_add, ← hz', hz, zero_sub, map_neg, L1]
      ext k
      simp [hDp, lowOfFun_apply]
    have hKc : K.mulVec c = 0 := by
      apply lowOfFun_inj
      have hz2 := hz
      rw [hz', hDz, map_zero, add_zero, L1] at hz2
      rw [hz2]
      ext k
      simp [lowOfFun_apply]
    have hc : c = 0 := by
      rw [← Matrix.one_mulVec c, ← h1, ← Matrix.mulVec_mulVec, hKc, Matrix.mulVec_zero]
    rw [hz', hDz, map_zero, add_zero, hc]
    ext k
    simp [lowOfFun_apply]
  · -- surjectivity
    obtain ⟨u, hu⟩ := hΥb.2 (Dp w)
    set r := w - M (Sm u)
    have hr : r = lowOfFun p (fun i : Fin p => r i) := by
      refine mem_low _ fun i hi => ?_
      obtain ⟨k, rfl⟩ : ∃ k, i = k + p := ⟨i - p, by omega⟩
      rw [← hDp, map_sub, hΥ', hu, sub_self, Finsupp.zero_apply]
    refine ⟨lowOfFun m (K'.mulVec (fun i : Fin p => r i)) + Sm u, ?_⟩
    rw [map_add, L1, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec, ← hr]
    simp [r]

end Ster2014

end DartLean
