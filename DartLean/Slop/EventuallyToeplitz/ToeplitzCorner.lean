module

public import DartLean.Slop.EventuallyToeplitz.SterSSymbol
public import DartLean.Slop.EventuallyToeplitz.SterSCut
public import DartLean.Slop.EventuallyToeplitz.NormalForm
public import DartLean.Slop.EventuallyToeplitz.Lemma53

@[expose] public section

namespace DartLean

namespace SterT54

universe u v

/-! # The `e`-cut of Šter's proof of Theorem 5.4

J. Šter, *The clean property is not a Morita invariant*, J. Algebra **420** (2014) 15–38,
pp. 30–32.  With `e = Σ_{i<h} e_ii` and `f = 1 − e` (`eCut`, `fCut`), `eSe ≅ M_h(F)` is clean, so
by Lemma 2.1 a matrix `B ∈ M_k(S)` is clean as soon as its corner `(f b_ij f) ∈ M_k(fSf)` is.  For
`h` large, `f b f = f · toepL(ψ b) · f` (`cornerToep`): the corner is determined by `ψ(B)`
alone (`cut_clean`).  In the corner, Toeplitz matrices of power series multiply exactly
(`cornerToep_mul`), which gives all the one-sided inverses Šter's Lemmas 5.1 and 5.3 need
(`isCleanElem_cornerToep_of_isHessNormal`).  No isomorphism `fSf ≅ S` is needed.
-/

open SterS P53 Matrix

section Generic

variable {A : Type u} [Ring A] {F : Type v} [Field F] [Algebra F A]

theorem block_mem_sub (h : ℕ) (M : Matrix (Fin h) (Fin h) A) : block h M ∈ sub A F := by
  refine ⟨isToeplitzTail_of_rowsVanish (rowsVanish_block h M), ⟨h, fun i j hi => ?_⟩⟩
  rw [entry_block, dite_eq_right (by omega)]
  exact ⟨0, map_zero _⟩

/-- `M_h(A)` as the top-left block of `S(A, F)`: a non-unital ring map. -/
noncomputable def blockHom (h : ℕ) : Matrix (Fin h) (Fin h) A →ₙ+* ↥(sub A F) where
  toFun M := ⟨block h M, block_mem_sub h M⟩
  map_mul' M N := Subtype.ext (block_mul M N).symm
  map_zero' := Subtype.ext (block_zero h)
  map_add' M N := Subtype.ext (block_add M N)

variable (A F) in
/-- `e = Σ_{i<h} e_ii`. -/
noncomputable def eCut (h : ℕ) : ↥(sub A F) := blockHom h 1

variable (A F) in
/-- `f = 1 − e`. -/
noncomputable def fCut (h : ℕ) : ↥(sub A F) := 1 - eCut A F h

theorem eCut_idem (h : ℕ) : IsIdempotentElem (eCut A F h) := by
  change blockHom h 1 * blockHom h 1 = blockHom h 1
  rw [← map_mul, one_mul]

theorem fCut_idem (h : ℕ) : IsIdempotentElem (fCut A F h) := (eCut_idem h).one_sub

/-- The corner `fSf` as a non-unital subring map into `S`. -/
noncomputable def cornerVal (h : ℕ) : (fCut_idem (A := A) (F := F) h).Corner →ₙ+* ↥(sub A F) where
  toFun q := q.val
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **`f · toepL φ · f`, as an element of the corner `fSf`.** -/
noncomputable def cornerToep (h : ℕ) (φ : LaurentSeries F) :
    (fCut_idem (A := A) (F := F) h).Corner :=
  ⟨fCut A F h * toepS φ * fCut A F h, toepS φ, rfl⟩

@[simp] theorem cornerToep_val (h : ℕ) (φ : LaurentSeries F) :
    (cornerToep (A := A) h φ).val = fCut A F h * toepS φ * fCut A F h := rfl

theorem cornerToep_zero (h : ℕ) : cornerToep (A := A) h (0 : LaurentSeries F) = 0 :=
  Subtype.ext (by rw [cornerToep_val, toepS_zero, mul_zero, zero_mul]; rfl)

theorem cornerToep_one (h : ℕ) : cornerToep (A := A) h (1 : LaurentSeries F) = 1 :=
  Subtype.ext (by rw [cornerToep_val, toepS_one, mul_one, (fCut_idem h).eq]; rfl)

theorem cornerToep_add (h : ℕ) (φ χ : LaurentSeries F) :
    cornerToep (A := A) h (φ + χ) = cornerToep h φ + cornerToep h χ :=
  Subtype.ext (by
    change fCut A F h * toepS (φ + χ) * fCut A F h =
      fCut A F h * toepS φ * fCut A F h + fCut A F h * toepS χ * fCut A F h
    rw [toepS_add, mul_add, add_mul])

theorem cornerToep_sub (h : ℕ) (φ χ : LaurentSeries F) :
    cornerToep (A := A) h (φ - χ) = cornerToep h φ - cornerToep h χ :=
  Subtype.ext (by
    change fCut A F h * toepS (φ - χ) * fCut A F h =
      fCut A F h * toepS φ * fCut A F h - fCut A F h * toepS χ * fCut A F h
    rw [toepS_sub, mul_sub, sub_mul])

/-- `f T(φ) e = 0` for a power series `φ`: `T(φ)` is upper triangular. -/
theorem fCut_mul_toepS_mul_eCut (h : ℕ) {φ : LaurentSeries F} (hφ : IsPS φ) :
    fCut A F h * toepS φ * eCut A F h = 0 := by
  apply Subtype.ext
  change (1 - block h 1) * toepL A φ * block h 1 = 0
  refine ext_entry fun p q => ?_
  rw [id_low (R := E A), entry_sub, entry_block_one_mul, entry_mul_block_one, entry_zero]
  by_cases hp : p < h
  · rw [ite_eq_left hp, sub_self]
  · rw [ite_eq_right hp, sub_zero]
    split_ifs with hq
    · rw [entry_toepL, hφ _ (by omega), map_zero]
    · rfl

/-- **In the corner, Toeplitz matrices of power series multiply exactly**: `f T(φ) e = 0` because
`T(φ)` is upper triangular, so `f T(φ) f T(χ) f = f T(φ) T(χ) f = f T(φχ) f`. -/
theorem cornerToep_mul (h : ℕ) {φ : LaurentSeries F} (hφ : IsPS φ) (χ : LaurentSeries F) :
    cornerToep (A := A) h φ * cornerToep h χ = cornerToep h (φ * χ) := by
  apply Subtype.ext
  change fCut A F h * toepS φ * fCut A F h * (fCut A F h * toepS χ * fCut A F h) =
    fCut A F h * toepS (φ * χ) * fCut A F h
  have hf : fCut A F h = 1 - eCut A F h := rfl
  have key := fCut_mul_toepS_mul_eCut (A := A) h hφ
  have hff := (fCut_idem (A := A) (F := F) h).eq
  rw [toepS_mul_of_isPS hφ]
  calc fCut A F h * toepS φ * fCut A F h * (fCut A F h * toepS χ * fCut A F h)
      = fCut A F h * toepS φ * (fCut A F h * fCut A F h) * toepS χ * fCut A F h := by
        noncomm_ring
    _ = fCut A F h * toepS φ * (1 - eCut A F h) * toepS χ * fCut A F h := by rw [hff, hf]
    _ = fCut A F h * (toepS φ * toepS χ) * fCut A F h
        - fCut A F h * toepS φ * eCut A F h * toepS χ * fCut A F h := by noncomm_ring
    _ = fCut A F h * (toepS φ * toepS χ) * fCut A F h := by rw [key]; noncomm_ring

/-! ### Laurent series facts -/

theorem coeff_one_of_ne {n : ℤ} (h : n ≠ 0) : (1 : LaurentSeries F).coeff n = 0 := by
  simp [HahnSeries.coeff_one, h]

theorem isPS_of_order_nonneg {φ : LaurentSeries F} (h : 0 ≤ φ.order) : IsPS φ :=
  fun _ hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)

theorem order_nonneg_of_isPS {φ : LaurentSeries F} (hφ : IsPS φ) (h0 : φ ≠ 0) : 0 ≤ φ.order := by
  by_contra hlt
  exact h0 (HahnSeries.coeff_order_eq_zero.1 (hφ _ (by omega)))

theorem order_inv_eq_neg {φ : LaurentSeries F} (h0 : φ ≠ 0) : φ⁻¹.order = -φ.order := by
  have h1 := HahnSeries.order_mul h0 (inv_ne_zero h0)
  rw [mul_inv_cancel₀ h0, HahnSeries.order_one] at h1
  omega

/-- A power series with nonzero constant term is a unit of `F⟦X⟧`. -/
theorem isPS_inv_of_coeff_zero_ne_zero {φ : LaurentSeries F} (hφ : IsPS φ)
    (h0 : φ.coeff 0 ≠ 0) : IsPS φ⁻¹ := by
  have hne : φ ≠ 0 := fun h => h0 (by rw [h]; rfl)
  have h1 := order_nonneg_of_isPS hφ hne
  have h2 := HahnSeries.order_le_of_coeff_ne_zero h0
  exact isPS_of_order_nonneg (by rw [order_inv_eq_neg hne]; omega)

/-- If `φ ∉ F⟦X⟧` then `φ` has negative order, so `(φ − 1)⁻¹` has positive order. -/
theorem isPS_inv_sub_one_of_not_isPS {φ : LaurentSeries F} (hφ : ¬ IsPS φ) :
    IsPS (φ - 1)⁻¹ := by
  obtain ⟨n, hn, hne⟩ : ∃ n : ℤ, n < 0 ∧ φ.coeff n ≠ 0 := by
    by_contra h
    exact hφ fun n hn => by_contra fun hc => h ⟨n, hn, hc⟩
  have hc : (φ - 1).coeff n ≠ 0 := by
    rwa [HahnSeries.coeff_sub, coeff_one_of_ne (by omega), sub_zero]
  have hne' : φ - 1 ≠ 0 := fun h => hc (by rw [h]; rfl)
  have h2 := HahnSeries.order_le_of_coeff_ne_zero hc
  exact isPS_of_order_nonneg (by rw [order_inv_eq_neg hne']; omega)

theorem sub_one_ne_zero_of_not_isPS {φ : LaurentSeries F} (hφ : ¬ IsPS φ) : φ - 1 ≠ 0 := by
  intro h
  apply hφ
  rw [sub_eq_zero.1 h]
  intro n hn
  exact coeff_one_of_ne (by omega)

/-! ### The Toeplitz corner of a matrix in normal form is clean -/

/-- **Šter, Cases 1.1 and 2.1** (pp. 30–32): if `β` is in `IsHessNormal r b` form with `b` a nonzero
power series, and its lower-right block (rows and columns `≥ r`) is scalar — automatic when
`r = k` — then the corner matrix `(f T(β_ij) f)` is clean in `M_k(fSf)`.  For `r = k` this is
Lemma 5.1 (`b` has right inverse `f T(b⁻¹) f`); for `r < k` with scalar `t`, Lemma 5.3 when
`t ∉ F⟦X⟧` (then `c = f T((t−1)⁻¹) f` is a left inverse of `f T(t) f − 1`), and
`isCleanElem_companion_scalar` when `t ∈ F⟦X⟧` (then `f T(t) f` is a unit if `t₀ ≠ 0` and
`1 +` a unit otherwise). -/
theorem isCleanElem_cornerToep_of_isHessNormal (h : ℕ) {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {b : LaurentSeries F} (hbPS : IsPS b) (hb'0 : b ≠ 0)
    {β : Matrix (Fin k) (Fin k) (LaurentSeries F)} (hβ : IsHessNormal r b β)
    (hscalar : ∃ t : LaurentSeries F,
      ∀ i j : Fin k, r ≤ i.val → r ≤ j.val → β i j = if i = j then t else 0) :
    IsCleanElem (Matrix.of fun i j => cornerToep (A := A) h (β i j)) := by
  obtain ⟨t, ht⟩ := hscalar
  have hunit : ∀ φ χ : LaurentSeries F, IsPS φ → IsPS χ → φ * χ = 1 →
      IsUnit (cornerToep (A := A) h φ) := fun φ χ hφ hχ hφχ =>
    ⟨⟨cornerToep h φ, cornerToep h χ, by rw [cornerToep_mul h hφ, hφχ, cornerToep_one],
      by rw [cornerToep_mul h hχ, mul_comm, hφχ, cornerToep_one]⟩, rfl⟩
  have hX1 : ∀ i j : Fin k, j.val + 1 < r →
      cornerToep (A := A) h (β i j) =
        if i.val = j.val + 1 then (if i.val + 1 = k then cornerToep h b else 1) else 0 := by
    intro i j hj
    rw [hβ.1 i j hj]
    split_ifs <;> simp [cornerToep_zero, cornerToep_one]
  rcases hrk.lt_or_eq with hlt | heq
  · have h1 : ∀ i j : Fin k, j.val + 1 < r →
        (Matrix.of fun i j => cornerToep (A := A) h (β i j)) i j =
          if i.val = j.val + 1 then 1 else 0 := by
      intro i j hj
      rw [Matrix.of_apply, hX1 i j hj]
      split_ifs with h1 h2 <;> first | rfl | omega
    have h2 : ∀ i j : Fin k, j.val < r → r ≤ i.val →
        (Matrix.of fun i j => cornerToep (A := A) h (β i j)) i j = 0 := by
      intro i j hj hi
      rw [Matrix.of_apply, hβ.2 i j hj hi, cornerToep_zero]
    have h3 : ∀ i j : Fin k, r ≤ i.val → r ≤ j.val →
        (Matrix.of fun i j => cornerToep (A := A) h (β i j)) i j =
          if i = j then cornerToep h t else 0 := by
      intro i j hi hj
      rw [Matrix.of_apply, ht i j hi hj]
      split_ifs <;> simp [cornerToep_zero]
    by_cases hps : IsPS t
    · refine isCleanElem_companion_scalar hr hlt ?_ _ h1 h2 h3
      by_cases h0 : t.coeff 0 = 0
      · have hps' : IsPS (t - 1) := fun n hn => by
          rw [HahnSeries.coeff_sub, hps n hn, coeff_one_of_ne (by omega), sub_zero]
        have hc0 : (t - 1).coeff 0 ≠ 0 := by
          rw [HahnSeries.coeff_sub, h0, HahnSeries.coeff_one]
          simp
        have hne : t - 1 ≠ 0 := fun h => hc0 (by rw [h]; rfl)
        refine ⟨1, cornerToep h (t - 1), IsIdempotentElem.one,
          hunit _ _ hps' (isPS_inv_of_coeff_zero_ne_zero hps' hc0) (mul_inv_cancel₀ hne), ?_⟩
        rw [cornerToep_sub, cornerToep_one]
        abel
      · have hne : t ≠ 0 := fun h => h0 (by rw [h]; rfl)
        exact ⟨0, cornerToep h t, IsIdempotentElem.zero,
          hunit _ _ hps (isPS_inv_of_coeff_zero_ne_zero hps h0) (mul_inv_cancel₀ hne),
          (zero_add _).symm⟩
    · refine isCleanElem_lemma53 hr hlt (c := cornerToep h (t - 1)⁻¹) ?_ _ h1 h2 h3
      rw [← cornerToep_one (A := A) (F := F) h, ← cornerToep_sub,
        cornerToep_mul h (isPS_inv_sub_one_of_not_isPS hps),
        inv_mul_cancel₀ (sub_one_ne_zero_of_not_isPS hps)]
  · subst heq
    refine isCleanElem_companion hr (b := cornerToep h b) (c := cornerToep h b⁻¹) ?_ _ hX1
    rw [cornerToep_mul h hbPS, mul_inv_cancel₀ hb'0, cornerToep_one]

/-- **The cut** (Šter, pp. 30, 34, via Lemma 2.1), over any clean base `A`: `B ∈ M_k(S(A, F))`
is clean as soon as its Toeplitz corners `(f T(ψ b_ij) f)` are clean in `M_k(fSf)` for every `h`.
Choose `h ≥ 1` past all rows where some `b_ij` differs from `T(ψ b_ij)`; then
`f b_ij f = f T(ψ b_ij) f`, and the complementary corner `M_k(eSe)` is the image of the clean ring
`M_k(M_h(A))`. -/
theorem cut_clean_of_isClean [Nontrivial A] (hA : IsClean A) {k : ℕ} (hk : 0 < k)
    (B : Matrix (Fin k) (Fin k) ↥(sub A F))
    (hB : ∀ h : ℕ,
      IsCleanElem (Matrix.of fun i j => cornerToep (A := A) h (symbol A F (B i j)))) :
    IsCleanElem B := by
  classical
  choose N hN using fun p : Fin k × Fin k => symbol_spec (B p.1 p.2)
  obtain ⟨h, hh⟩ : ∃ h, h = (Finset.univ.sup N) + 1 := ⟨_, rfl⟩
  have hRV : ∀ i j, SterS.RowsVanish h ((B i j : E A) - toepL A (symbol A F (B i j))) := fun i j =>
    (hN (i, j)).mono (by
      have := Finset.le_sup (f := N) (Finset.mem_univ (i, j))
      omega)
  have hpos : 0 < h := by omega
  -- the two complementary diagonal idempotents
  set G : Matrix (Fin k) (Fin k) ↥(sub A F) := matMap (m := Fin k) (blockHom (A := A) (F := F) h) 1 with hGdef
  have hG : G = Matrix.diagonal fun _ => eCut A F h := matMap_one _
  have hGidem : IsIdempotentElem G := by
    change G * G = G
    rw [hGdef, ← map_mul, one_mul]
  have h1G : matMap (m := Fin k) (cornerVal (A := A) (F := F) h) 1 = 1 - G := by
    rw [matMap_one, hG, ← Matrix.diagonal_one, Matrix.diagonal_sub]
    rfl
  -- the `f`-corner of `B` is the image of the Toeplitz corner matrix
  have hfB : ∀ i j, fCut A F h * B i j * fCut A F h =
      fCut A F h * toepS (symbol A F (B i j)) * fCut A F h := by
    intro i j
    have h0 : fCut A F h * (B i j - toepS (symbol A F (B i j))) = 0 := by
      apply Subtype.ext
      change (1 - block h 1) * ((B i j : E A) - toepL A (symbol A F (B i j))) = 0
      refine ext_entry fun p q => ?_
      rw [sub_mul (α := E A), one_mul, entry_sub, entry_block_one_mul, entry_zero]
      by_cases hp : p < h
      · rw [ite_eq_left hp, sub_self]
      · rw [ite_eq_right hp, sub_zero]
        exact (hRV i j).entry (not_lt.1 hp) q
    rw [mul_sub, sub_eq_zero] at h0
    rw [h0]
  have hd : (1 - G) * B * (1 - G) =
      matMap (m := Fin k) (cornerVal (A := A) (F := F) h)
        (Matrix.of fun i j => cornerToep (A := A) h (symbol A F (B i j))) := by
    have h1G' : 1 - G = Matrix.diagonal fun _ => fCut A F h := by
      rw [hG, ← Matrix.diagonal_one, Matrix.diagonal_sub]
      rfl
    rw [h1G']
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact hfB i j
  obtain ⟨π, v, w, hπ, hπ1, hπ2, hv1, hv2, hw1, hw2, hvw, hwv, hdeq⟩ :=
    cornerClean_of_hom (matMap (m := Fin k) (cornerVal (A := A) (F := F) h)) (hB h)
  rw [h1G] at hπ1 hπ2 hv1 hv2 hw1 hw2 hvw hwv
  refine isCleanElem_of_corner hGidem ?_ hπ hπ1 hπ2 hv1 hv2 hw1 hw2 hvw hwv (by rw [hd, hdeq])
  -- every element of the `G`-corner comes from the clean ring `M_k(M_h(F))`
  intro y hy
  have hclean : IsClean (Matrix (Fin k) (Fin k) (Matrix (Fin h) (Fin h) A)) :=
    IsClean.matrix (IsClean.matrix hA h hpos) k hk
  obtain ⟨e, u, he, hu, hY⟩ := hclean
    (Matrix.of fun i j => Matrix.of fun a b => entry (y i j : E A) a b)
  have himg : matMap (m := Fin k) (blockHom (A := A) (F := F) h)
      (Matrix.of fun i j => Matrix.of fun a b => entry (y i j : E A) a b) = y := by
    conv_rhs => rw [← hy, hG]
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    apply Subtype.ext
    exact (block_one_mul_mul_block_one h (y i j : E A)).symm
  have := cornerClean_of_hom (matMap (m := Fin k) (blockHom (A := A) (F := F) h)) ⟨e, u, he, hu, hY⟩
  rwa [himg] at this

end Generic

/-! ### The cut, at `A = F` -/

section Field

variable {F : Type u} [Field F]

/-- **The cut** (Šter, p. 30, via Lemma 2.1): `B ∈ M_k(S(F, F))` is clean as soon as its Toeplitz
corners `(f T(ψ b_ij) f)` are clean in `M_k(fSf)` for every `h`.  Choose `h ≥ 1` past all rows
where some `b_ij` differs from `T(ψ b_ij)`; then `f b_ij f = f T(ψ b_ij) f`, and the
complementary corner `M_k(eSe)` is the image of the clean ring `M_k(M_h(F))`. -/
theorem cut_clean {k : ℕ} (hk : 0 < k) (B : Matrix (Fin k) (Fin k) ↥(sub F F))
    (hB : ∀ h : ℕ,
      IsCleanElem (Matrix.of fun i j => cornerToep (A := F) h (symbol F F (B i j)))) :
    IsCleanElem B :=
  cut_clean_of_isClean isClean_of_isLocalRing hk B hB

end Field

end SterT54

end DartLean
