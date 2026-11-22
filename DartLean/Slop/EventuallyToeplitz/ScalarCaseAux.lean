module

public import DartLean.Slop.EventuallyToeplitz.ToeplitzCorner

@[expose] public section

namespace DartLean

namespace Ster2014

namespace ScalarAux

universe u v

/-! # Auxiliary material for Stage 7b (`ScalarCase.lean`)

J. Šter, *The clean property is not a Morita invariant*, J. Algebra **420** (2014) 15–38,
Theorem 6.2, pp. 35–37.

## Milestones (plan for `isCleanElem_scalar_toepS`)

* **M1** (`isCleanElem_scalar_of_data`, this file, ring-generic).  In any ring `T`: given
  `c b = 1`, `ρ = 1 − b c`, an idempotent `g`, elements `xᵢ` (`i < m`) with `xᵢ g = xᵢ` and
  `c xᵢ = 0`, `c a` a unit, and `x = b^m (a − g) − Σᵢ bⁱ ρ xᵢ` a unit, the scalar matrix
  `a · I_{m+1}` is clean: `E₁` (first column `g, x₀, …`) is idempotent, and for Šter's `Q`
  (inverse `Q'`), `Q (a I − E₁) = Z` is block upper triangular with diagonal `x, ca, …, ca`.
* **M2** (this file).  Entries of `bʲ y`, `ρ y`, `c y` in `M_ℕ(A)` for
  `b = toepS X^{−k}`, `c = toepS X^k`.
* **M3** (this file).  `emb : M_{k ⊕ k}(A) →ₙ+* S(A, F)` (the top-left `2k × 2k` block) and its
  entries.
* **M4** (`ScalarCaseAux2.lean`).  Šter's `g = C·R`, `xᵢ = Cᵢ·R` in `M_{k⊕k}(M_k(R))`-block form;
  `R C = diag(E, 0)` gives `g² = g`, `xᵢ g = xᵢ`.
* **M5** (`ScalarCaseAux2.lean`).  Entries of `x`: first `k` columns are `scalarCol` (rows `< (n+1)k`)
  and `0` below; the tail is `toepL (X^k φ)`.
* **M6** (`ScalarCaseAux2.lean`).  `T₀` invertible, `X^k φ` a unit power series, `ψ(x) ≠ 0`; S4 + S7a
  give `x ∈ U(S)`.
* **M7** (`ScalarCase.lean`).  Assembly, plus the power-series case and `n = 0`.
-/

open SterS SterT54 P53 Matrix

/-! ### M1: the ring-generic core of Šter's argument -/

section Abstract

variable {T : Type*} [Ring T]

/-- Šter's matrix `Q` (Theorem 6.2, p. 35), `0`-indexed: first row `b^m, ρ, bρ, …, b^{m−1}ρ`,
then `c` on the diagonal. -/
def matQ (m : ℕ) (b c ρ : T) : Matrix (Fin (m + 1)) (Fin (m + 1)) T := Matrix.of fun i j =>
  Fin.cases (Fin.cases (b ^ m) (fun j' => b ^ (j' : ℕ) * ρ) j)
    (fun i' => Fin.cases 0 (fun j' => if i' = j' then c else 0) j) i

/-- The inverse of `matQ`: first column `c^m, ρ, ρc, …, ρc^{m−1}`, then `b` on the diagonal. -/
def matQ' (m : ℕ) (b c ρ : T) : Matrix (Fin (m + 1)) (Fin (m + 1)) T := Matrix.of fun i j =>
  Fin.cases (Fin.cases (c ^ m) (fun _ => 0) j)
    (fun i' => Fin.cases (ρ * c ^ (i' : ℕ)) (fun j' => if i' = j' then b else 0) j) i

theorem matQ_mul_matQ' {m : ℕ} {b c ρ : T} (hcb : c * b = 1) (hρ : ρ = 1 - b * c) :
    matQ m b c ρ * matQ' m b c ρ = 1 := by
  classical
  have hcf : c * ρ = 0 := by rw [hρ, mul_sub, mul_one, ← mul_assoc, hcb, one_mul, sub_self]
  have hfb : ρ * b = 0 := by rw [hρ, sub_mul, one_mul, mul_assoc, hcb, mul_one, sub_self]
  have hff : ρ * ρ = ρ := by
    rw [hρ, sub_mul, one_mul, mul_sub, mul_one, mul_assoc, ← mul_assoc c b c, hcb, one_mul,
      sub_self, sub_zero]
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp only [matQ, matQ', Matrix.mul_apply, of_apply, Fin.cases_zero, Fin.cases_succ, Fin.sum_univ_succ, mul_zero, zero_mul, mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_add, Matrix.one_apply, Fin.succ_ne_zero, Fin.succ_inj]
  · have hterm : ∀ i : ℕ, b ^ i * ρ * (ρ * c ^ i) =
        b ^ i * c ^ i - b ^ (i + 1) * c ^ (i + 1) := by
      intro i
      rw [mul_assoc, ← mul_assoc ρ ρ, hff, hρ, pow_succ, pow_succ']
      noncomm_ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun i => b ^ i * c ^ i - b ^ (i + 1) * c ^ (i + 1)) m,
      Finset.sum_range_sub']
    simp
  · rw [mul_assoc, hfb, mul_zero, ite_eq_right (Fin.succ_ne_zero j).symm]
  · rw [← mul_assoc, hcf, zero_mul]
  · split_ifs <;> simp [hcb]

theorem matQ'_mul_matQ {m : ℕ} {b c ρ : T} (hcb : c * b = 1) (hρ : ρ = 1 - b * c) :
    matQ' m b c ρ * matQ m b c ρ = 1 := by
  classical
  have hcf : c * ρ = 0 := by rw [hρ, mul_sub, mul_one, ← mul_assoc, hcb, one_mul, sub_self]
  have hfb : ρ * b = 0 := by rw [hρ, sub_mul, one_mul, mul_assoc, hcb, mul_one, sub_self]
  have hff : ρ * ρ = ρ := by
    rw [hρ, sub_mul, one_mul, mul_sub, mul_one, mul_assoc, ← mul_assoc c b c, hcb, one_mul,
      sub_self, sub_zero]
  have hcpb : ∀ p q : ℕ, c ^ p * b ^ (p + q) = b ^ q := by
    intro p q
    induction p with
    | zero => simp
    | succ p ih =>
      rw [pow_succ, show p + 1 + q = (p + q) + 1 by omega, pow_succ', mul_assoc,
        ← mul_assoc c b, hcb, one_mul, ih]
  have hcpb' : ∀ p q : ℕ, c ^ (p + q) * b ^ q = c ^ p := by
    intro p q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show p + (q + 1) = (p + q) + 1 by omega, pow_succ, pow_succ', mul_assoc,
        ← mul_assoc c b, hcb, one_mul, ih]
  have hcpf : ∀ p : ℕ, c ^ (p + 1) * ρ = 0 := fun p => by rw [pow_succ, mul_assoc, hcf, mul_zero]
  have hfbp : ∀ p : ℕ, ρ * b ^ (p + 1) = 0 := fun p => by
    rw [pow_succ', ← mul_assoc, hfb, zero_mul]
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp only [matQ, matQ', Matrix.mul_apply, of_apply, Fin.cases_zero, Fin.cases_succ, Fin.sum_univ_succ, mul_zero, zero_mul, mul_ite, ite_mul, ite_self, Finset.sum_ite_eq', Finset.sum_const_zero, Finset.mem_univ, ↓reduceIte, add_zero, Matrix.one_apply, Fin.succ_ne_zero, Fin.succ_inj]
  · simpa using hcpb m 0
  · obtain ⟨p, hp⟩ : ∃ p, m = (p + 1) + (j : ℕ) := ⟨m - j - 1, by omega⟩
    have e : c ^ m = c ^ ((p + 1) + (j : ℕ)) := by rw [← hp]
    rw [← mul_assoc, e, hcpb', hcpf, ite_eq_right (Fin.succ_ne_zero j).symm]
  · obtain ⟨p, hp⟩ : ∃ p, m = (i : ℕ) + (p + 1) := ⟨m - i - 1, by omega⟩
    have e : b ^ m = b ^ ((i : ℕ) + (p + 1)) := by rw [← hp]
    rw [mul_assoc, e, hcpb, hfbp]
  · rcases lt_trichotomy (i : ℕ) j with h | h | h
    · have hne : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
      obtain ⟨p, hp⟩ : ∃ p, (j : ℕ) = i + (p + 1) := ⟨j - i - 1, by omega⟩
      have : c ^ (i : ℕ) * b ^ (j : ℕ) = b ^ (p + 1) := by rw [hp, hcpb]
      rw [ite_eq_right hne, add_zero, mul_assoc, ← mul_assoc (c ^ (i : ℕ)), this, ← mul_assoc,
        hfbp, zero_mul, ite_eq_right hne]
    · have he : i = j := Fin.ext h
      subst he
      have : c ^ (i : ℕ) * b ^ (i : ℕ) = 1 := by simpa using hcpb' 0 i
      rw [ite_eq_left rfl, mul_assoc, ← mul_assoc (c ^ (i : ℕ)), this, one_mul, hff, hρ, ite_eq_left rfl]
      abel
    · have hne : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
      obtain ⟨p, hp⟩ : ∃ p, (i : ℕ) = (p + 1) + j := ⟨i - j - 1, by omega⟩
      have : c ^ (i : ℕ) * b ^ (j : ℕ) = c ^ (p + 1) := by rw [hp, hcpb']
      rw [ite_eq_right hne, add_zero, mul_assoc, ← mul_assoc (c ^ (i : ℕ)), this, hcpf, mul_zero,
        ite_eq_right hne]

/-- A matrix whose first row is `x, r₀, …, r_{m−1}` and which is `d · I` below and `0` in the
first column below the corner is a unit when `x` and `d` are. -/
theorem isUnit_rowTriangular {m : ℕ} {x d : T} (r : Fin m → T) (hx : IsUnit x) (hd : IsUnit d) :
    IsUnit (Matrix.of fun i j => Fin.cases (Fin.cases x r j)
      (fun i' => Fin.cases 0 (fun j' => if i' = j' then d else 0) j) i :
        Matrix (Fin (m + 1)) (Fin (m + 1)) T) := by
  classical
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hd
  set Z : Matrix (Fin (m + 1)) (Fin (m + 1)) T := Matrix.of fun i j => Fin.cases
    (Fin.cases (u : T) r j) (fun i' => Fin.cases 0 (fun j' => if i' = j' then (w : T) else 0) j) i
  set Z' : Matrix (Fin (m + 1)) (Fin (m + 1)) T := Matrix.of fun i j => Fin.cases
    (Fin.cases (↑u⁻¹ : T) (fun j' => -(↑u⁻¹ * r j' * ↑w⁻¹)) j)
    (fun i' => Fin.cases 0 (fun j' => if i' = j' then (↑w⁻¹ : T) else 0) j) i
  have h1 : Z * Z' = 1 := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [Z, Z', Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, mul_assoc,
        Fin.succ_ne_zero, eq_comm (a := (0 : Fin (m + 1)))]
  have h2 : Z' * Z = 1 := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [Z, Z', Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, mul_assoc,
        Fin.succ_ne_zero, eq_comm (a := (0 : Fin (m + 1)))]
  exact ⟨⟨Z, Z', h1, h2⟩, rfl⟩

/-- **M1: Šter's scalar-case argument, ring-generically** (Theorem 6.2, pp. 35–36).  `E₁` has
first column `g, x₀, …, x_{m−1}` and is idempotent; `Q (a I − E₁)` is `[[x, *], [0, (ca) I]]`. -/
theorem isCleanElem_scalar_of_data {m : ℕ} {a b c g : T} (xs : Fin m → T) (hcb : c * b = 1)
    (hg : g * g = g) (hxg : ∀ j, xs j * g = xs j) (hcx : ∀ j, c * xs j = 0)
    (hca : IsUnit (c * a))
    (hx : IsUnit (b ^ m * (a - g) - ∑ j : Fin m, b ^ (j : ℕ) * (1 - b * c) * xs j)) :
    IsCleanElem (Matrix.scalar (Fin (m + 1)) a) := by
  classical
  set ρ : T := 1 - b * c with hρ
  set x : T := b ^ m * (a - g) - ∑ j : Fin m, b ^ (j : ℕ) * ρ * xs j with hxdef
  set E₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) T := Matrix.of fun i j =>
    Fin.cases (Fin.cases g (fun _ => 0) j) (fun i' => Fin.cases (xs i') (fun _ => 0) j) i
  have hE : IsIdempotentElem E₁ := by
    change E₁ * E₁ = E₁
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [E₁, Matrix.mul_apply, Fin.sum_univ_succ, hg, hxg]
  refine ⟨E₁, Matrix.scalar (Fin (m + 1)) a - E₁, hE, ?_, (add_sub_cancel E₁ _).symm⟩
  set Y := Matrix.scalar (Fin (m + 1)) a - E₁
  have hQY : matQ m b c ρ * Y = Matrix.of fun i j => Fin.cases
      (Fin.cases x (fun j' => b ^ (j' : ℕ) * ρ * a) j)
      (fun i' => Fin.cases 0 (fun j' => if i' = j' then c * a else 0) j) i := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp only [Y, E₁, matQ, scalar_apply, Matrix.mul_apply, of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.sub_apply, diagonal_apply, Fin.sum_univ_succ, ↓reduceIte, Fin.succ_ne_zero, zero_sub, mul_neg, Finset.sum_neg_distrib, hcx, zero_mul, ite_mul, ite_self, neg_zero, Finset.sum_const_zero, add_zero, eq_comm (a := (0 : Fin (m + 1))), sub_self, mul_zero, Fin.succ_inj, sub_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, zero_add]
    · rw [hxdef]; abel
  have hZ := isUnit_rowTriangular (fun j' : Fin m => b ^ (j' : ℕ) * ρ * a) hx hca
  have hY : Y = matQ' m b c ρ * (matQ m b c ρ * Y) := by
    rw [← mul_assoc, matQ'_mul_matQ hcb hρ, one_mul]
  have hQ' : IsUnit (matQ' m b c ρ) :=
    ⟨⟨matQ' m b c ρ, matQ m b c ρ, matQ'_mul_matQ hcb hρ, matQ_mul_matQ' hcb hρ⟩, rfl⟩
  rw [hY, hQY]
  exact hQ'.mul hZ

end Abstract

/-! ### M2: shifts in `M_ℕ(A)` -/

section Shifts

variable {A : Type u} [Ring A] {F : Type v} [Field F] [Algebra F A]

/-- Left multiplication by `toepL X^s` moves rows: row `i` of the product is row `i + s` of `y`. -/
theorem entry_toepL_single_mul (s : ℤ) (y : E A) (i q : ℕ) :
    entry (toepL A (HahnSeries.single s (1 : F)) * y) i q =
      if 0 ≤ (i : ℤ) + s then entry y ((i : ℤ) + s).toNat q else 0 := by
  classical
  rw [entry_mul]
  simp_rw [entry_toepL, HahnSeries.coeff_single]
  split_ifs with h
  · rw [Finset.sum_eq_single ((i : ℤ) + s).toNat]
    · rw [ite_eq_left (by omega), map_one, one_mul]
    · intro l _ hl
      rw [ite_eq_right (by omega), map_zero, zero_mul]
    · intro hn
      rw [Finsupp.notMem_support_iff] at hn
      rw [entry_def y, hn, mul_zero]
  · exact Finset.sum_eq_zero fun l _ => by rw [ite_eq_right (by omega), map_zero, zero_mul]

theorem entry_shiftL_mul (d : ℕ) (y : E A) (i q : ℕ) :
    entry (toepL A (HahnSeries.single (-(d : ℤ)) (1 : F)) * y) i q =
      if d ≤ i then entry y (i - d) q else 0 := by
  rw [entry_toepL_single_mul]
  split_ifs with h1 h2 h2
  · congr 1; omega
  · exfalso; omega
  · exfalso; omega
  · rfl

theorem entry_shiftR_mul (d : ℕ) (y : E A) (i q : ℕ) :
    entry (toepL A (HahnSeries.single (d : ℤ) (1 : F)) * y) i q = entry y (i + d) q := by
  rw [entry_toepL_single_mul, ite_eq_left (by omega)]
  congr 1

theorem isPS_single_nat (d : ℕ) : IsPS (HahnSeries.single (d : ℤ) (1 : F)) := by
  intro n hn
  rw [HahnSeries.coeff_single, ite_eq_right (by omega)]

variable (A F) in
/-- Šter's `b = toepS X^{−k}` (a shift by `k` rows). -/
noncomputable def bS (k : ℕ) : ↥(sub A F) := toepS (HahnSeries.single (-(k : ℤ)) (1 : F))

variable (A F) in
/-- Šter's `c = toepS X^k`. -/
noncomputable def cS (k : ℕ) : ↥(sub A F) := toepS (HahnSeries.single (k : ℤ) (1 : F))

theorem cS_mul_bS (k : ℕ) : cS A F k * bS A F k = 1 := by
  rw [cS, bS, ← toepS_mul_of_isPS (isPS_single_nat k), HahnSeries.single_mul_single,
    add_neg_cancel, one_mul, HahnSeries.single_zero_one, toepS_one]

theorem entry_bS_mul (k : ℕ) (y : ↥(sub A F)) (i q : ℕ) :
    entry ((bS A F k * y : ↥(sub A F)) : E A) i q =
      if k ≤ i then entry (y : E A) (i - k) q else 0 :=
  entry_shiftL_mul k (y : E A) i q

theorem entry_cS_mul (k : ℕ) (y : ↥(sub A F)) (i q : ℕ) :
    entry ((cS A F k * y : ↥(sub A F)) : E A) i q = entry (y : E A) (i + k) q :=
  entry_shiftR_mul k (y : E A) i q

theorem entry_bS_pow_mul (k j : ℕ) (y : ↥(sub A F)) (i q : ℕ) :
    entry ((bS A F k ^ j * y : ↥(sub A F)) : E A) i q =
      if j * k ≤ i then entry (y : E A) (i - j * k) q else 0 := by
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_assoc, ih, entry_bS_mul, add_mul, one_mul]
    split_ifs with h1 h2 h3 h3 <;> first | rfl | (exfalso; omega) | (congr 1; omega)

theorem entry_rho_mul (k : ℕ) (y : ↥(sub A F)) (i q : ℕ) :
    entry (((1 - bS A F k * cS A F k) * y : ↥(sub A F)) : E A) i q =
      if i < k then entry (y : E A) i q else 0 := by
  rw [sub_mul, one_mul, mul_assoc]
  change entry ((y : E A) - ((bS A F k * (cS A F k * y) : ↥(sub A F)) : E A)) i q = _
  rw [entry_sub, entry_bS_mul, entry_cS_mul]
  split_ifs with h1 h2 h2
  · exfalso; omega
  · rw [show i - k + k = i by omega, sub_self]
  · rw [sub_zero]
  · exfalso; omega

theorem entry_bS_pow_rho_mul (k j : ℕ) (y : ↥(sub A F)) (i q : ℕ) :
    entry ((bS A F k ^ j * (1 - bS A F k * cS A F k) * y : ↥(sub A F)) : E A) i q =
      if j * k ≤ i ∧ i < j * k + k then entry (y : E A) (i - j * k) q else 0 := by
  rw [mul_assoc, entry_bS_pow_mul, entry_rho_mul]
  split_ifs with h1 h2 h3 h3 <;> first | rfl | (exfalso; omega)

end Shifts

/-! ### M3: the top-left `2k × 2k` block as a map `M_{k ⊕ k}(A) → S(A, F)` -/

section Emb

variable {A : Type u} [Ring A] {F : Type v} [Field F] [Algebra F A]

variable (A F) in
/-- `M_{k ⊕ k}(A) → S(A, F)`, the top-left `2k × 2k` block (non-unital). -/
noncomputable def emb (k : ℕ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) A →ₙ+* ↥(sub A F) :=
  (blockHom (k + k)).comp
    ((reindexRingEquiv A (finSumFinEquiv (m := k) (n := k)) : _ →+* _).toNonUnitalRingHom)

theorem coe_emb (k : ℕ) (M : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) A) :
    ((emb A F k M : ↥(sub A F)) : E A) = block (k + k) (reindex finSumFinEquiv finSumFinEquiv M) :=
  rfl

theorem entry_emb_of_lt (k : ℕ) (M : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) A) {p q : ℕ}
    (hp : p < k) (hq : q < k) :
    entry ((emb A F k M : ↥(sub A F)) : E A) p q = M (Sum.inl ⟨p, hp⟩) (Sum.inl ⟨q, hq⟩) := by
  rw [coe_emb, entry_block, dite_eq_left (by omega), dite_eq_left (by omega), reindex_apply,
    submatrix_apply]
  have e1 : (⟨p, by omega⟩ : Fin (k + k)) = Fin.castAdd k ⟨p, hp⟩ := rfl
  have e2 : (⟨q, by omega⟩ : Fin (k + k)) = Fin.castAdd k ⟨q, hq⟩ := rfl
  rw [e1, e2, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd]

theorem entry_emb_of_ge (k : ℕ) (M : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) A) {p q : ℕ}
    (hp : k ≤ p) (hp' : p < k + k) (hq : q < k) :
    entry ((emb A F k M : ↥(sub A F)) : E A) p q =
      M (Sum.inr ⟨p - k, by omega⟩) (Sum.inl ⟨q, hq⟩) := by
  rw [coe_emb, entry_block, dite_eq_left hp', dite_eq_left (by omega), reindex_apply, submatrix_apply]
  have e1 : (⟨p, hp'⟩ : Fin (k + k)) = Fin.natAdd k ⟨p - k, by omega⟩ :=
    Fin.ext (by simp; omega)
  have e2 : (⟨q, by omega⟩ : Fin (k + k)) = Fin.castAdd k ⟨q, hq⟩ := rfl
  rw [e1, e2, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd]

theorem entry_emb_of_row_ge (k : ℕ) (M : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) A) {p : ℕ}
    (hp : k + k ≤ p) (q : ℕ) : entry ((emb A F k M : ↥(sub A F)) : E A) p q = 0 := by
  rw [coe_emb, entry_block, dite_eq_right (by omega)]

/-- If the lower block row of `M` vanishes, so do all rows `≥ k` of `emb M`. -/
theorem entry_emb_eq_zero_of_inr (k : ℕ) {M : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) A}
    (hM : ∀ i j, M (Sum.inr i) j = 0) {p : ℕ} (hp : k ≤ p) (q : ℕ) :
    entry ((emb A F k M : ↥(sub A F)) : E A) p q = 0 := by
  rw [coe_emb, entry_block]
  split_ifs with h1 h2
  · rw [reindex_apply, submatrix_apply]
    have e1 : (⟨p, h1⟩ : Fin (k + k)) = Fin.natAdd k ⟨p - k, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [e1, finSumFinEquiv_symm_apply_natAdd, hM]
  · rfl
  · rfl

theorem rowsVanish_emb (k : ℕ) (M : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) A) :
    SterS.RowsVanish (k + k) ((emb A F k M : ↥(sub A F)) : E A) :=
  rowsVanish_block _ _

end Emb

end ScalarAux

end Ster2014

end DartLean
