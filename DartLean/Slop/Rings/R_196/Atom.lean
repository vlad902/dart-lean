module

public import DartLean.Slop.Rings.R_196.EmbeddingReduction
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-! # `R_196`, stream A: the generic `2 × 2` matrix is full and a matrix atom

Over `A = ℚ⟨x_0, …, x_7⟩` (`A8`), the generic matrices `X = (x_{2i+j})` and `X' = (x_{4+2i+j})`
are **full** (`isFull_Xmat`, `isFull_Xmat'`) and **matrix atoms**: in every square factorization
`X = PQ` one factor is invertible (`Xmat_atom`, `Xmat'_atom`; Cohn *FIR* Cor 5.8.10 p. 318).

Everything is proved for `genMat g = (gen (g i j))` over `FA K σ = K[FreeMonoid σ]` with `g`
injective, then transported along `FreeAlgebra.equivMonoidAlgebraFreeMonoid`.

## Route (a shortened form of Cohn's)

1. **Normalization** (Cohn *FIR* Lemma 5.8.7 via Cor 2.4.5, specialised to `n = 2`). Pick two
   distinct letters `y₀, y₁` of the *same* alphabet (no auxiliary algebra is needed), put
   `aⱼ = Σᵢ yᵢ Pᵢⱼ`, `bⱼ = Σₖ Qⱼₖ yₖ`; then `Σⱼ aⱼ bⱼ = Σᵢₖ yᵢ Xᵢₖ yₖ` has degree `≤ 3` while
   `deg aⱼ = deg(col j P) + 1`, `deg bⱼ = deg(row j Q) + 1`. If some
   `deg(col j P) + deg(row j Q) ≥ 2`, the family `(bⱼ)` is left dependent, hence (weak algorithm,
   `FA.hasWeakAlgorithm_filtration`) some `b_m` is reducible by `t · b_o`, and the row operation
   `row m ← row m − t · row o` (a unit `1 − E_{mo}(t)`) strictly lowers the degree of row `m` of
   `Q`. Induction on the sum of row degrees gives `U ∈ GL₂` with `P U⁻¹, U Q` **normal**:
   `deg(col j) + deg(row j) ≤ 1` for each `j` (`exists_normal`). Fullness of `X` keeps the rows of
   `Q` nonzero throughout.
2. **Finish** (`isUnit_of_normal`). Normal means: for each `j`, column `j` of `P` or row `j` of `Q`
   is a scalar vector. If all of `Q` (or all of `P`) is scalar it is invertible, or else it has a
   scalar kernel vector; otherwise a scalar column `p` of `P` and a scalar row `q` of `Q` with
   different indices exist. In every non-invertible case one finds nonzero `γ, δ ∈ K²` with
   `γᵀ X δ = 0`, impossible because the four entries of `X` are distinct letters (`genMat_bilin`).
   This is simpler than a "top components" finish: no degree-`1` analysis is needed.
3. **Fullness** (`isFull_genMat`) is the `2 × 1 · 1 × 2` case, by degree additivity.
-/

open Matrix

namespace DartLean.FreeField.R196.Atom

open DartLean DartLean.FA MonoidAlgebra

variable {K : Type} [Field K] {σ : Type}

/-! ## Degree lemmas in `FA K σ` -/

theorem degFn_gen (a : σ) : degFn (gen (K := K) a) = 1 := by
  simp [degFn, support_gen]

theorem coeff_mul_gen (p : FA K σ) (g : σ) (w : FreeMonoid σ) :
    (p * gen g).coeff (w * FreeMonoid.of g) = p.coeff w := by
  rw [gen, coeff_mul_single_mul, mul_one]

theorem coeff_mul_gen_of_ne {g g' : σ} (hne : g ≠ g') (p : FA K σ) (w : FreeMonoid σ) :
    (p * gen (K := K) g).coeff (w * FreeMonoid.of g') = 0 := by
  rw [gen]
  refine coeff_mul_single_of_forall_mul_ne 1 p fun d hd => hne ?_
  have := congrArg (fun x => (FreeMonoid.toList x).getLast?) hd
  simpa [FreeMonoid.toList_mul, List.getLast?_append] using this

/-- A nonzero `f` has a word of length `degFn f` in its support. -/
theorem le_degFn_of_coeff {f : FA K σ} {w : FreeMonoid σ} (h : f.coeff w ≠ 0) :
    (w.toList.length : WithBot ℕ) ≤ degFn f :=
  le_degFn (Finsupp.mem_support_iff.2 h)

/-- `degFn f ≤ 0` means `f` is a scalar. -/
theorem eq_algebraMap_of_degFn_le_zero {f : FA K σ} (h : degFn f ≤ 0) :
    f = algebraMap K (FA K σ) (eps f) := by
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun w => ?_)
  by_cases hw : w = 1
  · subst hw; rw [coeff_algebraMap_one, eps_apply]
  · rw [coeff_algebraMap_of_ne _ hw]
    by_contra hc
    have h1 := (le_degFn_of_coeff hc).trans h
    have : w.toList.length = 0 := by
      have : w.toList.length ≤ 0 := by exact_mod_cast h1
      omega
    exact hw (FreeMonoid.ext (List.length_eq_zero_iff.mp this))

/-! ## Vectors, and their encodings by two auxiliary letters -/

/-- The degree of a vector of length two. -/
noncomputable def vdeg (r : Fin 2 → FA K σ) : WithBot ℕ := max (degFn (r 0)) (degFn (r 1))

theorem degFn_le_vdeg (r : Fin 2 → FA K σ) (i : Fin 2) : degFn (r i) ≤ vdeg r := by
  fin_cases i
  exacts [le_max_left _ _, le_max_right _ _]

theorem vdeg_eq_bot_iff {r : Fin 2 → FA K σ} : vdeg r = ⊥ ↔ r = 0 := by
  constructor
  · intro h
    funext i
    exact degFn_eq_bot_iff.1 (le_bot_iff.1 (h ▸ degFn_le_vdeg r i))
  · rintro rfl
    simp [vdeg, degFn_zero]

/-- `∑ᵢ yᵢ cᵢ`. -/
noncomputable def encL (y : Fin 2 → σ) (c : Fin 2 → FA K σ) : FA K σ := ∑ i, gen (y i) * c i

/-- `∑ₖ rₖ yₖ`. -/
noncomputable def encR (y : Fin 2 → σ) (r : Fin 2 → FA K σ) : FA K σ := ∑ k, r k * gen (y k)

variable {y : Fin 2 → σ}

theorem coeff_encL (hy : y 0 ≠ y 1) (c : Fin 2 → FA K σ) (i : Fin 2) (w : FreeMonoid σ) :
    (encL y c).coeff (FreeMonoid.of (y i) * w) = (c i).coeff w := by
  simp only [encL, Fin.sum_univ_two, coeff_add, Finsupp.add_apply]
  fin_cases i
  · simp [coeff_gen_mul, coeff_gen_mul_of_ne (Ne.symm hy)]
  · simp [coeff_gen_mul, coeff_gen_mul_of_ne hy]

theorem coeff_encR (hy : y 0 ≠ y 1) (r : Fin 2 → FA K σ) (k : Fin 2) (w : FreeMonoid σ) :
    (encR y r).coeff (w * FreeMonoid.of (y k)) = (r k).coeff w := by
  simp only [encR, Fin.sum_univ_two, coeff_add, Finsupp.add_apply]
  fin_cases k
  · simp [coeff_mul_gen, coeff_mul_gen_of_ne (Ne.symm hy)]
  · simp [coeff_mul_gen, coeff_mul_gen_of_ne hy]

theorem add_one_le_of_coeff {f g : FA K σ} (h : ∀ w, f.coeff w ≠ 0 →
    (w.toList.length : WithBot ℕ) + 1 ≤ degFn g) : degFn f + 1 ≤ degFn g := by
  by_cases hf : f = 0
  · simp [hf, degFn_zero]
  obtain ⟨u, hu, hdeg⟩ := exists_degFn_eq hf
  rw [hdeg]
  exact h u (Finsupp.mem_support_iff.1 hu)

theorem vdeg_add_one_le {r : Fin 2 → FA K σ} {g : WithBot ℕ} (h : ∀ i, degFn (r i) + 1 ≤ g) :
    vdeg r + 1 ≤ g := by
  rcases le_total (degFn (r 0)) (degFn (r 1)) with hle | hle
  · rw [vdeg, max_eq_right hle]; exact h 1
  · rw [vdeg, max_eq_left hle]; exact h 0

theorem vdeg_le {r : Fin 2 → FA K σ} {g : WithBot ℕ} (h : ∀ i, degFn (r i) ≤ g) : vdeg r ≤ g :=
  max_le (h 0) (h 1)

theorem vdeg_add_one_le_encL (hy : y 0 ≠ y 1) (c : Fin 2 → FA K σ) :
    vdeg c + 1 ≤ degFn (encL y c) :=
  vdeg_add_one_le fun i => add_one_le_of_coeff fun w hw => by
    have := le_degFn_of_coeff (f := encL y c) (w := FreeMonoid.of (y i) * w)
      (by rwa [coeff_encL hy])
    simpa [FreeMonoid.toList_mul, List.length_append, add_comm] using this

theorem vdeg_add_one_le_encR (hy : y 0 ≠ y 1) (r : Fin 2 → FA K σ) :
    vdeg r + 1 ≤ degFn (encR y r) :=
  vdeg_add_one_le fun k => add_one_le_of_coeff fun w hw => by
    have := le_degFn_of_coeff (f := encR y r) (w := w * FreeMonoid.of (y k))
      (by rwa [coeff_encR hy])
    simpa [FreeMonoid.toList_mul, List.length_append] using this

theorem degFn_encL_le (c : Fin 2 → FA K σ) : degFn (encL y c) ≤ vdeg c + 1 := by
  have h : ∀ i, degFn (gen (K := K) (y i) * c i) ≤ vdeg c + 1 := fun i =>
    (degFn_mul_le _ _).trans (by rw [degFn_gen, add_comm]; gcongr; exact degFn_le_vdeg c i)
  rw [encL, Fin.sum_univ_two]
  exact (degFn_add_le _ _).trans (max_le (h 0) (h 1))

theorem degFn_encR_le (r : Fin 2 → FA K σ) : degFn (encR y r) ≤ vdeg r + 1 := by
  have h : ∀ k, degFn (r k * gen (K := K) (y k)) ≤ vdeg r + 1 := fun k =>
    (degFn_mul_le _ _).trans (by rw [degFn_gen]; gcongr; exact degFn_le_vdeg r k)
  rw [encR, Fin.sum_univ_two]
  exact (degFn_add_le _ _).trans (max_le (h 0) (h 1))

theorem encR_sub_mul (r s : Fin 2 → FA K σ) (t : FA K σ) :
    encR y (fun k => r k - t * s k) = encR y r - t * encR y s := by
  simp only [encR, Fin.sum_univ_two, sub_mul, mul_add, mul_assoc]
  abel

/-! ## Normalizing a factorization (Cohn *FIR* Lemma 5.8.7 via Cor 2.4.5, `n = 2`) -/

local notation "M2" => Matrix (Fin 2) (Fin 2) (FA K σ)

/-- The factorization `P * Q` is **normal**: for each `j`, `deg (col j P) + deg (row j Q) ≤ 1`. -/
def Normal (P Q : M2) : Prop := ∀ j, vdeg (fun i => P i j) + vdeg (Q j) ≤ 1

/-- The termination measure: the sum of the row degrees of `Q`. -/
noncomputable def meas (Q : M2) : ℕ := ∑ j, (vdeg (Q j)).unbotD 0

theorem row_ne_zero {X : M2} (hX : IsFull X) {P Q : M2} (hPQ : P * Q = X) (j : Fin 2) :
    Q j ≠ 0 := by
  intro hj
  apply hX 1 (by norm_num) (of fun i _ => P i (j + 1)) (of fun _ k => Q (j + 1) k)
  rw [← hPQ]
  ext i k
  have := congrFun hj k
  fin_cases j <;> simp_all [Matrix.mul_apply, Fin.sum_univ_two]

theorem sum_encL_mul_encR (P Q : M2) :
    ∑ j, encL y (fun i => P i j) * encR y (Q j) = encL y (fun i => encR y ((P * Q) i)) := by
  simp only [encL, encR, Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_mul, mul_assoc]
  abel

theorem WithBot.unbot'_lt {a b : WithBot ℕ} (ha : a ≠ ⊥) (h : a < b) :
    a.unbotD 0 < b.unbotD 0 := by
  obtain ⟨a, rfl⟩ := WithBot.ne_bot_iff_exists.1 ha
  obtain ⟨b, rfl⟩ := WithBot.ne_bot_iff_exists.1 (ne_bot_of_gt h)
  simpa using h

theorem step [Finite σ] (hy : y 0 ≠ y 1) {X : M2} (hX : IsFull X)
    (hdeg : ∀ i k, degFn (X i k) ≤ 1) {P Q : M2} (hPQ : P * Q = X) (hn : ¬ Normal P Q) :
    ∃ U : (Matrix (Fin 2) (Fin 2) (FA K σ))ˣ, meas ((U : M2) * Q) < meas Q := by
  classical
  have := Fintype.ofFinite σ
  set a : Fin 2 → FA K σ := fun j => encL y (fun i => P i j) with ha_def
  set b : Fin 2 → FA K σ := fun j => encR y (Q j) with hb_def
  have hb : ∀ j, vdeg (Q j) + 1 ≤ degFn (b j) := fun j => vdeg_add_one_le_encR hy _
  have ha : ∀ j, vdeg (fun i => P i j) + 1 ≤ degFn (a j) := fun j => vdeg_add_one_le_encL hy _
  have hsum : degFn (∑ j, a j * b j) ≤ 3 := by
    rw [sum_encL_mul_encR, hPQ]
    refine (degFn_encL_le _).trans ?_
    have : vdeg (fun i => encR y (X i)) ≤ 2 := vdeg_le fun i =>
      (degFn_encR_le _).trans (by
        have : vdeg (X i) ≤ 1 := vdeg_le fun k => hdeg i k
        calc vdeg (X i) + 1 ≤ 1 + 1 := by gcongr
          _ = 2 := rfl)
    calc vdeg (fun i => encR y (X i)) + 1 ≤ 2 + 1 := by gcongr
      _ = 3 := rfl
  obtain ⟨j0, hj0⟩ : ∃ j, ¬ vdeg (fun i => P i j) + vdeg (Q j) ≤ 1 := by
    by_contra hc
    exact hn fun j => by by_contra h; exact hc ⟨j, h⟩
  have hdep : (FA.filtration K σ).LeftDep b := by
    refine Or.inr ⟨a, ?_⟩
    simp only [FA.filtration_deg]
    refine lt_of_le_of_lt hsum (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => degFn (a i) + degFn (b i)) (Finset.mem_univ j0)))
    obtain ⟨p, hp⟩ := WithBot.ne_bot_iff_exists.1 (fun h => hj0 (by simp [h]) :
      vdeg (fun i => P i j0) ≠ ⊥)
    obtain ⟨q, hq⟩ := WithBot.ne_bot_iff_exists.1 (fun h => hj0 (by simp [h]) :
      vdeg (Q j0) ≠ ⊥)
    have hA := ha j0
    have hB := hb j0
    rw [← hp] at hA hj0
    rw [← hq] at hB hj0
    have hpq : 2 ≤ p + q := by
      by_contra hc
      have h1 : p + q ≤ 1 := by omega
      exact hj0 (by rw [← WithBot.coe_add]; exact WithBot.coe_le_coe.2 h1)
    calc (3 : WithBot ℕ) < ((p + 1 + (q + 1) : ℕ) : WithBot ℕ) := by exact_mod_cast (by omega)
      _ = ((p : WithBot ℕ) + 1) + ((q : WithBot ℕ) + 1) := by push_cast; rfl
      _ ≤ degFn (a j0) + degFn (b j0) := add_le_add hA hB
  -- a degree-compatible listing of `b`
  let w : Fin 2 → ℕ := fun i => if degFn (b 1) < degFn (b 0) then 1 - i.val else i.val
  have hwinj : Function.Injective w := by
    intro i j hij
    simp only [w] at hij
    split_ifs at hij <;> omega
  have hwc : ∀ i j, (FA.filtration K σ).deg (b i) < (FA.filtration K σ).deg (b j) → w i < w j := by
    intro i j hij
    simp only [FA.filtration_deg] at hij
    by_cases h : degFn (b 1) < degFn (b 0) <;> fin_cases i <;> fin_cases j <;>
      simp only [w, h, ite_true, ite_false] <;>
      first | decide | exact absurd hij (lt_irrefl _) | exact absurd hij (lt_asymm h) |
        exact absurd hij h
  obtain ⟨m, hm⟩ := FA.hasWeakAlgorithm_filtration (Fin 2) b hdep w hwinj hwc
  have hQ : ∀ j, Q j ≠ 0 := row_ne_zero hX hPQ
  have hbm : b m ≠ 0 := by
    intro h0
    have := hb m
    rw [h0, degFn_zero, le_bot_iff] at this
    exact hQ m (vdeg_eq_bot_iff.1 (by simpa using this))
  rcases hm with hm | ⟨c, hlt, -⟩
  · exact absurd hm hbm
  set o : Fin 2 := m + 1 with ho
  have hom : o ≠ m := by fin_cases m <;> decide
  obtain ⟨t, ht⟩ : ∃ t, (∑ j, c j * if w j < w m then b j else 0) = t * b o := by
    fin_cases m
    · by_cases h : w 1 < w 0
      · exact ⟨c 1, by simp [Fin.sum_univ_two, h, o]⟩
      · exact ⟨0, by simp [Fin.sum_univ_two, h, o]⟩
    · by_cases h : w 0 < w 1
      · exact ⟨c 0, by simp [Fin.sum_univ_two, h, o]⟩
      · exact ⟨0, by simp [Fin.sum_univ_two, h, o]⟩
  simp only [FA.filtration_deg, ht] at hlt
  -- the row operation `row m ← row m - t * row o`
  let S : M2 := Matrix.single m o t
  have hSS : S * S = 0 := Matrix.single_mul_single_of_ne (c := t) m o m hom _
  let U : M2ˣ := ⟨1 - S, 1 + S, by noncomm_ring; rw [hSS]; simp,
    by noncomm_ring; rw [hSS]; simp⟩
  refine ⟨U, ?_⟩
  have hUQ : ∀ j, j ≠ m → ((U : M2) * Q) j = Q j := by
    intro j hj
    funext k
    simp [U, S, sub_mul, Matrix.single_mul_apply_of_ne (c := t) m o j k hj Q]
  have hUQm : ((U : M2) * Q) m = fun k => Q m k - t * Q o k := by
    funext k
    simp [U, S, sub_mul, Matrix.single_mul_apply_same]
  have hPQ' : (P * (↑U⁻¹ : M2)) * ((U : M2) * Q) = X := by
    rw [mul_assoc, ← mul_assoc (↑U⁻¹ : M2), Units.inv_mul, one_mul, hPQ]
  have hlt' : vdeg (((U : M2) * Q) m) < vdeg (Q m) := by
    by_contra hc
    rw [not_lt] at hc
    have h1 := vdeg_add_one_le_encR hy (((U : M2) * Q) m)
    rw [hUQm, encR_sub_mul] at h1
    have h2 := degFn_encR_le (y := y) (Q m)
    have : vdeg (Q m) + 1 ≤ vdeg (fun k => Q m k - t * Q o k) + 1 := by
      rw [← hUQm]; gcongr
    exact absurd (lt_of_lt_of_le hlt (h2.trans (this.trans h1))) (lt_irrefl _)
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨m, Finset.mem_univ _, ?_⟩
  · by_cases hj : j = m
    · subst hj; exact (WithBot.unbot'_lt (vdeg_eq_bot_iff.not.2 (row_ne_zero hX hPQ' _))
        hlt').le
    · rw [hUQ j hj]
  · exact WithBot.unbot'_lt (vdeg_eq_bot_iff.not.2 (row_ne_zero hX hPQ' _)) hlt'

theorem exists_normal [Finite σ] (hy : y 0 ≠ y 1) {X : M2} (hX : IsFull X)
    (hdeg : ∀ i k, degFn (X i k) ≤ 1) :
    ∀ (N : ℕ) (P Q : M2), P * Q = X → meas Q = N →
      ∃ U : (Matrix (Fin 2) (Fin 2) (FA K σ))ˣ, Normal (P * (↑U⁻¹ : M2)) ((U : M2) * Q) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro P Q hPQ hN
  by_cases hn : Normal P Q
  · exact ⟨1, by simpa using hn⟩
  obtain ⟨U, hU⟩ := step hy hX hdeg hPQ hn
  have hPQ' : (P * (↑U⁻¹ : M2)) * ((U : M2) * Q) = X := by
    rw [mul_assoc, ← mul_assoc (↑U⁻¹ : M2), Units.inv_mul, one_mul, hPQ]
  obtain ⟨V, hV⟩ := ih _ (hN ▸ hU) _ _ hPQ' rfl
  refine ⟨V * U, ?_⟩
  simpa [_root_.mul_inv_rev, mul_assoc] using hV

/-! ## The generic matrix -/

/-- The generic `2 × 2` matrix on the letters `g i j`. -/
noncomputable def genMat (g : Fin 2 → Fin 2 → σ) : M2 := of fun i j => gen (g i j)

variable {g : Fin 2 → Fin 2 → σ}

theorem coeff_gen_of [DecidableEq σ] (a b : σ) :
    (gen (K := K) a).coeff (FreeMonoid.of b) = if a = b then 1 else 0 := by
  split_ifs with h
  · subst h; exact coeff_gen_self a
  · exact coeff_gen_of_ne (fun h' => h (FreeMonoid.of_injective h').symm)

/-- `γᵀ X δ ≠ 0` for nonzero scalar vectors: the four entries of `X` are `K`-independent. -/
theorem genMat_bilin (hg : ∀ i k i' k', g i k = g i' k' → i = i' ∧ k = k') (γ δ : Fin 2 → K)
    (h : (fun i => algebraMap K (FA K σ) (γ i)) ᵥ* genMat g ⬝ᵥ
      (fun k => algebraMap K (FA K σ) (δ k)) = 0) : γ = 0 ∨ δ = 0 := by
  classical
  have hg' : ∀ i k i' k', g i k = g i' k' ↔ (i = i' ∧ k = k') := fun i k i' k' =>
    ⟨hg i k i' k', by rintro ⟨rfl, rfl⟩; rfl⟩
  have hr : ∀ (x : FA K σ) (d : K), x * algebraMap K (FA K σ) d = d • x := fun x d => by
    rw [Algebra.smul_def, Algebra.commutes]
  have hc : ∀ i k, γ i * δ k = 0 := by
    intro i k
    have := congrArg (fun f : FA K σ => f.coeff (FreeMonoid.of (g i k))) h
    simp only [vecMul, dotProduct, Fin.sum_univ_two, genMat, Matrix.of_apply, hr,
      ← Algebra.smul_def, coeff_add, Finsupp.add_apply, coeff_smul_apply,
      coeff_gen_of, hg', coeff_zero, Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul] at this
    fin_cases i <;> fin_cases k <;> simpa [mul_comm] using this
  by_contra hne
  rw [not_or] at hne
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne.1
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne.2
  exact mul_ne_zero hi hk (hc i k)

theorem genMat_no_factor (hg : ∀ i k i' k', g i k = g i' k' → i = i' ∧ k = k') {ι : Type*}
    [Fintype ι] {P : Matrix (Fin 2) ι (FA K σ)} {Q : Matrix ι (Fin 2) (FA K σ)}
    (hPQ : P * Q = genMat g) {γ δ : Fin 2 → K} (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (h : ∀ j, ((fun i => algebraMap K (FA K σ) (γ i)) ᵥ* P) j = 0 ∨
      (Q *ᵥ fun k => algebraMap K (FA K σ) (δ k)) j = 0) : False := by
  have hz : (fun i => algebraMap K (FA K σ) (γ i)) ᵥ* genMat g ⬝ᵥ
      (fun k => algebraMap K (FA K σ) (δ k)) = 0 := by
    rw [← hPQ, ← vecMul_vecMul, ← dotProduct_mulVec]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases h j with h | h
    · rw [h, zero_mul]
    · rw [h, mul_zero]
  rcases genMat_bilin hg γ δ hz with h1 | h1
  · exact hγ h1
  · exact hδ h1

/-- Every scalar vector of length two has a nonzero orthogonal vector. -/
theorem exists_ortho (p : Fin 2 → K) : ∃ γ : Fin 2 → K, γ ≠ 0 ∧ γ ⬝ᵥ p = 0 := by
  obtain ⟨γ, hγ, h⟩ := (Matrix.exists_vecMul_eq_zero_iff (M := of fun i (_ : Fin 2) => p i)).2
    (by simp [det_fin_two])
  exact ⟨γ, hγ, by simpa [vecMul, dotProduct] using congrFun h 0⟩

theorem WithBot.le_zero_or_le_zero {a b : WithBot ℕ} (h : a + b ≤ 1) : a ≤ 0 ∨ b ≤ 0 := by
  induction a using WithBot.recBotCoe with
  | bot => exact Or.inl bot_le
  | coe a =>
    induction b using WithBot.recBotCoe with
    | bot => exact Or.inr bot_le
    | coe b =>
      have h' : ((a + b : ℕ) : WithBot ℕ) ≤ ((1 : ℕ) : WithBot ℕ) := by
        exact h
      have : a + b ≤ 1 := WithBot.coe_le_coe.1 h'
      rcases Nat.eq_zero_or_pos a with ha | ha
      · left; simp [ha]
      · right; have : b = 0 := by omega
        simp [this]

theorem scalar_of_vdeg_le_zero {r : Fin 2 → FA K σ} (h : vdeg r ≤ 0) (k : Fin 2) :
    r k = algebraMap K (FA K σ) (eps (r k)) :=
  eq_algebraMap_of_degFn_le_zero ((degFn_le_vdeg r k).trans h)

/-- **The bespoke finish**: a normal factorization of the generic matrix is trivial. -/
theorem isUnit_of_normal (hg : ∀ i k i' k', g i k = g i' k' → i = i' ∧ k = k') {P Q : M2}
    (hPQ : P * Q = genMat g) (hn : Normal P Q) : IsUnit P ∨ IsUnit Q := by
  classical
  set f := algebraMap K (FA K σ)
  have hsc : ∀ j, (∀ i, P i j = f (eps (P i j))) ∨ (∀ k, Q j k = f (eps (Q j k))) := fun j =>
    (WithBot.le_zero_or_le_zero (hn j)).imp (fun h => scalar_of_vdeg_le_zero h)
      (fun h => scalar_of_vdeg_le_zero h)
  have e0 : (Pi.single 0 1 : Fin 2 → K) ≠ 0 := fun h => by simpa using congrFun h 0
  by_cases hQs : ∀ j k, Q j k = f (eps (Q j k))
  · set Q₀ : Matrix (Fin 2) (Fin 2) K := of fun j k => eps (Q j k)
    have hQ : Q = Q₀.map f := Matrix.ext fun j k => hQs j k
    by_cases hdet : Q₀.det = 0
    · obtain ⟨δ, hδ, hQδ⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hdet
      refine (genMat_no_factor hg hPQ e0 hδ fun j => Or.inr ?_).elim
      have := RingHom.map_mulVec f Q₀ δ j
      rw [hQδ] at this
      rw [hQ]
      exact this.symm.trans (by simp)
    · right
      rw [hQ]
      exact ((Matrix.isUnit_iff_isUnit_det Q₀).2 (isUnit_iff_ne_zero.2 hdet)).map f.mapMatrix
  by_cases hPs : ∀ i j, P i j = f (eps (P i j))
  · set P₀ : Matrix (Fin 2) (Fin 2) K := of fun i j => eps (P i j)
    have hP : P = P₀.map f := Matrix.ext fun i j => hPs i j
    by_cases hdet : P₀.det = 0
    · obtain ⟨γ, hγ, hγP⟩ := (Matrix.exists_vecMul_eq_zero_iff).2 hdet
      refine (genMat_no_factor hg hPQ hγ e0 fun j => Or.inl ?_).elim
      have := RingHom.map_vecMul f P₀ γ j
      rw [hγP] at this
      rw [hP]
      exact this.symm.trans (by simp)
    · left
      rw [hP]
      exact ((Matrix.isUnit_iff_isUnit_det P₀).2 (isUnit_iff_ne_zero.2 hdet)).map f.mapMatrix
  exfalso
  push Not at hQs hPs
  obtain ⟨j1, k1, hk1⟩ := hQs
  obtain ⟨i2, j2, hi2⟩ := hPs
  have hc1 : ∀ i, P i j1 = f (eps (P i j1)) := (hsc j1).resolve_right fun h => hk1 (h k1)
  have hc2 : ∀ k, Q j2 k = f (eps (Q j2 k)) := (hsc j2).resolve_left fun h => hi2 (h i2)
  have h12 : j1 ≠ j2 := by rintro rfl; exact hi2 (hc1 i2)
  obtain ⟨γ, hγ, hγp⟩ := exists_ortho fun i => eps (P i j1)
  obtain ⟨δ, hδ, hδq⟩ := exists_ortho fun k => eps (Q j2 k)
  refine genMat_no_factor hg hPQ hγ hδ fun j => ?_
  rcases eq_or_ne j j1 with hj | hj
  · left
    rw [hj]
    simp only [vecMul, dotProduct]
    rw [Finset.sum_congr rfl fun i _ => by rw [hc1 i, ← map_mul], ← map_sum]
    have : ∑ i, γ i * eps (P i j1) = 0 := by simpa [dotProduct] using hγp
    rw [this, map_zero]
  · right
    have hj2 : j = j2 := by
      have h1 := Fin.val_ne_of_ne hj
      have h2 := Fin.val_ne_of_ne h12
      apply Fin.ext
      omega
    subst hj2
    simp only [mulVec, dotProduct]
    rw [Finset.sum_congr rfl fun k _ => by rw [hc2 k, ← map_mul], ← map_sum]
    have : ∑ k, eps (Q j k) * δ k = 0 := by
      simpa [dotProduct, mul_comm] using hδq
    rw [this, map_zero]

theorem WithBot.exists_of_add_eq_one {a b : WithBot ℕ} (h : a + b = 1) :
    ∃ p q : ℕ, a = p ∧ b = q ∧ p + q = 1 := by
  induction a using WithBot.recBotCoe with
  | bot => simp at h
  | coe p =>
    induction b using WithBot.recBotCoe with
    | bot => simp at h
    | coe q => exact ⟨p, q, rfl, rfl, WithBot.coe_inj.1 h⟩

/-- **(A5)** The generic `2 × 2` matrix is full: it is not a `2 × 1` by `1 × 2` product. -/
theorem isFull_genMat [Finite σ] (hg : ∀ i k i' k', g i k = g i' k' → i = i' ∧ k = k') :
    IsFull (genMat (K := K) g) := by
  classical
  have := Fintype.ofFinite σ
  set f := algebraMap K (FA K σ)
  have e0 : (Pi.single 0 1 : Fin 2 → K) ≠ 0 := fun h => by simpa using congrFun h 0
  intro r hr P Q hPQ
  interval_cases r
  · have := congrFun (congrFun hPQ 0) 0
    simp only [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, genMat,
      Matrix.of_apply] at this
    exact gen_ne_zero _ this.symm
  have he : ∀ i k, P i 0 * Q 0 k = gen (g i k) := fun i k => by
    simpa [Matrix.mul_apply, genMat] using congrFun (congrFun hPQ i) k
  have hmul : ∀ a b : FA K σ, degFn (a * b) = degFn a + degFn b := fun a b =>
    (FA.filtration K σ).deg_mul_of_oneTerm
      ((FA.filtration K σ).hasNTermWeakAlgorithm_of_hasWeakAlgorithm
        FA.hasWeakAlgorithm_filtration 1) a b
  have hd : ∀ i k, degFn (P i 0) + degFn (Q 0 k) = 1 := fun i k => by
    rw [← hmul, he, degFn_gen]
  obtain ⟨p0, q0, hp0, hq0, h00⟩ := WithBot.exists_of_add_eq_one (hd 0 0)
  obtain ⟨p1, q0', hp1, hq0', h10⟩ := WithBot.exists_of_add_eq_one (hd 1 0)
  obtain ⟨p0', q1, hp0', hq1, h01⟩ := WithBot.exists_of_add_eq_one (hd 0 1)
  have e1 : q0' = q0 := WithBot.coe_inj.1 (hq0'.symm.trans hq0)
  have e2 : p0' = p0 := WithBot.coe_inj.1 (hp0'.symm.trans hp0)
  rcases (by omega : (p0 = 0 ∧ p1 = 0) ∨ (q0 = 0 ∧ q1 = 0)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- the column is scalar
    have hu : ∀ i, P i 0 = f (eps (P i 0)) := fun i => eq_algebraMap_of_degFn_le_zero (by
      fin_cases i
      · simp [hp0, h1]
      · simp [hp1, h2])
    obtain ⟨γ, hγ, hγp⟩ := exists_ortho fun i => eps (P i 0)
    refine genMat_no_factor hg hPQ hγ e0 fun j => Or.inl ?_
    rw [Subsingleton.elim j 0]
    simp only [vecMul, dotProduct]
    rw [Finset.sum_congr rfl fun i _ => by rw [hu i, ← map_mul], ← map_sum]
    have : ∑ i, γ i * eps (P i 0) = 0 := by simpa [dotProduct] using hγp
    rw [this, map_zero]
  · -- the row is scalar
    have hv : ∀ k, Q 0 k = f (eps (Q 0 k)) := fun k => eq_algebraMap_of_degFn_le_zero (by
      fin_cases k
      · simp [hq0, h1]
      · simp [hq1, h2])
    obtain ⟨δ, hδ, hδq⟩ := exists_ortho fun k => eps (Q 0 k)
    refine genMat_no_factor hg hPQ e0 hδ fun j => Or.inr ?_
    rw [Subsingleton.elim j 0]
    simp only [mulVec, dotProduct]
    rw [Finset.sum_congr rfl fun k _ => by rw [hv k, ← map_mul], ← map_sum]
    have : ∑ k, eps (Q 0 k) * δ k = 0 := by simpa [dotProduct, mul_comm] using hδq
    rw [this, map_zero]

/-- **(A4)** The generic `2 × 2` matrix is a matrix atom over the free algebra. -/
theorem atom_genMat [Finite σ] (hg : ∀ i k i' k', g i k = g i' k' → i = i' ∧ k = k')
    {P Q : M2} (h : P * Q = genMat g) : IsUnit P ∨ IsUnit Q := by
  have hy : g 0 0 ≠ g 0 1 := fun h' => by simpa using (hg _ _ _ _ h').2
  obtain ⟨U, hU⟩ := exists_normal (y := fun i => g 0 i) hy (isFull_genMat hg)
    (fun i k => by simp [genMat, degFn_gen]) _ P Q h rfl
  have hPQ' : (P * (↑U⁻¹ : M2)) * ((U : M2) * Q) = genMat g := by
    rw [mul_assoc, ← mul_assoc (↑U⁻¹ : M2), Units.inv_mul, one_mul, h]
  rcases isUnit_of_normal hg hPQ' hU with h1 | h1
  · exact Or.inl ((Units.isUnit_mul_units P U⁻¹).1 h1)
  · exact Or.inr ((Units.isUnit_units_mul U Q).1 h1)

/-! ## Transfer to `A8 = FreeAlgebra ℚ (Fin 8)` -/

/-- `A8 ≃ FA ℚ (Fin 8)`. -/
noncomputable def eA : A8 ≃+* FA ℚ (Fin 8) :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := Fin 8)).toRingEquiv

theorem eA_ι (x : Fin 8) : eA (FreeAlgebra.ι ℚ x) = gen x := by
  simp [eA, FreeAlgebra.equivMonoidAlgebraFreeMonoid, gen, MonoidAlgebra.of_apply]

/-- The letters of `X`. -/
def gX : Fin 2 → Fin 2 → Fin 8 := fun i j => ⟨2 * i + j, by have := i.isLt; have := j.isLt; omega⟩

/-- The letters of `X'`. -/
def gX' : Fin 2 → Fin 2 → Fin 8 := fun i j => ⟨4 + 2 * i + j, by have := i.isLt; have := j.isLt; omega⟩

theorem gX_inj : ∀ i k i' k', gX i k = gX i' k' → i = i' ∧ k = k' := by decide

theorem gX'_inj : ∀ i k i' k', gX' i k = gX' i' k' → i = i' ∧ k = k' := by decide

theorem mapMatrix_Xmat : eA.mapMatrix Xmat = genMat gX :=
  Matrix.ext fun i j => by simp [Xmat, genMat, gX, eA_ι]

theorem mapMatrix_Xmat' : eA.mapMatrix Xmat' = genMat gX' :=
  Matrix.ext fun i j => by simp [Xmat', genMat, gX', eA_ι]

theorem isFull_of_mapMatrix {M : Matrix (Fin 2) (Fin 2) A8} (h : IsFull (eA.mapMatrix M)) :
    IsFull M := by
  have := isHonest_of_leftInverse (eA.symm : FA ℚ (Fin 8) →+* A8) (eA : A8 →+* FA ℚ (Fin 8))
    (fun r => by simp) 2 _ h
  convert this
  ext i j
  simp

theorem atom_of_mapMatrix {M : Matrix (Fin 2) (Fin 2) A8} {g : Fin 2 → Fin 2 → Fin 8}
    (hg : ∀ i k i' k', g i k = g i' k' → i = i' ∧ k = k') (hM : eA.mapMatrix M = genMat g)
    (P Q : Matrix (Fin 2) (Fin 2) A8) (h : P * Q = M) : IsUnit P ∨ IsUnit Q := by
  have h' : eA.mapMatrix P * eA.mapMatrix Q = genMat g := by rw [← map_mul, h, hM]
  exact (atom_genMat hg h').imp (isUnit_map_iff eA.mapMatrix P).1 (isUnit_map_iff eA.mapMatrix Q).1

/-- **(A5)** `X` is full over `A = ℚ⟨x_ij, x'_ij⟩`. -/
theorem isFull_Xmat : IsFull Xmat :=
  isFull_of_mapMatrix (mapMatrix_Xmat ▸ isFull_genMat gX_inj)

/-- **(A5)** `X'` is full over `A`. -/
theorem isFull_Xmat' : IsFull Xmat' :=
  isFull_of_mapMatrix (mapMatrix_Xmat' ▸ isFull_genMat gX'_inj)

/-- **(A4)** `X` is a matrix atom over `A` (Cohn *FIR* Cor 5.8.10 p. 318). -/
theorem Xmat_atom (P Q : Matrix (Fin 2) (Fin 2) A8) (h : P * Q = Xmat) : IsUnit P ∨ IsUnit Q :=
  atom_of_mapMatrix gX_inj mapMatrix_Xmat P Q h

/-- **(A4)** `X'` is a matrix atom over `A`. -/
theorem Xmat'_atom (P Q : Matrix (Fin 2) (Fin 2) A8) (h : P * Q = Xmat') :
    IsUnit P ∨ IsUnit Q :=
  atom_of_mapMatrix gX'_inj mapMatrix_Xmat' P Q h

end DartLean.FreeField.R196.Atom
