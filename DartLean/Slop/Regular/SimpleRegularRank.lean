module

public import DartLean.Slop.Regular.RankFunction
public import DartLean.Slop.Regular.Comparability
public import DartLean.Slop.Regular.ContinuousRegularUnitRegular
public import DartLean.Slop.Injectivity.RegularSelfInjectiveTypes
public import DartLean.Slop.Socle.SemiArtinianComparability
public import DartLean.Slop.Injectivity.SelfInjectiveOrthogonal
public import DartLean.Slop.Radicals.SimpleRing
public import DartLean.Slop.FPF.FPFSimpleTop
public import DartLean.Slop.RingProperties.P_14.Meta
public import DartLean.Slop.RingProperties.P_13.Meta
public import Mathlib.RingTheory.SimpleRing.Matrix

@[expose] public section

/-!
# Rank function, comparability, and subdivision for simple regular self-injective rings

This file develops the dimension and rank theory of a simple, von Neumann regular, left
self-injective, Dedekind-finite ring `R` (following K. R. Goodearl, *Von Neumann Regular Rings*,
Pitman, 1979, Cor. 9.16, Prop. 10.28, Thm. 16.14, Cor. 16.15):

1. **Comparability of arbitrary idempotents (Goodearl, Cor. 9.16)**:
   For any idempotents `e, f : R`, either `R e ≲ R f` or `R f ≲ R e` (`comparable`).
   Obtained from disjoint comparability (`comparable_of_disjoint`) by passing to `M₂(R)`, where
   `E₀₀(e)` and `E₁₁(f)` are orthogonal. The same passes to every `Mₙ(R)` (`n > 0`), yielding
   comparability of finite direct sums `k • (R e)` vs `m • (R f)` (`copiesEmbeds_total`).

2. **Existence of the faithful normalized rank function (Goodearl, Thm. 16.14 & Cor. 16.15)**:
   `rankFunction` defines `N : PseudoRankFunction R` via
   `N(e) = inf { m / k | 0 < k ∧ k • (R e) ≲ m • R }` on idempotents and extends to all `x : R`
   via `R x = R (y x)`. It is faithful (`rankFunction_isRankFunction`), classifies embeddings and
   isomorphisms of idempotents (`embeds_iff_rank_le`, `iso_iff_rank_eq`), and is countably
   additive on essential closures of orthogonal sequences (`rank_closure_eq_tsum`).

3. **Subdivision (Goodearl, Prop. 10.28), rational cuts, and matrix units**:
   When `R` is not Artinian, `R` has no nonzero abelian idempotents (`not_isAbelianIdem`), so
   type-II halving (`exists_halving`) produces arbitrarily small nonzero idempotents under any
   nonzero idempotent. Combined with `rank_closure_eq_tsum`, every real `α ∈ [0, N(e)]` is
   realized by a sub-idempotent `f ≤ e` (`exists_idempotent_of_rank_eq`), giving `m`-fold
   subdivisions (`exists_subdivision`), rational cuts (`exists_idempotent_cut_rat`), and corner
   matrix units (`exists_corner_matrixUnits`, `exists_matrixUnits_of_subdivision`).

4. **Orthogonal sequences of prescribed ranks and vanishing**:
   `exists_orthogonal_seq` / `exists_orthogonal_seq_rat` produce orthogonal sequences of
   idempotents of any summable sequence of ranks `≤ 1`, and `eq_zero_of_orthogonal_mul_left` /
   `eq_zero_of_orthogonal_mul_right` show that an element annihilated on either side by an
   orthogonal sequence of total rank `1` is `0`.
-/

namespace DartLean.SimpleRegularRank

universe u

variable {R : Type u} [Ring R]

/-- `R e ≲ R f`, elementwise: `a ∈ e R f`, `b ∈ f R e`, `a * b = e`. -/
abbrev Embeds (e f : R) : Prop := SemiArtinianComparability.Embeds e f

/-! ## Section 1: Basic properties and inheritance to matrix rings -/

/-- Every simple ring is prime. -/
theorem isPrime_of_isSimpleRing (hsim : IsSimpleRing R) :
    ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0 := by
  intro a b hab
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    obtain ⟨n, s, t, hsum⟩ := SimpleRing.exists_sum_mul_mul_eq_one ha
    calc b = 1 * b := (one_mul b).symm
      _ = (∑ i, s i * a * t i) * b := by rw [hsum]
      _ = ∑ i, s i * (a * t i * b) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by noncomm_ring
      _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hab (t i), mul_zero]

/-- A unit-regular ring is Dedekind-finite. -/
theorem isDedekindFinite_of_isUnitRegular (hur : IsUnitRegular R) : IsDedekindFiniteMonoid R := by
  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨u, hu⟩ := hur a
  have hau : a * (u : R) = 1 := by
    calc a * (u : R) = a * (u : R) * (a * b) := by rw [hab, mul_one]
      _ = (a * (u : R) * a) * b := by noncomm_ring
      _ = a * b := by rw [← hu]
      _ = 1 := hab
  have ha : a = ((u⁻¹ : Rˣ) : R) := by
    calc a = a * ((u : R) * ((u⁻¹ : Rˣ) : R)) := by rw [u.mul_inv, mul_one]
      _ = (a * (u : R)) * ((u⁻¹ : Rˣ) : R) := by rw [mul_assoc]
      _ = ((u⁻¹ : Rˣ) : R) := by rw [hau, one_mul]
  have hb : b = (u : R) := by
    calc b = ((u : R) * ((u⁻¹ : Rˣ) : R)) * b := by rw [u.mul_inv, one_mul]
      _ = (u : R) * (a * b) := by rw [mul_assoc, ← ha]
      _ = (u : R) := by rw [hab, mul_one]
  rw [hb, ha, u.mul_inv]

/-- A regular, left self-injective, Dedekind-finite ring is unit-regular. -/
theorem isUnitRegular_of_regular_injective_df (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R) : IsUnitRegular R :=
  isUnitRegular_of_isVonNeumannRegular_of_isCSRing hreg (isCSRing_of_injective hinj) hdf

private theorem matrix_isSimpleRing (hsim : IsSimpleRing R) {n : ℕ} (hn : 0 < n) :
    IsSimpleRing (Matrix (Fin n) (Fin n) R) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact IsSimpleRing.matrix _ _

private theorem matrix_isVonNeumannRegular (hreg : IsVonNeumannRegular R) {n : ℕ} (hn : 0 < n) :
    IsVonNeumannRegular (Matrix (Fin n) (Fin n) R) :=
  MP_2_P_14 n hn hreg

private theorem matrix_injective (hinj : Module.Injective R R) {n : ℕ} (hn : 0 < n) :
    Module.Injective (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R) :=
  Corner.injective_matrix_of_index ⟨0, hn⟩ hinj

private theorem matrix_isDedekindFinite (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R) {n : ℕ} (hn : 0 < n) :
    IsDedekindFiniteMonoid (Matrix (Fin n) (Fin n) R) :=
  isDedekindFinite_of_isUnitRegular
    (MP_2_P_13 n hn (isUnitRegular_of_regular_injective_df hreg hinj hdf))

/-! ## Section 2: Comparability of arbitrary idempotents (Goodearl, Cor. 9.16) -/

/-- **Goodearl, Cor. 9.16**: In a simple, von Neumann regular, left self-injective ring, any two
idempotents are comparable: `R e ≲ R f` or `R f ≲ R e`. -/
theorem comparable (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    Embeds e f ∨ Embeds f e := by
  let S := Matrix (Fin 2) (Fin 2) R
  have hsimS : IsSimpleRing S := matrix_isSimpleRing hsim (by decide)
  have hregS : IsVonNeumannRegular S := matrix_isVonNeumannRegular hreg (by decide)
  have hinjS : Module.Injective S S := matrix_injective hinj (by decide)
  have hcsS : IsCSRing S := isCSRing_of_injective hinjS
  have hnsS : IsLeftNonsingular S := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hregS
  have hprimeS := isPrime_of_isSimpleRing hsimS
  let E : S := Matrix.single (0 : Fin 2) 0 e
  let F : S := Matrix.single (1 : Fin 2) 1 f
  have hE : IsIdempotentElem E := isIdempotentElem_single he
  have hF : IsIdempotentElem F := isIdempotentElem_single hf
  have hFE : F * E = 0 := single_mul_single_eq_zero (by decide) f e
  have hdisj : Disjoint (Ideal.span {E} : Ideal S) (Ideal.span {F}) :=
    disjoint_span_of_mul_eq_zero hE hF hFE
  rcases comparable_of_disjoint hregS hcsS hnsS hprimeS hE hF hdisj with
    ⟨A, B, hEA, hAF, hBE, hAB⟩ | ⟨A, B, hFA, hAE, hBF, hAB⟩
  · left
    let B' : S := F * B
    have hFB' : F * B' = B' := by dsimp [B']; rw [← mul_assoc, hF.eq]
    have hB'E : B' * E = B' := by dsimp [B']; rw [mul_assoc, hBE]
    have hAB' : A * B' = E := by dsimp [B']; rw [← mul_assoc, hAF, hAB]
    refine ⟨A 0 1, B' 1 0, ?_, ?_, ?_, ?_, ?_⟩
    · have h := congrFun (congrFun hEA 0) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [E] using h
    · have h := congrFun (congrFun hAF 0) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [F] using h
    · have h := congrFun (congrFun hFB' 1) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [F] using h
    · have h := congrFun (congrFun hB'E 1) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [E] using h
    · have h00 : A 0 0 = 0 := by
        have h := congrFun (congrFun hAF 0) 0
        rw [Matrix.mul_apply, Fin.sum_univ_two] at h
        simpa [F] using h.symm
      have h := congrFun (congrFun hAB' 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, h00, zero_mul, zero_add] at h
      simpa [E] using h
  · right
    let B' : S := E * B
    have hEB' : E * B' = B' := by dsimp [B']; rw [← mul_assoc, hE.eq]
    have hB'F : B' * F = B' := by dsimp [B']; rw [mul_assoc, hBF]
    have hAB' : A * B' = F := by dsimp [B']; rw [← mul_assoc, hAE, hAB]
    refine ⟨A 1 0, B' 0 1, ?_, ?_, ?_, ?_, ?_⟩
    · have h := congrFun (congrFun hFA 1) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [F] using h
    · have h := congrFun (congrFun hAE 1) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [E] using h
    · have h := congrFun (congrFun hEB' 0) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [E] using h
    · have h := congrFun (congrFun hB'F 0) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [F] using h
    · have h11 : A 1 1 = 0 := by
        have h := congrFun (congrFun hAE 1) 1
        rw [Matrix.mul_apply, Fin.sum_univ_two] at h
        simpa [E] using h.symm
      have h := congrFun (congrFun hAB' 1) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, h11, zero_mul, add_zero] at h
      simpa [F] using h

/-- In a Dedekind-finite ring, mutual embedding of idempotents forces the original embedding
witnesses to be mutually inverse. -/
theorem mul_eq_of_embeds_of_embeds (hdf : IsDedekindFiniteMonoid R) {e f a b : R}
    (he : IsIdempotentElem e) (hea : e * a = a) (haf : a * f = a) (hfb : f * b = b)
    (hbe : b * e = b) (hab : a * b = e) (hfe : Embeds f e) : b * a = f := by
  obtain ⟨c, d, hfc, hce, hed, hdf', hcd⟩ := hfe
  let p := a * c
  let q := d * b
  have hep : e * p = p := by dsimp [p]; rw [← mul_assoc, hea]
  have hpe : p * e = p := by dsimp [p]; rw [mul_assoc, hce]
  have heq : e * q = q := by dsimp [q]; rw [← mul_assoc, hed]
  have hqe : q * e = q := by dsimp [q]; rw [mul_assoc, hbe]
  have hpq : p * q = e := by
    dsimp [p, q]
    calc a * c * (d * b) = a * (c * d) * b := by noncomm_ring
      _ = a * f * b := by rw [hcd]
      _ = e := by rw [haf, hab]
  have h1 : (p + (1 - e)) * (q + (1 - e)) = 1 := by
    have h1a : p * (1 - e) = 0 := by rw [mul_sub, mul_one, hpe, sub_self]
    have h1b : (1 - e) * q = 0 := by rw [sub_mul, one_mul, heq, sub_self]
    calc (p + (1 - e)) * (q + (1 - e))
        = p * q + p * (1 - e) + (1 - e) * q + (1 - e) * (1 - e) := by noncomm_ring
      _ = e + (1 - e) := by rw [hpq, h1a, h1b, he.one_sub.eq]; abel
      _ = 1 := by abel
  have h2 := hdf.mul_eq_one_symm h1
  have h2a : q * (1 - e) = 0 := by rw [mul_sub, mul_one, hqe, sub_self]
  have h2b : (1 - e) * p = 0 := by rw [sub_mul, one_mul, hep, sub_self]
  have hqp : q * p = e := by
    have h3 : q * p + (1 - e) = 1 := by
      calc q * p + (1 - e) = q * p + q * (1 - e) + (1 - e) * p + (1 - e) * (1 - e) := by
            rw [h2a, h2b, he.one_sub.eq]; abel
        _ = (q + (1 - e)) * (p + (1 - e)) := by noncomm_ring
        _ = 1 := h2
    calc q * p = (q * p + (1 - e)) - (1 - e) := by abel
      _ = 1 - (1 - e) := by rw [h3]
      _ = e := by abel
  calc b * a = (f * b) * (a * f) := by rw [hfb, haf]
    _ = c * d * b * a * (c * d) := by rw [← hcd]; noncomm_ring
    _ = c * (q * p) * d := by dsimp [p, q]; noncomm_ring
    _ = c * e * d := by rw [hqp]
    _ = f := by rw [hce, hcd]

/-! ## Section 2b: Finite direct sums of idempotents (`CopiesEmbeds`) -/

/-- `k • (R e) ≲ m • (R f)`, expressed directly via rectangular matrices. -/
def CopiesEmbeds (k : ℕ) (e : R) (m : ℕ) (f : R) : Prop :=
  ∃ (A : Matrix (Fin k) (Fin m) R) (B : Matrix (Fin m) (Fin k) R),
    (∀ i j, e * A i j = A i j ∧ A i j * f = A i j) ∧
    (∀ j i, f * B j i = B j i ∧ B j i * e = B j i) ∧
    A * B = Matrix.diagonal (fun _ : Fin k => e)

/-- The `n × n` diagonal matrix with `k` copies of `e` followed by zeros. -/
def diagBlock (n k : ℕ) (e : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal (fun i : Fin n => if i.val < k then e else 0)

theorem isIdempotentElem_diagBlock (n k : ℕ) {e : R} (he : IsIdempotentElem e) :
    IsIdempotentElem (diagBlock n k e) := by
  change diagBlock n k e * diagBlock n k e = diagBlock n k e
  rw [diagBlock, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs
  · exact he.eq
  · exact mul_zero 0

private theorem sum_fin_dite {n m : ℕ} (hm : m ≤ n) {M : Type*} [AddCommMonoid M]
    (f : Fin m → M) :
    (∑ j : Fin n, if hj : j.val < m then f ⟨j.val, hj⟩ else 0) = ∑ j : Fin m, f j := by
  have h1 : (∑ j : Fin n, if hj : j.val < m then f ⟨j.val, hj⟩ else 0) =
      ∑ j ∈ Finset.univ.image (Fin.castLE hm),
        if hj : j.val < m then f ⟨j.val, hj⟩ else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    have hge : ¬ j.val < m := fun hlt =>
      hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hge]
  rw [h1, Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective hm h)]
  exact Finset.sum_congr rfl fun j _ => by simp [j.isLt]

theorem CopiesEmbeds.zero_left (e : R) (m : ℕ) (f : R) : CopiesEmbeds 0 e m f :=
  ⟨0, 0, fun i => i.elim0, fun _ i => i.elim0, Matrix.ext fun i => i.elim0⟩

theorem CopiesEmbeds.zero_elem (k m : ℕ) (f : R) : CopiesEmbeds k (0 : R) m f :=
  ⟨0, 0, fun _ _ => by simp, fun _ _ => by simp, by ext i j; by_cases h : i = j <;> simp [h]⟩

theorem CopiesEmbeds.refl (k : ℕ) {e : R} (he : IsIdempotentElem e) : CopiesEmbeds k e k e := by
  refine ⟨Matrix.diagonal (fun _ => e), Matrix.diagonal (fun _ => e), ?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = j
    · subst h; simp [he.eq]
    · simp [h]
  · intro j i
    by_cases h : j = i
    · subst h; simp [he.eq]
    · simp [h]
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact he.eq

theorem CopiesEmbeds.trans {k m p : ℕ} {e f g : R}
    (h₁ : CopiesEmbeds k e m f) (h₂ : CopiesEmbeds m f p g) : CopiesEmbeds k e p g := by
  obtain ⟨A₁, B₁, hA₁, hB₁, hAB₁⟩ := h₁
  obtain ⟨A₂, B₂, hA₂, hB₂, hAB₂⟩ := h₂
  refine ⟨A₁ * A₂, B₂ * B₁, ?_, ?_, ?_⟩
  · intro i l
    constructor
    · rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, (hA₁ i j).1]
    · rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, (hA₂ j l).2]
  · intro l i
    constructor
    · rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, (hB₂ l j).1]
    · rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, (hB₁ j i).2]
  · calc (A₁ * A₂) * (B₂ * B₁) = A₁ * (A₂ * B₂) * B₁ := by simp only [Matrix.mul_assoc]
      _ = A₁ * Matrix.diagonal (fun _ : Fin m => f) * B₁ := by rw [hAB₂]
      _ = A₁ * B₁ := by
          congr 1
          ext i j
          rw [Matrix.mul_diagonal, (hA₁ i j).2]
      _ = Matrix.diagonal (fun _ : Fin k => e) := hAB₁

theorem CopiesEmbeds.of_le_same {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {e : R} (he : IsIdempotentElem e) :
    CopiesEmbeds k₁ e k₂ e := by
  refine ⟨Matrix.of fun i j => if i.val = j.val then e else 0,
    Matrix.of fun j i => if j.val = i.val then e else 0, ?_, ?_, ?_⟩
  · intro i j
    simp only [Matrix.of_apply]
    split_ifs <;> simp [he.eq]
  · intro j i
    simp only [Matrix.of_apply]
    split_ifs <;> simp [he.eq]
  · ext i₁ i₂
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single ⟨i₁.val, lt_of_lt_of_le i₁.isLt h⟩]
    · simp only [Matrix.of_apply, ↓reduceIte, Matrix.diagonal_apply]
      by_cases h12 : i₁ = i₂
      · subst h12; simp [he.eq]
      · have hne : i₁.val ≠ i₂.val := fun hv => h12 (Fin.ext hv)
        simp [h12, hne]
    · intro j _ hj
      have hne : i₁.val ≠ j.val := fun hv => hj (Fin.ext hv.symm)
      simp [hne]
    · simp

theorem CopiesEmbeds.one_iff_embeds {e f : R} : CopiesEmbeds 1 e 1 f ↔ Embeds e f := by
  constructor
  · rintro ⟨A, B, hA, hB, hAB⟩
    refine ⟨A 0 0, B 0 0, (hA 0 0).1, (hA 0 0).2, (hB 0 0).1, (hB 0 0).2, ?_⟩
    have h := congrFun (congrFun hAB 0) 0
    simpa [Matrix.mul_apply] using h
  · rintro ⟨a, b, hea, haf, hfb, hbe, hab⟩
    refine ⟨Matrix.of fun _ _ => a, Matrix.of fun _ _ => b,
      fun _ _ => ⟨hea, haf⟩, fun _ _ => ⟨hfb, hbe⟩, ?_⟩
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi; subst hj
    simpa [Matrix.mul_apply] using hab

theorem CopiesEmbeds.add_copies {k₁ k₂ m₁ m₂ : ℕ} {e f : R}
    (h₁ : CopiesEmbeds k₁ e m₁ f) (h₂ : CopiesEmbeds k₂ e m₂ f) :
    CopiesEmbeds (k₁ + k₂) e (m₁ + m₂) f := by
  obtain ⟨A₁, B₁, hA₁, hB₁, hAB₁⟩ := h₁
  obtain ⟨A₂, B₂, hA₂, hB₂, hAB₂⟩ := h₂
  let A : Matrix (Fin (k₁ + k₂)) (Fin (m₁ + m₂)) R :=
    Matrix.of fun i j =>
      if hi : i.val < k₁ then
        if hj : j.val < m₁ then A₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < m₁ then 0 else A₂ ⟨i.val - k₁, by omega⟩ ⟨j.val - m₁, by omega⟩
  let B : Matrix (Fin (m₁ + m₂)) (Fin (k₁ + k₂)) R :=
    Matrix.of fun j i =>
      if hj : j.val < m₁ then
        if hi : i.val < k₁ then B₁ ⟨j.val, hj⟩ ⟨i.val, hi⟩ else 0
      else
        if hi : i.val < k₁ then 0 else B₂ ⟨j.val - m₁, by omega⟩ ⟨i.val - k₁, by omega⟩
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro i j
    dsimp only [A, Matrix.of_apply]
    split_ifs with hi hj hj
    · exact hA₁ _ _
    · simp
    · simp
    · exact hA₂ _ _
  · intro j i
    dsimp only [B, Matrix.of_apply]
    split_ifs with hj hi hi
    · exact hB₁ _ _
    · simp
    · simp
    · exact hB₂ _ _
  · ext i₁ i₂
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    by_cases h1 : i₁.val < k₁ <;> by_cases h2 : i₂.val < k₁
    · have hsum2 : ∑ j : Fin m₂, A i₁ (Fin.natAdd m₁ j) * B (Fin.natAdd m₁ j) i₂ = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [A, h1]
      rw [hsum2, add_zero]
      have hsum1 : ∑ j : Fin m₁, A i₁ (Fin.castAdd m₂ j) * B (Fin.castAdd m₂ j) i₂ =
          (A₁ * B₁) ⟨i₁.val, h1⟩ ⟨i₂.val, h2⟩ := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun j _ => by simp [A, B, h1, h2]
      rw [hsum1, hAB₁, Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases heq : i₁ = i₂
      · subst heq; simp
      · have hne : (⟨i₁.val, h1⟩ : Fin k₁) ≠ ⟨i₂.val, h2⟩ := fun h =>
          heq (Fin.ext (congrArg (fun x : Fin k₁ => x.val) h))
        simp [heq, hne]
    · have hne : i₁ ≠ i₂ := fun h => h2 (h ▸ h1)
      have hs1 : ∑ j : Fin m₁, A i₁ (Fin.castAdd m₂ j) * B (Fin.castAdd m₂ j) i₂ = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [B, h2]
      have hs2 : ∑ j : Fin m₂, A i₁ (Fin.natAdd m₁ j) * B (Fin.natAdd m₁ j) i₂ = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [A, h1]
      rw [hs1, hs2, add_zero, Matrix.diagonal_apply_ne _ hne]
    · have hne : i₁ ≠ i₂ := fun h => h1 (h ▸ h2)
      have hs1 : ∑ j : Fin m₁, A i₁ (Fin.castAdd m₂ j) * B (Fin.castAdd m₂ j) i₂ = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [A, h1]
      have hs2 : ∑ j : Fin m₂, A i₁ (Fin.natAdd m₁ j) * B (Fin.natAdd m₁ j) i₂ = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [B, h2]
      rw [hs1, hs2, add_zero, Matrix.diagonal_apply_ne _ hne]
    · have hsum1 : ∑ j : Fin m₁, A i₁ (Fin.castAdd m₂ j) * B (Fin.castAdd m₂ j) i₂ = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [A, h1]
      rw [hsum1, zero_add]
      have hsum2 : ∑ j : Fin m₂, A i₁ (Fin.natAdd m₁ j) * B (Fin.natAdd m₁ j) i₂ =
          (A₂ * B₂) ⟨i₁.val - k₁, by omega⟩ ⟨i₂.val - k₁, by omega⟩ := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun j _ => by simp [A, B, h1, h2]
      rw [hsum2, hAB₂, Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases heq : i₁ = i₂
      · subst heq; simp
      · have hne : (⟨i₁.val - k₁, by omega⟩ : Fin k₂) ≠ ⟨i₂.val - k₁, by omega⟩ := fun h => by
          have hval : i₁.val - k₁ = i₂.val - k₁ := congrArg (fun x : Fin k₂ => x.val) h
          exact heq (Fin.ext (by omega))
        simp [heq, hne]

theorem CopiesEmbeds.mul_nat (c : ℕ) {k m : ℕ} {e f : R}
    (h : CopiesEmbeds k e m f) : CopiesEmbeds (c * k) e (c * m) f := by
  induction c with
  | zero => simpa using CopiesEmbeds.zero_left e 0 f
  | succ c ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact ih.add_copies h

theorem CopiesEmbeds.add_left_orth {k m₁ m₂ : ℕ} {e₁ e₂ f : R}
    (he12 : e₁ * e₂ = 0) (he21 : e₂ * e₁ = 0)
    (h₁ : CopiesEmbeds k e₁ m₁ f) (h₂ : CopiesEmbeds k e₂ m₂ f) :
    CopiesEmbeds k (e₁ + e₂) (m₁ + m₂) f := by
  obtain ⟨A₁, B₁, hA₁, hB₁, hAB₁⟩ := h₁
  obtain ⟨A₂, B₂, hA₂, hB₂, hAB₂⟩ := h₂
  let A : Matrix (Fin k) (Fin (m₁ + m₂)) R :=
    Matrix.of fun i j => if hj : j.val < m₁ then A₁ i ⟨j.val, hj⟩ else A₂ i ⟨j.val - m₁, by omega⟩
  let B : Matrix (Fin (m₁ + m₂)) (Fin k) R :=
    Matrix.of fun j i => if hj : j.val < m₁ then B₁ ⟨j.val, hj⟩ i else B₂ ⟨j.val - m₁, by omega⟩ i
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro i j
    dsimp only [A, Matrix.of_apply]
    split_ifs with hj
    · refine ⟨?_, (hA₁ _ _).2⟩
      rw [add_mul, (hA₁ _ _).1, ← (hA₁ _ _).1, ← mul_assoc, he21, zero_mul, add_zero]
    · refine ⟨?_, (hA₂ _ _).2⟩
      rw [add_mul, (hA₂ _ _).1, ← (hA₂ _ _).1, ← mul_assoc, he12, zero_mul, zero_add]
  · intro j i
    dsimp only [B, Matrix.of_apply]
    split_ifs with hj
    · refine ⟨(hB₁ _ _).1, ?_⟩
      rw [mul_add, (hB₁ _ _).2, ← (hB₁ _ _).2, mul_assoc, he12, mul_zero, add_zero]
    · refine ⟨(hB₂ _ _).1, ?_⟩
      rw [mul_add, (hB₂ _ _).2, ← (hB₂ _ _).2, mul_assoc, he21, mul_zero, zero_add]
  · ext i₁ i₂
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    have hsum1 : ∑ j : Fin m₁, A i₁ (Fin.castAdd m₂ j) * B (Fin.castAdd m₂ j) i₂ =
        (A₁ * B₁) i₁ i₂ := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by simp [A, B]
    have hsum2 : ∑ j : Fin m₂, A i₁ (Fin.natAdd m₁ j) * B (Fin.natAdd m₁ j) i₂ =
        (A₂ * B₂) i₁ i₂ := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by simp [A, B]
    rw [hsum1, hsum2, hAB₁, hAB₂, Matrix.diagonal_apply, Matrix.diagonal_apply,
      Matrix.diagonal_apply]
    split_ifs <;> simp

theorem CopiesEmbeds.add_right_orth {k m₁ m₂ : ℕ} {e₁ e₂ f : R}
    (he12 : e₁ * e₂ = 0) (he21 : e₂ * e₁ = 0)
    (h₁ : CopiesEmbeds m₁ f k e₁) (h₂ : CopiesEmbeds m₂ f k e₂) :
    CopiesEmbeds (m₁ + m₂) f k (e₁ + e₂) := by
  obtain ⟨A₁, B₁, hA₁, hB₁, hAB₁⟩ := h₁
  obtain ⟨A₂, B₂, hA₂, hB₂, hAB₂⟩ := h₂
  let A : Matrix (Fin (m₁ + m₂)) (Fin k) R :=
    Matrix.of fun i j => if hi : i.val < m₁ then A₁ ⟨i.val, hi⟩ j else A₂ ⟨i.val - m₁, by omega⟩ j
  let B : Matrix (Fin k) (Fin (m₁ + m₂)) R :=
    Matrix.of fun j i => if hi : i.val < m₁ then B₁ j ⟨i.val, hi⟩ else B₂ j ⟨i.val - m₁, by omega⟩
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro i j
    dsimp only [A, Matrix.of_apply]
    split_ifs with hi
    · refine ⟨(hA₁ _ _).1, ?_⟩
      rw [mul_add, (hA₁ _ _).2, ← (hA₁ _ _).2, mul_assoc, he12, mul_zero, add_zero]
    · refine ⟨(hA₂ _ _).1, ?_⟩
      rw [mul_add, (hA₂ _ _).2, ← (hA₂ _ _).2, mul_assoc, he21, mul_zero, zero_add]
  · intro j i
    dsimp only [B, Matrix.of_apply]
    split_ifs with hi
    · refine ⟨?_, (hB₁ _ _).2⟩
      rw [add_mul, (hB₁ _ _).1, ← (hB₁ _ _).1, ← mul_assoc, he21, zero_mul, add_zero]
    · refine ⟨?_, (hB₂ _ _).2⟩
      rw [add_mul, (hB₂ _ _).1, ← (hB₂ _ _).1, ← mul_assoc, he12, zero_mul, zero_add]
  · ext i₁ i₂
    rw [Matrix.mul_apply]
    by_cases h1 : i₁.val < m₁ <;> by_cases h2 : i₂.val < m₁
    · have : (∑ j : Fin k, A i₁ j * B j i₂) = (A₁ * B₁) ⟨i₁.val, h1⟩ ⟨i₂.val, h2⟩ := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun j _ => by simp [A, B, h1, h2]
      rw [this, hAB₁, Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases heq : i₁ = i₂
      · subst heq; simp
      · have hne : (⟨i₁.val, h1⟩ : Fin m₁) ≠ ⟨i₂.val, h2⟩ := fun h =>
          heq (Fin.ext (congrArg (fun x : Fin m₁ => x.val) h))
        simp [heq, hne]
    · have hne : i₁ ≠ i₂ := fun h => h2 (h ▸ h1)
      rw [Matrix.diagonal_apply_ne _ hne]
      exact Finset.sum_eq_zero fun j _ => by
        simp only [A, B, Matrix.of_apply, h1, h2, ↓reduceDIte]
        rw [← (hA₁ _ _).2, ← (hB₂ _ _).1, mul_assoc, ← mul_assoc e₁, he12, zero_mul, mul_zero]
    · have hne : i₁ ≠ i₂ := fun h => h1 (h ▸ h2)
      rw [Matrix.diagonal_apply_ne _ hne]
      exact Finset.sum_eq_zero fun j _ => by
        simp only [A, B, Matrix.of_apply, h1, h2, ↓reduceDIte]
        rw [← (hA₂ _ _).2, ← (hB₁ _ _).1, mul_assoc, ← mul_assoc e₂, he21, zero_mul, mul_zero]
    · have : (∑ j : Fin k, A i₁ j * B j i₂) =
          (A₂ * B₂) ⟨i₁.val - m₁, by omega⟩ ⟨i₂.val - m₁, by omega⟩ := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun j _ => by simp [A, B, h1, h2]
      rw [this, hAB₂, Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases heq : i₁ = i₂
      · subst heq; simp
      · have hne : (⟨i₁.val - m₁, by omega⟩ : Fin m₂) ≠ ⟨i₂.val - m₁, by omega⟩ := fun h => by
          have hval : i₁.val - m₁ = i₂.val - m₁ := congrArg (fun x : Fin m₂ => x.val) h
          exact heq (Fin.ext (by omega))
        simp [heq, hne]

/-- `CopiesEmbeds k e m f` is equivalent to `Embeds (diagBlock n k e) (diagBlock n m f)` in
`Mₙ(R)` for any `n ≥ k, m`. -/
theorem copiesEmbeds_iff_embeds_diagBlock {n k m : ℕ} (hk : k ≤ n) (hm : m ≤ n) {e f : R} :
    CopiesEmbeds k e m f ↔ Embeds (diagBlock n k e) (diagBlock n m f) := by
  constructor
  · rintro ⟨A, B, hA, hB, hAB⟩
    let A' : Matrix (Fin n) (Fin n) R := Matrix.of fun i j =>
      if hi : i.val < k then if hj : j.val < m then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0
    let B' : Matrix (Fin n) (Fin n) R := Matrix.of fun j i =>
      if hj : j.val < m then if hi : i.val < k then B ⟨j.val, hj⟩ ⟨i.val, hi⟩ else 0 else 0
    refine ⟨A', B', ?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      rw [diagBlock, Matrix.diagonal_mul]
      dsimp only [A', Matrix.of_apply]
      split_ifs with hi hj
      · exact (hA _ _).1
      · simp
      · simp
    · ext i j
      rw [diagBlock, Matrix.mul_diagonal]
      dsimp only [A', Matrix.of_apply]
      split_ifs with hi hj
      · exact (hA _ _).2
      · simp
      · simp
      · simp
    · ext j i
      rw [diagBlock, Matrix.diagonal_mul]
      dsimp only [B', Matrix.of_apply]
      split_ifs with hj hi
      · exact (hB _ _).1
      · simp
      · simp
    · ext j i
      rw [diagBlock, Matrix.mul_diagonal]
      dsimp only [B', Matrix.of_apply]
      split_ifs with hj hi
      · exact (hB _ _).2
      · simp
      · simp
      · simp
    · ext i₁ i₂
      rw [Matrix.mul_apply, diagBlock, Matrix.diagonal_apply]
      by_cases h1 : i₁.val < k
      · by_cases h2 : i₂.val < k
        · have hterm : ∀ j : Fin n, A' i₁ j * B' j i₂ =
              if hj : j.val < m then A ⟨i₁.val, h1⟩ ⟨j.val, hj⟩ * B ⟨j.val, hj⟩ ⟨i₂.val, h2⟩
              else 0 := fun j => by
            dsimp only [A', B', Matrix.of_apply]
            split_ifs <;> simp
          simp_rw [hterm]
          rw [sum_fin_dite hm (fun j => A ⟨i₁.val, h1⟩ j * B j ⟨i₂.val, h2⟩)]
          change (A * B) ⟨i₁.val, h1⟩ ⟨i₂.val, h2⟩ = _
          rw [hAB, Matrix.diagonal_apply]
          by_cases heq : i₁ = i₂
          · subst heq; simp [h1]
          · have hne : (⟨i₁.val, h1⟩ : Fin k) ≠ ⟨i₂.val, h2⟩ := fun h =>
              heq (Fin.ext (congrArg (fun x : Fin k => x.val) h))
            simp [heq, hne]
        · have hne : i₁ ≠ i₂ := fun h => h2 (h ▸ h1)
          rw [ite_eq_right hne]
          exact Finset.sum_eq_zero fun j _ => by simp [B', h2]
      · have h0 : (∑ j : Fin n, A' i₁ j * B' j i₂) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [A', h1]
        rw [h0]
        split_ifs <;> simp
  · rintro ⟨A', B', hEA', hA'F, hFB', hB'E, hA'B'⟩
    let A : Matrix (Fin k) (Fin m) R :=
      Matrix.of fun i j => A' (Fin.castLE hk i) (Fin.castLE hm j)
    let B : Matrix (Fin m) (Fin k) R :=
      Matrix.of fun j i => B' (Fin.castLE hm j) (Fin.castLE hk i)
    refine ⟨A, B, ?_, ?_, ?_⟩
    · intro i j
      constructor
      · have h := congrFun (congrFun hEA' (Fin.castLE hk i)) (Fin.castLE hm j)
        rw [diagBlock, Matrix.diagonal_mul] at h
        simpa [A, i.isLt] using h
      · have h := congrFun (congrFun hA'F (Fin.castLE hk i)) (Fin.castLE hm j)
        rw [diagBlock, Matrix.mul_diagonal] at h
        simpa [A, j.isLt] using h
    · intro j i
      constructor
      · have h := congrFun (congrFun hFB' (Fin.castLE hm j)) (Fin.castLE hk i)
        rw [diagBlock, Matrix.diagonal_mul] at h
        simpa [B, j.isLt] using h
      · have h := congrFun (congrFun hB'E (Fin.castLE hm j)) (Fin.castLE hk i)
        rw [diagBlock, Matrix.mul_diagonal] at h
        simpa [B, i.isLt] using h
    · ext i₁ i₂
      have h := congrFun (congrFun hA'B' (Fin.castLE hk i₁)) (Fin.castLE hk i₂)
      rw [Matrix.mul_apply] at h
      have hterm : ∀ j : Fin n, A' (Fin.castLE hk i₁) j * B' j (Fin.castLE hk i₂) =
          if hj : j.val < m then A i₁ ⟨j.val, hj⟩ * B ⟨j.val, hj⟩ i₂ else 0 := fun j => by
        by_cases hj : j.val < m
        · simp [A, B, hj, Fin.castLE]
        · rw [dite_eq_right hj]
          have h0 := congrFun (congrFun hA'F (Fin.castLE hk i₁)) j
          rw [diagBlock, Matrix.mul_diagonal, ite_eq_right hj, mul_zero] at h0
          rw [← h0, zero_mul]
      simp_rw [hterm] at h
      rw [sum_fin_dite hm (fun j : Fin m => A i₁ j * B j i₂)] at h
      rw [Matrix.mul_apply, h, diagBlock, Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases heq : i₁ = i₂
      · subst heq; simp [i₁.isLt]
      · have hne : Fin.castLE hk i₁ ≠ Fin.castLE hk i₂ := fun h => heq (Fin.castLE_injective hk h)
        simp [heq, hne]

/-- Comparability for arbitrary finite direct sums of idempotents. -/
theorem copiesEmbeds_total (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (k m : ℕ) {e f : R}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    CopiesEmbeds k e m f ∨ CopiesEmbeds m f k e := by
  let n := max k m + 1
  have hn : 0 < n := Nat.succ_pos _
  have hk : k ≤ n := le_trans (le_max_left k m) (Nat.le_succ _)
  have hm : m ≤ n := le_trans (le_max_right k m) (Nat.le_succ _)
  rcases comparable (matrix_isSimpleRing hsim hn) (matrix_isVonNeumannRegular hreg hn)
      (matrix_injective hinj hn) (isIdempotentElem_diagBlock n k he)
      (isIdempotentElem_diagBlock n m hf) with h | h
  · exact Or.inl ((copiesEmbeds_iff_embeds_diagBlock hk hm).mpr h)
  · exact Or.inr ((copiesEmbeds_iff_embeds_diagBlock hm hk).mpr h)

/-- Stable finiteness of `R` in `CopiesEmbeds` form: `k • R ≲ m • R` implies `k ≤ m`. -/
theorem le_of_copiesEmbeds_one (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    {k m : ℕ} (h : CopiesEmbeds k (1 : R) m 1) : k ≤ m := by
  by_contra hgt
  push Not at hgt
  have h1 : CopiesEmbeds (m + 1) (1 : R) m 1 :=
    (CopiesEmbeds.of_le_same hgt IsIdempotentElem.one).trans h
  have h2 : CopiesEmbeds m (1 : R) (m + 1) 1 :=
    CopiesEmbeds.of_le_same (Nat.le_succ m) IsIdempotentElem.one
  have hn : 0 < m + 1 := Nat.succ_pos m
  have hdfM := matrix_isDedekindFinite hreg hinj hdf hn
  have hEmb1 : Embeds (diagBlock (m + 1) (m + 1) (1 : R)) (diagBlock (m + 1) m 1) :=
    (copiesEmbeds_iff_embeds_diagBlock le_rfl (Nat.le_succ m)).mp h1
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) R := diagBlock (m + 1) m 1
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) R := diagBlock (m + 1) (m + 1) 1
  have hQ1 : Q = 1 := by
    ext i j
    simp [Q, diagBlock, Matrix.diagonal_apply, Matrix.one_apply, Nat.lt_succ_iff.mp i.isLt]
  have hP : IsIdempotentElem P := isIdempotentElem_diagBlock (m + 1) m IsIdempotentElem.one
  have hPQ : P * Q = P := by rw [hQ1, mul_one]
  have hQP : Q * P = P := by rw [hQ1, one_mul]
  have hba : P * P = Q :=
    mul_eq_of_embeds_of_embeds hdfM hP hP.eq hPQ hQP hP.eq hP.eq hEmb1
  rw [hP.eq, hQ1] at hba
  have hlast := congrFun (congrFun hba (Fin.last m)) (Fin.last m)
  simp only [P, diagBlock, Matrix.diagonal_apply_eq, Fin.val_last, lt_self_iff_false,
    ↓reduceIte, Matrix.one_apply_eq] at hlast
  exact zero_ne_one hlast

/-- In a simple ring, any nonzero idempotent generates `R` in finitely many copies:
`R ≲ n • (R e)` for some `n > 0`. -/
theorem exists_copiesEmbeds_one_of_ne_zero (hsim : IsSimpleRing R) {e : R}
    (he : IsIdempotentElem e) (he0 : e ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ CopiesEmbeds 1 (1 : R) n e := by
  obtain ⟨n, s, t, hsum⟩ := SimpleRing.exists_sum_mul_mul_eq_one he0
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
    subst hn0
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  refine ⟨n, hn, Matrix.of fun _ j => s j * e, Matrix.of fun j _ => e * t j, ?_, ?_, ?_⟩
  · intro _ j; simp only [Matrix.of_apply]; exact ⟨one_mul _, by rw [mul_assoc, he.eq]⟩
  · intro j _; simp only [Matrix.of_apply]; exact ⟨by rw [← mul_assoc, he.eq], mul_one _⟩
  · ext i₁ i₂
    have h1 : i₁ = 0 := Subsingleton.elim _ _
    have h2 : i₂ = 0 := Subsingleton.elim _ _
    subst h1; subst h2
    rw [Matrix.mul_apply, Matrix.diagonal_apply_eq]
    simp only [Matrix.of_apply]
    calc ∑ j : Fin n, s j * e * (e * t j)
        = ∑ j : Fin n, s j * e * t j := Finset.sum_congr rfl fun j _ => by
            rw [← mul_assoc, mul_assoc (s j), he.eq]
      _ = 1 := hsum

private theorem copiesEmbeds_map_single_zero {M : ℕ} (hM : 0 < M) {k m : ℕ} {e f : R}
    (h : CopiesEmbeds k e m f) :
    CopiesEmbeds k (Matrix.single (⟨0, hM⟩ : Fin M) ⟨0, hM⟩ e : Matrix (Fin M) (Fin M) R)
      m (Matrix.single ⟨0, hM⟩ ⟨0, hM⟩ f) := by
  obtain ⟨A, B, hA, hB, hAB⟩ := h
  refine ⟨Matrix.of fun i j => Matrix.single ⟨0, hM⟩ ⟨0, hM⟩ (A i j),
    Matrix.of fun j i => Matrix.single ⟨0, hM⟩ ⟨0, hM⟩ (B j i), ?_, ?_, ?_⟩
  · intro i j
    simp only [Matrix.of_apply, single_mul_single_eq, (hA i j).1, (hA i j).2, and_self]
  · intro j i
    simp only [Matrix.of_apply, single_mul_single_eq, (hB j i).1, (hB j i).2, and_self]
  · refine Matrix.ext fun i₁ i₂ => ?_
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    simp only [Matrix.of_apply]
    have hsum : (∑ j : Fin m, (Matrix.single (⟨0, hM⟩ : Fin M) ⟨0, hM⟩ (A i₁ j) :
          Matrix (Fin M) (Fin M) R) * Matrix.single ⟨0, hM⟩ ⟨0, hM⟩ (B j i₂)) =
        Matrix.single ⟨0, hM⟩ ⟨0, hM⟩ ((A * B) i₁ i₂) := by
      rw [Matrix.mul_apply]
      simp_rw [single_mul_single_eq]
      refine Matrix.ext fun a b => ?_
      rw [Matrix.sum_apply]
      by_cases h0 : (⟨0, hM⟩ : Fin M) = a ∧ (⟨0, hM⟩ : Fin M) = b
      · obtain ⟨rfl, rfl⟩ := h0
        simp
      · rw [Matrix.single_apply_of_ne _ _ _ _ _ h0]
        exact Finset.sum_eq_zero fun j _ => Matrix.single_apply_of_ne _ _ _ _ _ h0
    rw [hsum, hAB, Matrix.diagonal_apply]
    split_ifs <;> simp

private theorem copiesEmbeds_single_zero_one {M : ℕ} (hM : 0 < M) :
    CopiesEmbeds M (Matrix.single (⟨0, hM⟩ : Fin M) ⟨0, hM⟩ (1 : R) : Matrix (Fin M) (Fin M) R)
      1 (1 : Matrix (Fin M) (Fin M) R) := by
  refine ⟨Matrix.of fun i _ => Matrix.single ⟨0, hM⟩ i 1,
    Matrix.of fun _ i => Matrix.single i ⟨0, hM⟩ 1, ?_, ?_, ?_⟩
  · intro i _
    simp
  · intro _ i
    simp
  · refine Matrix.ext fun i₁ i₂ => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagonal_apply]
    simp only [Matrix.of_apply]
    by_cases h : i₁ = i₂
    · subst h; rw [ite_eq_left rfl, single_mul_single_eq, mul_one]
    · rw [ite_eq_right h, single_mul_single_eq_zero h]

private theorem copiesEmbeds_one_single_zero {M : ℕ} (hM : 0 < M) :
    CopiesEmbeds 1 (1 : Matrix (Fin M) (Fin M) R)
      M (Matrix.single (⟨0, hM⟩ : Fin M) ⟨0, hM⟩ (1 : R) : Matrix (Fin M) (Fin M) R) := by
  refine ⟨Matrix.of fun _ i => Matrix.single i ⟨0, hM⟩ 1,
    Matrix.of fun i _ => Matrix.single ⟨0, hM⟩ i 1, ?_, ?_, ?_⟩
  · intro _ i
    simp
  · intro i _
    simp
  · refine Matrix.ext fun i₁ i₂ => ?_
    have h1 : i₁ = 0 := Subsingleton.elim _ _
    have h2 : i₂ = 0 := Subsingleton.elim _ _
    subst h1; subst h2
    rw [Matrix.mul_apply, Matrix.diagonal_apply_eq]
    simp only [Matrix.of_apply, single_mul_single_eq, mul_one]
    refine Matrix.ext fun a b => ?_
    rw [Matrix.sum_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    · intro i _ hia
      exact Matrix.single_apply_of_row_ne hia _ _ _
    · simp

/-! ## Section 3: The faithful normalized rank function (Goodearl, Thm. 16.14 & Cor. 16.15) -/

/-- The upper-bound set `{ m / k | 0 < k ∧ k • (R e) ≲ m • R }` defining the rank of an idempotent
`e`. -/
def rankSet (e : R) : Set ℝ :=
  { q : ℝ | ∃ k m : ℕ, 0 < k ∧ CopiesEmbeds k e m 1 ∧ q = (m : ℝ) / k }

/-- The rank of an idempotent `e`: `inf { m / k | 0 < k ∧ k • (R e) ≲ m • R }`. -/
noncomputable def rankIdem (e : R) : ℝ := sInf (rankSet e)

private theorem rankSet_nonempty {e : R} (he : IsIdempotentElem e) : (rankSet e).Nonempty := by
  refine ⟨1, 1, 1, Nat.one_pos, ?_, by norm_num⟩
  exact CopiesEmbeds.one_iff_embeds.mpr ⟨e, e, he.eq, mul_one e, one_mul e, he.eq, he.eq⟩

private theorem rankSet_bddBelow (e : R) : BddBelow (rankSet e) :=
  ⟨0, by rintro _ ⟨k, m, _, _, rfl⟩; positivity⟩

theorem rankIdem_nonneg (e : R) : 0 ≤ rankIdem e := by
  by_cases hne : (rankSet e).Nonempty
  · exact le_csInf hne (by rintro _ ⟨k, m, _, _, rfl⟩; positivity)
  · rw [rankIdem, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private theorem rankIdem_le_of_copiesEmbeds {e : R} {k m : ℕ} (hk : 0 < k)
    (h : CopiesEmbeds k e m 1) : rankIdem e ≤ (m : ℝ) / k :=
  csInf_le (rankSet_bddBelow e) ⟨k, m, hk, h, rfl⟩

private theorem rankIdem_le_one {e : R} (he : IsIdempotentElem e) : rankIdem e ≤ 1 := by
  have h := rankIdem_le_of_copiesEmbeds (e := e) (k := 1) (m := 1) Nat.one_pos
    (CopiesEmbeds.one_iff_embeds.mpr ⟨e, e, he.eq, mul_one e, one_mul e, he.eq, he.eq⟩)
  simpa using h

private theorem le_rankIdem_of_copiesEmbeds (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    {e : R} (he : IsIdempotentElem e) {k m : ℕ} (hk : 0 < k)
    (h : CopiesEmbeds m 1 k e) : (m : ℝ) / k ≤ rankIdem e := by
  refine le_csInf (rankSet_nonempty he) ?_
  rintro _ ⟨k', m', hk', h', rfl⟩
  have h1 : CopiesEmbeds (k' * m) 1 (k' * k) e := h.mul_nat k'
  have h2 : CopiesEmbeds (k * k') e (k * m') 1 := h'.mul_nat k
  rw [Nat.mul_comm k' k] at h1
  have hle : k' * m ≤ k * m' := le_of_copiesEmbeds_one hsim hreg hinj hdf (h1.trans h2)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk'pos : (0 : ℝ) < k' := by exact_mod_cast hk'
  rw [div_le_div_iff₀ hkpos hk'pos]
  have hle' : (k' : ℝ) * m ≤ (k : ℝ) * m' := by exact_mod_cast hle
  linarith

private theorem exists_approx_rankIdem (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    {e : R} (he : IsIdempotentElem e) {k : ℕ} (hk : 0 < k) :
    ∃ m : ℕ, CopiesEmbeds k e m 1 ∧ CopiesEmbeds (m - 1) 1 k e ∧
      ((m : ℝ) - 1) / k ≤ rankIdem e ∧ rankIdem e ≤ (m : ℝ) / k := by
  classical
  have hex : ∃ m : ℕ, CopiesEmbeds k e m 1 := by
    refine ⟨k, ?_⟩
    have h1 : CopiesEmbeds 1 e 1 1 :=
      CopiesEmbeds.one_iff_embeds.mpr ⟨e, e, he.eq, mul_one e, one_mul e, he.eq, he.eq⟩
    simpa using h1.mul_nat k
  let m := Nat.find hex
  have hm : CopiesEmbeds k e m 1 := Nat.find_spec hex
  have hle_rank : rankIdem e ≤ (m : ℝ) / k := rankIdem_le_of_copiesEmbeds hk hm
  by_cases hm0 : m = 0
  · refine ⟨0, hm0 ▸ hm, CopiesEmbeds.zero_left 1 k e, ?_, by simpa [hm0] using hle_rank⟩
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have : ((0 : ℝ) - 1) / k ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg <;> linarith
    simpa using this.trans (rankIdem_nonneg e)
  · have hlt : m - 1 < m := Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos
    have hnot : ¬ CopiesEmbeds k e (m - 1) 1 := Nat.find_min hex hlt
    have hrev : CopiesEmbeds (m - 1) 1 k e :=
      (copiesEmbeds_total hsim hreg hinj k (m - 1) he IsIdempotentElem.one).resolve_left hnot
    have hge : ((m - 1 : ℕ) : ℝ) / k ≤ rankIdem e :=
      le_rankIdem_of_copiesEmbeds hsim hreg hinj hdf he hk hrev
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm0), Nat.cast_one]
    rw [hcast] at hge
    exact ⟨m, hm, hrev, hge, hle_rank⟩

theorem rankIdem_one (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R) :
    rankIdem (1 : R) = 1 :=
  le_antisymm (rankIdem_le_one IsIdempotentElem.one) (by
    simpa using le_rankIdem_of_copiesEmbeds hsim hreg hinj hdf IsIdempotentElem.one Nat.one_pos
      (CopiesEmbeds.refl 1 IsIdempotentElem.one))

private theorem rankIdem_zero : rankIdem (0 : R) = 0 :=
  le_antisymm (by
    simpa using rankIdem_le_of_copiesEmbeds (e := (0 : R)) (k := 1) (m := 0) Nat.one_pos
      (CopiesEmbeds.zero_elem 1 0 1)) (rankIdem_nonneg 0)

private theorem rankIdem_pos_of_ne_zero (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) : 0 < rankIdem e := by
  obtain ⟨n, hn, h⟩ := exists_copiesEmbeds_one_of_ne_zero hsim he he0
  have hle := le_rankIdem_of_copiesEmbeds hsim hreg hinj hdf he hn h
  have hpos : (0 : ℝ) < (1 : ℝ) / n := by positivity
  exact hpos.trans_le (by simpa using hle)

theorem rankIdem_le_of_embeds {e f : R} (hf : IsIdempotentElem f) (h : Embeds e f) :
    rankIdem e ≤ rankIdem f := by
  refine le_csInf (rankSet_nonempty hf) ?_
  rintro _ ⟨k, m, hk, hkm, rfl⟩
  have hef : CopiesEmbeds k e k f := by
    simpa using (CopiesEmbeds.one_iff_embeds.mpr h).mul_nat k
  exact rankIdem_le_of_copiesEmbeds hk (hef.trans hkm)

theorem rankIdem_add_of_orthogonal (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    {e₁ e₂ : R} (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (h12 : e₁ * e₂ = 0) (h21 : e₂ * e₁ = 0) :
    rankIdem (e₁ + e₂) = rankIdem e₁ + rankIdem e₂ := by
  have he12 : IsIdempotentElem (e₁ + e₂) :=
    he₁.add he₂ (by rw [h12, h21, add_zero])
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
    have hkpos : 0 < k + 1 := Nat.succ_pos k
    obtain ⟨m₁, hm₁, -, hge₁, -⟩ := exists_approx_rankIdem hsim hreg hinj hdf he₁ hkpos
    obtain ⟨m₂, hm₂, -, hge₂, -⟩ := exists_approx_rankIdem hsim hreg hinj hdf he₂ hkpos
    have hsum : CopiesEmbeds (k + 1) (e₁ + e₂) (m₁ + m₂) 1 :=
      CopiesEmbeds.add_left_orth h12 h21 hm₁ hm₂
    have hle := rankIdem_le_of_copiesEmbeds hkpos hsum
    have hk' : (1 : ℝ) / (k + 1 : ℕ) < ε / 2 := by simpa using hk
    have h1 : (m₁ : ℝ) / (k + 1 : ℕ) ≤ rankIdem e₁ + 1 / (k + 1 : ℕ) := by
      have : ((m₁ : ℝ) - 1) / (k + 1 : ℕ) = (m₁ : ℝ) / (k + 1 : ℕ) - 1 / (k + 1 : ℕ) := by ring
      linarith
    have h2 : (m₂ : ℝ) / (k + 1 : ℕ) ≤ rankIdem e₂ + 1 / (k + 1 : ℕ) := by
      have : ((m₂ : ℝ) - 1) / (k + 1 : ℕ) = (m₂ : ℝ) / (k + 1 : ℕ) - 1 / (k + 1 : ℕ) := by ring
      linarith
    have h3 : ((m₁ + m₂ : ℕ) : ℝ) / (k + 1 : ℕ) =
        (m₁ : ℝ) / (k + 1 : ℕ) + (m₂ : ℝ) / (k + 1 : ℕ) := by
      push_cast; ring
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
    have hkpos : 0 < k + 1 := Nat.succ_pos k
    obtain ⟨m₁, -, hrev₁, -, hle₁⟩ := exists_approx_rankIdem hsim hreg hinj hdf he₁ hkpos
    obtain ⟨m₂, -, hrev₂, -, hle₂⟩ := exists_approx_rankIdem hsim hreg hinj hdf he₂ hkpos
    have hsum : CopiesEmbeds ((m₁ - 1) + (m₂ - 1)) 1 (k + 1) (e₁ + e₂) :=
      CopiesEmbeds.add_right_orth h12 h21 hrev₁ hrev₂
    have hge := le_rankIdem_of_copiesEmbeds hsim hreg hinj hdf he12 hkpos hsum
    have hk' : (1 : ℝ) / (k + 1 : ℕ) < ε / 2 := by simpa using hk
    have h1 : (m₁ : ℝ) - 1 ≤ ((m₁ - 1 : ℕ) : ℝ) := by
      cases m₁ with
      | zero => norm_num
      | succ n => simp
    have h2 : (m₂ : ℝ) - 1 ≤ ((m₂ - 1 : ℕ) : ℝ) := by
      cases m₂ with
      | zero => norm_num
      | succ n => simp
    have hkreal : (0 : ℝ) < (k + 1 : ℕ) := by exact_mod_cast hkpos
    have h3 : ((m₁ : ℝ) - 1 + ((m₂ : ℝ) - 1)) / (k + 1 : ℕ) ≤
        (((m₁ - 1) + (m₂ - 1) : ℕ) : ℝ) / (k + 1 : ℕ) := by
      apply div_le_div_of_nonneg_right _ hkreal.le
      push_cast; linarith
    have h4 : ((m₁ : ℝ) - 1 + ((m₂ : ℝ) - 1)) / (k + 1 : ℕ) =
        (m₁ : ℝ) / (k + 1 : ℕ) + (m₂ : ℝ) / (k + 1 : ℕ) - 2 * (1 / (k + 1 : ℕ)) := by ring
    linarith

private theorem embeds_of_rankIdem_le (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hle : rankIdem e ≤ rankIdem f) : Embeds e f := by
  rcases comparable hsim hreg hinj he hf with h | ⟨a, b, hfa, hae, heb, hbf, hab⟩
  · exact h
  · let g := b * a
    have hg : IsIdempotentElem g := by
      change b * a * (b * a) = b * a
      rw [show b * a * (b * a) = b * (a * b) * a by noncomm_ring, hab, hbf]
    have heg : e * g = g := by dsimp [g]; rw [← mul_assoc, heb]
    have hge : g * e = g := by dsimp [g]; rw [mul_assoc, hae]
    have hfg : Embeds f g := ⟨a, b, hfa, by dsimp [g]; rw [← mul_assoc, hab, hfa],
      by dsimp [g]; rw [mul_assoc, hab, hbf], hbf, hab⟩
    have hgf : Embeds g f := ⟨b, a, by dsimp [g]; rw [mul_assoc, hab, hbf], hbf, hfa,
      by dsimp [g]; rw [← mul_assoc, hab, hfa], rfl⟩
    have hrg : rankIdem g = rankIdem f :=
      le_antisymm (rankIdem_le_of_embeds hf hgf) (rankIdem_le_of_embeds hg hfg)
    have hsub : IsIdempotentElem (e - g) := IsIdempotentElem.sub hg he hge heg
    have hadd := rankIdem_add_of_orthogonal hsim hreg hinj hdf hg hsub
      (by rw [mul_sub, hge, hg.eq, sub_self]) (by rw [sub_mul, heg, hg.eq, sub_self])
    rw [add_sub_cancel, hrg] at hadd
    have h0 : rankIdem (e - g) = 0 := le_antisymm (by linarith) (rankIdem_nonneg _)
    have heg0 : e - g = 0 := by
      by_contra hne
      exact (rankIdem_pos_of_ne_zero hsim hreg hinj hdf hsub hne).ne' h0
    have hba : b * a = e := (sub_eq_zero.mp heg0).symm
    exact ⟨b, a, heb, hbf, hfa, hae, hba⟩

theorem embeds_of_mul_eq_left {e f : R} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hef : e * f = e) : Embeds e f :=
  ⟨e, f * e, he.eq, hef, by rw [← mul_assoc, hf.eq], by rw [mul_assoc, he.eq],
    by rw [← mul_assoc, hef, he.eq]⟩

theorem embeds_of_mul_eq_right {e f : R} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hfe : f * e = e) : Embeds e f :=
  ⟨e * f, e, by rw [← mul_assoc, he.eq], by rw [mul_assoc, hf.eq], hfe, he.eq,
    by rw [mul_assoc, hfe, he.eq]⟩

theorem rankIdem_eq_of_vnr_left {x y₁ y₂ : R}
    (h₁ : x = x * y₁ * x) (h₂ : x = x * y₂ * x) :
    rankIdem (y₁ * x) = rankIdem (y₂ * x) := by
  have he₁ : IsIdempotentElem (y₁ * x) := by
    change y₁ * x * (y₁ * x) = y₁ * x
    rw [mul_assoc, ← mul_assoc x y₁ x, ← h₁]
  have he₂ : IsIdempotentElem (y₂ * x) := by
    change y₂ * x * (y₂ * x) = y₂ * x
    rw [mul_assoc, ← mul_assoc x y₂ x, ← h₂]
  refine le_antisymm
    (rankIdem_le_of_embeds he₂ (embeds_of_mul_eq_left he₁ he₂ ?_))
    (rankIdem_le_of_embeds he₁ (embeds_of_mul_eq_left he₂ he₁ ?_))
  · rw [mul_assoc, ← mul_assoc x y₂ x, ← h₂]
  · rw [mul_assoc, ← mul_assoc x y₁ x, ← h₁]

theorem rankIdem_left_eq_right {x y : R} (hy : x = x * y * x) :
    rankIdem (y * x) = rankIdem (x * y) := by
  have he : IsIdempotentElem (y * x) := by
    change y * x * (y * x) = y * x
    rw [mul_assoc, ← mul_assoc x y x, ← hy]
  have hf : IsIdempotentElem (x * y) := by
    change x * y * (x * y) = x * y
    rw [← mul_assoc, ← hy]
  have h1 : y * x * (y * x * y) = y * x * y := by
    calc y * x * (y * x * y) = y * (x * y * x) * y := by noncomm_ring
      _ = y * x * y := by rw [← hy]
  have h2 : y * x * y * (x * y) = y * x * y := by
    calc y * x * y * (x * y) = y * (x * y * x) * y := by noncomm_ring
      _ = y * x * y := by rw [← hy]
  have h3 : x * y * x = x := hy.symm
  have h4 : x * (y * x) = x := by rw [← mul_assoc, ← hy]
  have h5 : y * x * y * x = y * x := by
    calc y * x * y * x = y * (x * y * x) := by noncomm_ring
      _ = y * x := by rw [← hy]
  have h6 : x * (y * x * y) = x * y := by
    calc x * (y * x * y) = (x * y * x) * y := by noncomm_ring
      _ = x * y := by rw [← hy]
  exact le_antisymm
    (rankIdem_le_of_embeds hf ⟨y * x * y, x, h1, h2, h3, h4, h5⟩)
    (rankIdem_le_of_embeds he ⟨x, y * x * y, h3, h4, h1, h2, h6⟩)

/-- **Goodearl, Thm. 16.14**: Every simple, von Neumann regular, left self-injective,
Dedekind-finite ring admits a canonical normalized faithful rank function. -/
noncomputable def rankFunction (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R) : PseudoRankFunction R :=
  PseudoRankFunction.ofRegular hreg (fun x => rankIdem ((hreg x).choose * x))
    (fun _ => rankIdem_nonneg _)
    (by
      have h1 := (hreg (1 : R)).choose_spec
      rw [rankIdem_eq_of_vnr_left h1 (by simp : (1 : R) = 1 * 1 * 1), mul_one]
      exact rankIdem_one hsim hreg hinj hdf)
    (fun x y => by
      let u := (hreg x).choose
      have hu : x = x * u * x := (hreg x).choose_spec
      let w := (hreg (x * y)).choose
      have hw : x * y = (x * y) * w * (x * y) := (hreg (x * y)).choose_spec
      rw [rankIdem_left_eq_right hw, rankIdem_left_eq_right hu]
      have hfx : IsIdempotentElem (x * u) := by
        change x * u * (x * u) = x * u; rw [← mul_assoc, ← hu]
      have hfxy : IsIdempotentElem (x * y * w) := by
        change x * y * w * (x * y * w) = x * y * w; rw [← mul_assoc, ← hw]
      refine rankIdem_le_of_embeds hfx (embeds_of_mul_eq_right hfxy hfx ?_)
      calc x * u * (x * y * w) = (x * u * x) * y * w := by noncomm_ring
        _ = x * y * w := by rw [← hu])
    (fun x y => by
      let v := (hreg y).choose
      have hv : y = y * v * y := (hreg y).choose_spec
      let w := (hreg (x * y)).choose
      have hw : x * y = (x * y) * w * (x * y) := (hreg (x * y)).choose_spec
      have hey : IsIdempotentElem (v * y) := by
        change v * y * (v * y) = v * y; rw [mul_assoc, ← mul_assoc y v y, ← hv]
      have hexy : IsIdempotentElem (w * (x * y)) := by
        change w * (x * y) * (w * (x * y)) = w * (x * y)
        rw [mul_assoc, ← mul_assoc (x * y) w (x * y), ← hw]
      refine rankIdem_le_of_embeds hey (embeds_of_mul_eq_left hexy hey ?_)
      calc w * (x * y) * (v * y) = w * x * (y * v * y) := by noncomm_ring
        _ = w * (x * y) := by rw [← hv, mul_assoc])
    (fun {e f} he hf hef hfe => by
      have hsum : IsIdempotentElem (e + f) := he.add hf (by rw [hef, hfe, add_zero])
      have h1 : rankIdem ((hreg e).choose * e) = rankIdem e := by
        rw [rankIdem_eq_of_vnr_left (hreg e).choose_spec (by rw [he.eq, he.eq]), he.eq]
      have h2 : rankIdem ((hreg f).choose * f) = rankIdem f := by
        rw [rankIdem_eq_of_vnr_left (hreg f).choose_spec (by rw [hf.eq, hf.eq]), hf.eq]
      have h3 : rankIdem ((hreg (e + f)).choose * (e + f)) = rankIdem (e + f) := by
        rw [rankIdem_eq_of_vnr_left (hreg (e + f)).choose_spec (by rw [hsum.eq, hsum.eq]), hsum.eq]
      rw [h1, h2, h3]
      exact rankIdem_add_of_orthogonal hsim hreg hinj hdf he hf hef hfe)

private theorem rankFunction_apply_idem (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    {e : R} (he : IsIdempotentElem e) :
    rankFunction hsim hreg hinj hdf e = rankIdem e := by
  change rankIdem ((hreg e).choose * e) = rankIdem e
  rw [rankIdem_eq_of_vnr_left (hreg e).choose_spec (by rw [he.eq, he.eq]), he.eq]

/-- **Goodearl, Thm. 16.14**: `rankFunction` is faithful (a genuine rank function). -/
theorem rankFunction_isRankFunction (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R) :
    (rankFunction hsim hreg hinj hdf).IsRankFunction := by
  intro x hx
  let y := (hreg x).choose
  have hy : x = x * y * x := (hreg x).choose_spec
  have he : IsIdempotentElem (y * x) := by
    change y * x * (y * x) = y * x
    rw [mul_assoc, ← mul_assoc x y x, ← hy]
  have he0 : y * x = 0 := by
    by_contra hne
    have hpos := rankIdem_pos_of_ne_zero hsim hreg hinj hdf he hne
    exact hpos.ne' hx
  rw [hy, mul_assoc, he0, mul_zero]

/-- **Goodearl, Cor. 16.15 (embedding)**: `R e ≲ R f ↔ N(e) ≤ N(f)` for idempotents `e, f`. -/
theorem embeds_iff_rank_le (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    Embeds e f ↔ rankFunction hsim hreg hinj hdf e ≤ rankFunction hsim hreg hinj hdf f := by
  rw [rankFunction_apply_idem hsim hreg hinj hdf he, rankFunction_apply_idem hsim hreg hinj hdf hf]
  exact ⟨rankIdem_le_of_embeds hf, embeds_of_rankIdem_le hsim hreg hinj hdf he hf⟩

/-- **Goodearl, Cor. 16.15 (isomorphism)**: `R e ≅ R f ↔ N(e) = N(f)` for idempotents `e, f`. -/
theorem iso_iff_rank_eq (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    (∃ a b : R, e * a = a ∧ a * f = a ∧ f * b = b ∧ b * e = b ∧ a * b = e ∧ b * a = f) ↔
      rankFunction hsim hreg hinj hdf e = rankFunction hsim hreg hinj hdf f := by
  constructor
  · rintro ⟨a, b, hea, haf, hfb, hbe, hab, hba⟩
    exact le_antisymm
      ((embeds_iff_rank_le hsim hreg hinj hdf he hf).mp ⟨a, b, hea, haf, hfb, hbe, hab⟩)
      ((embeds_iff_rank_le hsim hreg hinj hdf hf he).mp ⟨b, a, hfb, hbe, hea, haf, hba⟩)
  · intro heq
    obtain ⟨a, b, hea, haf, hfb, hbe, hab⟩ :=
      (embeds_iff_rank_le hsim hreg hinj hdf he hf).mpr heq.le
    have hfe : Embeds f e := (embeds_iff_rank_le hsim hreg hinj hdf hf he).mpr heq.ge
    exact ⟨a, b, hea, haf, hfb, hbe, hab,
      mul_eq_of_embeds_of_embeds hdf he hea haf hfb hbe hab hfe⟩

private theorem rank_sum_orthogonal (N : PseudoRankFunction R) {ι : Type*} (s : Finset ι)
    (e : ι → R) (he : ∀ i ∈ s, IsIdempotentElem (e i))
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → e i * e j = 0) :
    IsIdempotentElem (∑ i ∈ s, e i) ∧ N (∑ i ∈ s, e i) = ∑ i ∈ s, N (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsIdempotentElem.zero]
  | insert i s hi ih =>
    have hmem {j : ι} : j ∈ s → j ∈ insert i s := fun hj => Finset.mem_insert_of_mem hj
    have himem : i ∈ insert i s := Finset.mem_insert_self i s
    obtain ⟨hs, hsum⟩ := ih (fun j hj => he j (hmem hj))
      (fun j hj k hk hjk => ho j (hmem hj) k (hmem hk) hjk)
    have h₁ : e i * (∑ j ∈ s, e j) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => ho i himem j (hmem hj) fun h => hi (h ▸ hj)
    have h₂ : (∑ j ∈ s, e j) * e i = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun j hj => ho j (hmem hj) i himem fun h => hi (h ▸ hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨(he i himem).add hs (by rw [h₁, h₂, add_zero]),
      by rw [N.add_of_orthogonal (he i himem) hs h₁ h₂, hsum]⟩

private theorem rankFunction_matrix_single_zero (hsim : IsSimpleRing R)
    (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    {M : ℕ} (hM : 0 < M) {u : R} (hu : IsIdempotentElem u) :
    rankFunction (matrix_isSimpleRing hsim hM) (matrix_isVonNeumannRegular hreg hM)
      (matrix_injective hinj hM) (matrix_isDedekindFinite hreg hinj hdf hM)
      (Matrix.single (⟨0, hM⟩ : Fin M) ⟨0, hM⟩ u) =
      rankFunction hsim hreg hinj hdf u / M := by
  let S := Matrix (Fin M) (Fin M) R
  have hsimS := matrix_isSimpleRing hsim hM
  have hregS := matrix_isVonNeumannRegular hreg hM
  have hinjS := matrix_injective hinj hM
  have hdfS := matrix_isDedekindFinite hreg hinj hdf hM
  let U : S := Matrix.single ⟨0, hM⟩ ⟨0, hM⟩ u
  have hU : IsIdempotentElem U := isIdempotentElem_single hu
  rw [rankFunction_apply_idem hsimS hregS hinjS hdfS hU,
    rankFunction_apply_idem hsim hreg hinj hdf hu]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε * M by positivity)
    have hkpos : 0 < k + 1 := Nat.succ_pos k
    obtain ⟨m, hm, -, hge, -⟩ := exists_approx_rankIdem hsim hreg hinj hdf hu hkpos
    have h1 : CopiesEmbeds (k + 1) U m (Matrix.single ⟨0, hM⟩ ⟨0, hM⟩ (1 : R)) :=
      copiesEmbeds_map_single_zero hM hm
    have h2 : CopiesEmbeds (M * (k + 1)) U (M * m) (Matrix.single ⟨0, hM⟩ ⟨0, hM⟩ (1 : R)) :=
      h1.mul_nat M
    have h3 : CopiesEmbeds (m * M) (Matrix.single ⟨0, hM⟩ ⟨0, hM⟩ (1 : R)) m (1 : S) := by
      simpa [Nat.mul_one] using (copiesEmbeds_single_zero_one (R := R) hM).mul_nat m
    rw [Nat.mul_comm M m] at h2
    have h4 : CopiesEmbeds (M * (k + 1)) U m (1 : S) := h2.trans h3
    have hle := rankIdem_le_of_copiesEmbeds (Nat.mul_pos hM hkpos) h4
    have hk' : (1 : ℝ) / (k + 1 : ℕ) < ε * M := by simpa using hk
    have hdiv : (m : ℝ) / ((M * (k + 1) : ℕ) : ℝ) = ((m : ℝ) / (k + 1 : ℕ)) / M := by
      push_cast; field_simp
    have hge' : (m : ℝ) / (k + 1 : ℕ) ≤ rankIdem u + 1 / (k + 1 : ℕ) := by
      have : ((m : ℝ) - 1) / (k + 1 : ℕ) = (m : ℝ) / (k + 1 : ℕ) - 1 / (k + 1 : ℕ) := by ring
      linarith
    have hdiv2 : (rankIdem u + 1 / (k + 1 : ℕ)) / M ≤ rankIdem u / M + ε := by
      rw [add_div]
      have : (1 : ℝ) / (k + 1 : ℕ) / M < ε := (div_lt_iff₀ hMpos).mpr hk'
      linarith
    calc rankIdem U ≤ (m : ℝ) / ((M * (k + 1) : ℕ) : ℝ) := hle
      _ = ((m : ℝ) / (k + 1 : ℕ)) / M := hdiv
      _ ≤ (rankIdem u + 1 / (k + 1 : ℕ)) / M := div_le_div_of_nonneg_right hge' hMpos.le
      _ ≤ rankIdem u / M + ε := hdiv2
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε * M by positivity)
    have hkpos : 0 < k + 1 := Nat.succ_pos k
    obtain ⟨m, -, hrev, -, hle⟩ := exists_approx_rankIdem hsim hreg hinj hdf hu hkpos
    have h1 : CopiesEmbeds (m - 1) (Matrix.single ⟨0, hM⟩ ⟨0, hM⟩ (1 : R)) (k + 1) U :=
      copiesEmbeds_map_single_zero hM hrev
    have h2 : CopiesEmbeds (M * (m - 1)) (Matrix.single ⟨0, hM⟩ ⟨0, hM⟩ (1 : R)) (M * (k + 1)) U :=
      h1.mul_nat M
    have h3 : CopiesEmbeds (m - 1) (1 : S) ((m - 1) * M) (Matrix.single ⟨0, hM⟩ ⟨0, hM⟩ (1 : R)) := by
      simpa [Nat.mul_one] using (copiesEmbeds_one_single_zero (R := R) hM).mul_nat (m - 1)
    rw [Nat.mul_comm M (m - 1)] at h2
    have h4 : CopiesEmbeds (m - 1) (1 : S) (M * (k + 1)) U := h3.trans h2
    have hge := le_rankIdem_of_copiesEmbeds hsimS hregS hinjS hdfS hU (Nat.mul_pos hM hkpos) h4
    have hk' : (1 : ℝ) / (k + 1 : ℕ) < ε * M := by simpa using hk
    have hcast : (m : ℝ) - 1 ≤ ((m - 1 : ℕ) : ℝ) := by
      cases m with
      | zero => norm_num
      | succ n => simp
    have hkreal : (0 : ℝ) < (k + 1 : ℕ) := by exact_mod_cast hkpos
    have hstep1 : ((m : ℝ) - 1) / ((M * (k + 1) : ℕ) : ℝ) ≤
        ((m - 1 : ℕ) : ℝ) / ((M * (k + 1) : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hcast (by positivity)
    have hstep2 : ((m : ℝ) - 1) / ((M * (k + 1) : ℕ) : ℝ) =
        ((m : ℝ) / (k + 1 : ℕ) - 1 / (k + 1 : ℕ)) / M := by
      push_cast; field_simp
    have hstep3 : (rankIdem u - 1 / (k + 1 : ℕ)) / M ≤
        ((m : ℝ) / (k + 1 : ℕ) - 1 / (k + 1 : ℕ)) / M :=
      div_le_div_of_nonneg_right (by linarith) hMpos.le
    have hstep4 : (1 : ℝ) / (k + 1 : ℕ) / M < ε := (div_lt_iff₀ hMpos).mpr hk'
    rw [sub_div] at hstep3
    linarith

private theorem rankFunction_matrix_diagBlock (hsim : IsSimpleRing R)
    (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    {M k : ℕ} (hM : 0 < M) (hk : k ≤ M) {u : R} (hu : IsIdempotentElem u) :
    rankFunction (matrix_isSimpleRing hsim hM) (matrix_isVonNeumannRegular hreg hM)
      (matrix_injective hinj hM) (matrix_isDedekindFinite hreg hinj hdf hM)
      (diagBlock M k u) =
      (k : ℝ) / M * rankFunction hsim hreg hinj hdf u := by
  let S := Matrix (Fin M) (Fin M) R
  have hsimS := matrix_isSimpleRing hsim hM
  have hregS := matrix_isVonNeumannRegular hreg hM
  have hinjS := matrix_injective hinj hM
  have hdfS := matrix_isDedekindFinite hreg hinj hdf hM
  let NS := rankFunction hsimS hregS hinjS hdfS
  let s : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => i.val < k)
  have hsum_eq : diagBlock M k u = ∑ i ∈ s, (Matrix.single i i u : S) := by
    ext a b
    rw [Matrix.sum_apply, diagBlock, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      by_cases ha : a.val < k
      · have has : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
        rw [ite_eq_left rfl, ite_eq_left ha, Finset.sum_eq_single a]
        · simp
        · intro i _ hia; exact Matrix.single_apply_of_row_ne hia _ _ _
        · intro h; exact absurd has h
      · rw [ite_eq_left rfl, ite_eq_right ha]
        symm
        exact Finset.sum_eq_zero fun i hi => by
          have hne : i ≠ a := fun h => ha (h ▸ (Finset.mem_filter.mp hi).2)
          exact Matrix.single_apply_of_row_ne hne _ _ _
    · rw [ite_eq_right hab]
      symm
      exact Finset.sum_eq_zero fun i _ => Matrix.single_apply_of_ne _ _ _ _ _ fun h =>
        hab (h.1.symm.trans h.2)
  have horth := rank_sum_orthogonal NS s (fun i => (Matrix.single i i u : S))
    (fun i _ => isIdempotentElem_single hu)
    (fun i _ j _ hij => single_mul_single_eq_zero hij u u)
  have heach : ∀ i : Fin M, NS (Matrix.single i i u) =
      NS (Matrix.single (⟨0, hM⟩ : Fin M) ⟨0, hM⟩ u) := by
    intro i
    refine (iso_iff_rank_eq hsimS hregS hinjS hdfS (isIdempotentElem_single hu)
      (isIdempotentElem_single hu)).mp ?_
    refine ⟨Matrix.single i ⟨0, hM⟩ u, Matrix.single ⟨0, hM⟩ i u, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hu.eq]
  have hcard : s.card = k := by
    have hbij : s = Finset.univ.image (Fin.castLE hk) := by
      ext i
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_univ,
      Fintype.card_fin]
  change NS (diagBlock M k u) = _
  rw [hsum_eq, horth.2]
  simp_rw [heach, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [rankFunction_matrix_single_zero hsim hreg hinj hdf hM hu]
  ring

/-! ## Section 4: Countable additivity on essential closures of orthogonal families -/

private theorem exists_mul_mem_orthSpan_finset {e : ℕ → R} {E : R}
    (hess : IsEssentialIn (SelfInjOrth.orthSpan e) (Ideal.span {E}))
    {M : ℕ} (s : Finset (Fin M)) (v : Fin M → R) (hv0 : v ≠ 0)
    (hvE : ∀ j, v j ∈ Ideal.span {E}) :
    ∃ r : R, (fun j => r * v j) ≠ 0 ∧ ∀ j ∈ s, r * v j ∈ SelfInjOrth.orthSpan e := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simpa using hv0, fun _ h => absurd h (by simp)⟩
  | insert a s ha ih =>
    obtain ⟨r, hr0, hrs⟩ := ih
    by_cases hra : r * v a ∈ SelfInjOrth.orthSpan e
    · refine ⟨r, hr0, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact hra
      · exact hrs j hjs
    · have hrva0 : r * v a ≠ 0 := fun h => hra (h ▸ Submodule.zero_mem _)
      have hspan_le : (Ideal.span {r * v a} : Ideal R) ≤ Ideal.span {E} := by
        rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.mul_mem_left _ r (hvE a)
      have hspan_ne : (Ideal.span {r * v a} : Ideal R) ≠ ⊥ := by
        intro h
        have hmem : r * v a ∈ (⊥ : Ideal R) := h ▸ Ideal.mem_span_singleton_self _
        exact hrva0 (by simpa using hmem)
      have hinf := hess.2 _ hspan_le hspan_ne
      obtain ⟨z, ⟨hzO, hzS⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hzS
      have htz : t * (r * v a) = z := ht
      refine ⟨t * r, fun h => hz0 ?_, fun j hj => ?_⟩
      · have := congrFun h a
        rw [mul_assoc, htz] at this
        exact this
      · rcases Finset.mem_insert.mp hj with rfl | hjs
        · rw [mul_assoc, htz]; exact hzO
        · rw [mul_assoc]; exact Ideal.mul_mem_left _ t (hrs j hjs)

private theorem isEssentialIn_orthSpan_diagBlock {e : ℕ → R} {E : R}
    (hE : IsIdempotentElem E) (hess : IsEssentialIn (SelfInjOrth.orthSpan e) (Ideal.span {E}))
    (M q : ℕ) :
    IsEssentialIn (SelfInjOrth.orthSpan (fun n => diagBlock M q (e n)))
      (Ideal.span {diagBlock M q E}) := by
  let S := Matrix (Fin M) (Fin M) R
  let D : ℕ → S := fun n => diagBlock M q (e n)
  let DE : S := diagBlock M q E
  have hDE : IsIdempotentElem DE := isIdempotentElem_diagBlock M q hE
  refine ⟨?_, fun K hK hK0 => ?_⟩
  · rw [SelfInjOrth.orthSpan, Ideal.span_le]
    rintro _ ⟨n, rfl⟩
    change D n ∈ Ideal.span {DE}
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self hDE]
    have henE : e n * E = e n :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self hE).mp (hess.le (SelfInjOrth.self_mem_orthSpan n))
    dsimp only [D, DE, diagBlock]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; split_ifs <;> simp [henE]
  · obtain ⟨X, hXK, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
    have hXDE : X * DE = X := (TauCeti.mem_span_singleton_iff_mul_eq_self hDE).mp (hK hXK)
    have hXentry : ∀ i j : Fin M, (j.val < q → X i j * E = X i j) ∧ (¬ j.val < q → X i j = 0) := by
      intro i j
      have h := congrFun (congrFun hXDE i) j
      dsimp only [DE, diagBlock] at h
      rw [Matrix.mul_diagonal] at h
      constructor
      · intro hj; simpa [hj] using h
      · intro hj; simpa [hj] using h.symm
    have hex : ∃ i₀ j₀ : Fin M, X i₀ j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hX0 (Matrix.ext fun i j => h i j)
    obtain ⟨i₀, j₀, hne0⟩ := hex
    have hv0 : (fun j : Fin M => X i₀ j) ≠ 0 := fun h => hne0 (congrFun h j₀)
    have hvE : ∀ j : Fin M, X i₀ j ∈ Ideal.span {E} := by
      intro j
      by_cases hj : j.val < q
      · exact (TauCeti.mem_span_singleton_iff_mul_eq_self hE).mpr ((hXentry i₀ j).1 hj)
      · rw [(hXentry i₀ j).2 hj]; exact Submodule.zero_mem _
    obtain ⟨r, hr0, hrO⟩ := exists_mul_mem_orthSpan_finset hess Finset.univ (fun j => X i₀ j) hv0 hvE
    let Y : S := Matrix.single i₀ i₀ r * X
    have hYK : Y ∈ K := Ideal.mul_mem_left K _ hXK
    have hY0 : Y ≠ 0 := by
      intro hY
      apply hr0
      funext j
      have h := congrFun (congrFun hY i₀) j
      rw [Matrix.zero_apply] at h
      simpa [Y, Matrix.single_mul_apply_same] using h
    have hsingle_mem : ∀ (j : Fin M) (_ : j.val < q) (x : R), x ∈ SelfInjOrth.orthSpan e →
        (Matrix.single i₀ j x : S) ∈ SelfInjOrth.orthSpan D := by
      intro j hj x hx
      induction hx using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨n, rfl⟩ := hz
        have heq : (Matrix.single i₀ j (e n) : S) = Matrix.single i₀ j 1 * D n := by
          ext a b
          dsimp only [D, diagBlock]
          rw [Matrix.mul_diagonal]
          by_cases hab : i₀ = a ∧ j = b
          · obtain ⟨rfl, rfl⟩ := hab; simp [hj]
          · simp [Matrix.single_apply_of_ne _ _ _ _ _ hab]
        rw [heq]
        exact Ideal.mul_mem_left _ _ (SelfInjOrth.self_mem_orthSpan n)
      | zero => simp
      | add z₁ z₂ _ _ ih₁ ih₂ =>
        rw [Matrix.single_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c z _ ih =>
        have heq : (Matrix.single i₀ j (c • z) : S) = Matrix.single i₀ i₀ c * Matrix.single i₀ j z := by
          rw [smul_eq_mul, single_mul_single_eq]
        rw [heq]
        exact Ideal.mul_mem_left _ _ ih
    have hYeq : Y = ∑ j : Fin M, Matrix.single i₀ j (Y i₀ j) := by
      ext a b
      rw [Matrix.sum_apply]
      by_cases ha : a = i₀
      · subst ha
        rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hjb; exact Matrix.single_apply_of_col_ne _ _ hjb _
        · simp
      · have hYa : Y a b = 0 := by
          dsimp [Y]; exact Matrix.single_mul_apply_of_ne r i₀ i₀ a b ha X
        rw [hYa]
        symm
        exact Finset.sum_eq_zero fun j _ => Matrix.single_apply_of_row_ne (Ne.symm ha) _ _ _
    have hYO : Y ∈ SelfInjOrth.orthSpan D := by
      rw [hYeq]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : j.val < q
      · have hYij : Y i₀ j = r * X i₀ j := by
          dsimp [Y]; exact Matrix.single_mul_apply_same r i₀ i₀ j X
        rw [hYij]
        exact hsingle_mem j hj _ (hrO j (Finset.mem_univ j))
      · have hYij : Y i₀ j = 0 := by
          dsimp [Y]
          rw [Matrix.single_mul_apply_same, (hXentry i₀ j).2 hj, mul_zero]
        rw [hYij, Matrix.single_zero]
        exact Submodule.zero_mem _
    intro hbot
    have hmem : Y ∈ (⊥ : Ideal S) := hbot ▸ ⟨hYO, hYK⟩
    exact hY0 (by simpa using hmem)

private theorem exists_finset_mul_eq_self_of_mem_orthSpan {S : Type u} [Ring S] {D : ℕ → S}
    (hD : OrthogonalIdempotents D) {Y : S} (hY : Y ∈ SelfInjOrth.orthSpan D) :
    ∃ s : Finset ℕ, Y * (∑ n ∈ s, D n) = Y := by
  classical
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    exact ⟨{n}, by simp [(hD.idem n).eq]⟩
  | zero => exact ⟨∅, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨sx, hsx⟩ := ihx
    obtain ⟨sy, hsy⟩ := ihy
    refine ⟨sx ∪ sy, ?_⟩
    have hsub : ∀ {s t : Finset ℕ} {z : S}, s ⊆ t → z * (∑ n ∈ s, D n) = z →
        z * (∑ n ∈ t, D n) = z := by
      intro s t z hst hz
      rw [← hz, mul_assoc]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · exact (hD.idem i).eq
      · intro j _ hji; exact hD.ortho (Ne.symm hji)
      · intro hni; exact absurd (hst hi) hni
    rw [add_mul, hsub Finset.subset_union_left hsx, hsub Finset.subset_union_right hsy]
  | smul c x _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s, by rw [smul_eq_mul, mul_assoc, hs]⟩

/-- **Countable additivity of `rankFunction` on essential closures** (Goodearl, 16.12 / 16.14):
if `e : ℕ → R` are pairwise orthogonal idempotents and `R E` is an essential closure of
`∑ₙ R eₙ`, then `∑_{i < n} N(eᵢ) → N(E)`. -/
theorem rank_closure_eq_tsum (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    {e : ℕ → R} (he : OrthogonalIdempotents e) {E : R} (hE : IsIdempotentElem E)
    (hess : IsEssentialIn (SelfInjOrth.orthSpan e) (Ideal.span {E})) :
    Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, rankFunction hsim hreg hinj hdf (e i))
      Filter.atTop (nhds (rankFunction hsim hreg hinj hdf E)) := by
  let N := rankFunction hsim hreg hinj hdf
  let F : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, N (e i)
  have hmono : Monotone F := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun i _ _ => N.nonneg _
  have hbdd : ∀ n, F n ≤ N E := by
    intro n
    have hsum := rank_sum_orthogonal N (Finset.range n) e (fun i _ => he.idem i)
      (fun i _ j _ hij => he.ortho hij)
    have hmem : (∑ i ∈ Finset.range n, e i) ∈ Ideal.span {E} :=
      hess.le (Submodule.sum_mem _ fun i _ => SelfInjOrth.self_mem_orthSpan i)
    have hmul : (∑ i ∈ Finset.range n, e i) * E = ∑ i ∈ Finset.range n, e i :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self hE).mp hmem
    have hEmb : Embeds (∑ i ∈ Finset.range n, e i) E :=
      embeds_of_mul_eq_left hsum.1 hE hmul
    dsimp only [F]
    rw [← hsum.2]
    exact (embeds_iff_rank_le hsim hreg hinj hdf hsum.1 hE).mp hEmb
  let s := ⨆ n, F n
  have hbddAbove : BddAbove (Set.range F) := ⟨N E, by rintro _ ⟨n, rfl⟩; exact hbdd n⟩
  have htend : Filter.Tendsto F Filter.atTop (nhds s) := tendsto_atTop_ciSup hmono hbddAbove
  suffices hsE : s = N E by rwa [← hsE]
  have hsle : s ≤ N E := ciSup_le hbdd
  refine le_antisymm hsle ?_
  by_contra hlt
  push Not at hlt
  -- Pick `p, q > 0` with `s < p / q < N E`
  obtain ⟨q0, hq0⟩ := exists_nat_one_div_lt (show 0 < N E - s by linarith)
  let q : ℕ := q0 + 1
  have hqpos : 0 < q := Nat.succ_pos q0
  have hqreal : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hqgap : (1 : ℝ) / q < N E - s := by simpa [q] using hq0
  have hs0 : 0 ≤ s := le_ciSup_of_le hbddAbove 0 (by simp [F])
  let p : ℕ := Nat.floor ((q : ℝ) * s) + 1
  have hppos : 0 < p := Nat.succ_pos _
  have hqs_lt_p : (q : ℝ) * s < p := by
    dsimp [p]; push_cast; exact Nat.lt_floor_add_one _
  have hp_lt_qNE : (p : ℝ) < (q : ℝ) * N E := by
    have hfl : (Nat.floor ((q : ℝ) * s) : ℝ) ≤ (q : ℝ) * s := Nat.floor_le (by positivity)
    have h1 : (1 : ℝ) < (q : ℝ) * (N E - s) := by
      have := (div_lt_iff₀ hqreal).mp hqgap; linarith
    dsimp [p]; push_cast; linarith
  have hs_lt_pq : s < (p : ℝ) / q := (lt_div_iff₀ hqreal).mpr (by linarith)
  have hpq_lt_NE : (p : ℝ) / q < N E := (div_lt_iff₀ hqreal).mpr (by linarith)
  -- Work inside `S = M_M(R)` with `M = max p q`
  let M : ℕ := max p q
  have hM : 0 < M := lt_of_lt_of_le hppos (le_max_left p q)
  have hpM : p ≤ M := le_max_left p q
  have hqM : q ≤ M := le_max_right p q
  let S := Matrix (Fin M) (Fin M) R
  have hsimS := matrix_isSimpleRing hsim hM
  have hregS := matrix_isVonNeumannRegular hreg hM
  have hinjS := matrix_injective hinj hM
  have hdfS := matrix_isDedekindFinite hreg hinj hdf hM
  let NS := rankFunction hsimS hregS hinjS hdfS
  let P : S := diagBlock M p 1
  have hP : IsIdempotentElem P := isIdempotentElem_diagBlock M p IsIdempotentElem.one
  have hNP : NS P = (p : ℝ) / M := by
    simpa [P, NS, N.map_one] using
      rankFunction_matrix_diagBlock hsim hreg hinj hdf hM hpM IsIdempotentElem.one
  let D : ℕ → S := fun n => diagBlock M q (e n)
  let DE : S := diagBlock M q E
  have hD : OrthogonalIdempotents D :=
    ⟨fun n => isIdempotentElem_diagBlock M q (he.idem n), fun i j hij => by
      dsimp only [D, diagBlock]
      rw [Matrix.diagonal_mul_diagonal]
      refine Matrix.ext fun a b => ?_
      rw [Matrix.zero_apply]
      by_cases hab : a = b
      · subst hab; simp only [Matrix.diagonal_apply_eq]
        split_ifs <;> simp [he.ortho hij]
      · simp [Matrix.diagonal_apply_ne _ hab]⟩
  have hDE : IsIdempotentElem DE := isIdempotentElem_diagBlock M q hE
  have hND : ∀ n, NS (D n) = (q : ℝ) / M * N (e n) := fun n =>
    rankFunction_matrix_diagBlock hsim hreg hinj hdf hM hqM (he.idem n)
  -- Inductively pack pairwise orthogonal copies `g n` of `D n` under `P`
  have hpack : ∀ (n : ℕ) (G : S), IsIdempotentElem G → P * G = G → G * P = G →
      NS G = (q : ℝ) / M * F n →
      ∃ g a b : S, IsIdempotentElem g ∧ (P - G) * g = g ∧ g * (P - G) = g ∧
        D n * a = a ∧ a * g = a ∧ g * b = b ∧ b * D n = b ∧ a * b = D n ∧ b * a = g ∧
        IsIdempotentElem (G + g) ∧ P * (G + g) = G + g ∧ (G + g) * P = G + g ∧
        NS (G + g) = (q : ℝ) / M * F (n + 1) := by
    intro n G hG hPG hGP hNG
    have hPG' : IsIdempotentElem (P - G) := IsIdempotentElem.sub hG hP hGP hPG
    have hNrem : NS (P - G) = NS P - NS G := NS.sub_of_le hG hP hGP hPG
    have hle_rem : NS (D n) ≤ NS (P - G) := by
      have hFn1 : F (n + 1) ≤ s := le_ciSup hbddAbove (n + 1)
      have hFsucc : F (n + 1) = F n + N (e n) := Finset.sum_range_succ _ n
      have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
      rw [hND n, hNrem, hNP, hNG]
      have hqM_nonneg : (0 : ℝ) ≤ (q : ℝ) / M := by positivity
      have hmul : (q : ℝ) / M * (F n + N (e n)) ≤ (q : ℝ) / M * ((p : ℝ) / q) :=
        mul_le_mul_of_nonneg_left (by linarith) hqM_nonneg
      have hsimp : (q : ℝ) / M * ((p : ℝ) / q) = (p : ℝ) / M := by field_simp
      linarith
    obtain ⟨a, b, hDa, haPG, hPGb, hbD, hab⟩ :=
      (embeds_iff_rank_le hsimS hregS hinjS hdfS (hD.idem n) hPG').mpr hle_rem
    let g : S := b * a
    have hg : IsIdempotentElem g := by
      change b * a * (b * a) = b * a
      rw [show b * a * (b * a) = b * (a * b) * a by noncomm_ring, hab, hbD]
    have hPGg : (P - G) * g = g := by dsimp [g]; rw [← mul_assoc, hPGb]
    have hgPG : g * (P - G) = g := by dsimp [g]; rw [mul_assoc, haPG]
    have hag : a * g = a := by dsimp [g]; rw [← mul_assoc, hab, hDa]
    have hgb : g * b = b := by dsimp [g]; rw [mul_assoc, hab, hbD]
    have hGg : G * g = 0 := by
      calc G * g = G * ((P - G) * g) := by rw [hPGg]
        _ = (G * (P - G)) * g := by rw [mul_assoc]
        _ = 0 := by rw [mul_sub, hGP, hG.eq, sub_self, zero_mul]
    have hgG : g * G = 0 := by
      calc g * G = (g * (P - G)) * G := by rw [hgPG]
        _ = g * ((P - G) * G) := by rw [mul_assoc]
        _ = 0 := by rw [sub_mul, hPG, hG.eq, sub_self, mul_zero]
    have hPg : P * g = g := by
      calc P * g = P * ((P - G) * g) := by rw [hPGg]
        _ = (P * (P - G)) * g := by rw [mul_assoc]
        _ = (P - G) * g := by rw [mul_sub, hP.eq, hPG]
        _ = g := hPGg
    have hgP : g * P = g := by
      calc g * P = (g * (P - G)) * P := by rw [hgPG]
        _ = g * ((P - G) * P) := by rw [mul_assoc]
        _ = g * (P - G) := by rw [sub_mul, hP.eq, hGP]
        _ = g := hgPG
    have hNg : NS g = NS (D n) :=
      ((iso_iff_rank_eq hsimS hregS hinjS hdfS (hD.idem n) hg).mp
        ⟨a, b, hDa, hag, hgb, hbD, hab, rfl⟩).symm
    refine ⟨g, a, b, hg, hPGg, hgPG, hDa, hag, hgb, hbD, hab, rfl,
      hG.add hg (by rw [hGg, hgG, add_zero]), by rw [mul_add, hPG, hPg],
      by rw [add_mul, hGP, hgP], ?_⟩
    rw [NS.add_of_orthogonal hG hg hGg hgG, hNG, hNg, hND n]
    dsimp only [F]
    rw [Finset.sum_range_succ, mul_add]
  -- Build the sequence of partial sums `G n` and witnesses `(g n, a n, b n)`
  let State := fun n : ℕ =>
    { G : S // IsIdempotentElem G ∧ P * G = G ∧ G * P = G ∧ NS G = (q : ℝ) / M * F n }
  have hstep : ∀ (n : ℕ) (st : State n),
      ∃ data : S × S × S × State (n + 1),
        let g := data.1
        let a := data.2.1
        let b := data.2.2.1
        let st' := data.2.2.2
        st'.val = st.val + g ∧
        IsIdempotentElem g ∧ (P - st.val) * g = g ∧ g * (P - st.val) = g ∧
        D n * a = a ∧ a * g = a ∧ g * b = b ∧ b * D n = b ∧ a * b = D n ∧ b * a = g := by
    intro n st
    obtain ⟨g, a, b, hg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
      hpack n st.val st.property.1 st.property.2.1 st.property.2.2.1 st.property.2.2.2
    exact ⟨⟨g, a, b, ⟨st.val + g, h9, h10, h11, h12⟩⟩, rfl, hg, h1, h2, h3, h4, h5, h6, h7, h8⟩
  choose stepFn hstepSpec using hstep
  let Gseq : ∀ n : ℕ, State n :=
    Nat.rec ⟨0, IsIdempotentElem.zero, mul_zero P, zero_mul P, by simp [F]⟩
      (fun n st => (stepFn n st).2.2.2)
  let g : ℕ → S := fun n => (stepFn n (Gseq n)).1
  let a : ℕ → S := fun n => (stepFn n (Gseq n)).2.1
  let b : ℕ → S := fun n => (stepFn n (Gseq n)).2.2.1
  have hGsucc : ∀ n, (Gseq (n + 1)).val = (Gseq n).val + g n := fun n =>
    (hstepSpec n (Gseq n)).1
  have hg_idem : ∀ n, IsIdempotentElem (g n) := fun n => (hstepSpec n (Gseq n)).2.1
  have hPG_g : ∀ n, (P - (Gseq n).val) * g n = g n := fun n => (hstepSpec n (Gseq n)).2.2.1
  have hg_PG : ∀ n, g n * (P - (Gseq n).val) = g n := fun n => (hstepSpec n (Gseq n)).2.2.2.1
  have hDa : ∀ n, D n * a n = a n := fun n => (hstepSpec n (Gseq n)).2.2.2.2.1
  have hag : ∀ n, a n * g n = a n := fun n => (hstepSpec n (Gseq n)).2.2.2.2.2.1
  have hgb : ∀ n, g n * b n = b n := fun n => (hstepSpec n (Gseq n)).2.2.2.2.2.2.1
  have hab : ∀ n, a n * b n = D n := fun n => (hstepSpec n (Gseq n)).2.2.2.2.2.2.2.2.1
  have hGg_zero : ∀ n, (Gseq n).val * g n = 0 ∧ g n * (Gseq n).val = 0 := fun n => by
    have hGn := (Gseq n).property.1
    have hPGn := (Gseq n).property.2.1
    have hGnP := (Gseq n).property.2.2.1
    constructor
    · rw [← hPG_g n, ← mul_assoc, mul_sub, hGnP, hGn.eq, sub_self, zero_mul]
    · rw [← hg_PG n, mul_assoc, sub_mul, hPGn, hGn.eq, sub_self, mul_zero]
  have hPg : ∀ n, P * g n = g n ∧ g n * P = g n := fun n => by
    have hPGn := (Gseq n).property.2.1
    have hGnP := (Gseq n).property.2.2.1
    constructor
    · rw [← hPG_g n, ← mul_assoc, mul_sub, hP.eq, hPGn]
    · rw [← hg_PG n, mul_assoc, sub_mul, hP.eq, hGnP]
  have hg_under_G : ∀ i j, i < j → g i * (Gseq j).val = g i ∧ (Gseq j).val * g i = g i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base =>
      rw [hGsucc i]
      exact ⟨by rw [mul_add, (hGg_zero i).2, (hg_idem i).eq, zero_add],
        by rw [add_mul, (hGg_zero i).1, (hg_idem i).eq, zero_add]⟩
    | succ j _ ih =>
      have h1 : g i * g j = 0 := by rw [← ih.1, mul_assoc, (hGg_zero j).1, mul_zero]
      have h2 : g j * g i = 0 := by rw [← ih.2, ← mul_assoc, (hGg_zero j).2, zero_mul]
      rw [hGsucc j]
      exact ⟨by rw [mul_add, ih.1, h1, add_zero], by rw [add_mul, ih.2, h2, add_zero]⟩
  have hg_orth : ∀ i j, i ≠ j → g i * g j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · rw [← (hg_under_G i j h).1, mul_assoc, (hGg_zero j).1, mul_zero]
    · rw [← (hg_under_G j i h).2, ← mul_assoc, (hGg_zero i).2, zero_mul]
  -- Interpolate `D n ↦ a n` in `S` via self-injectivity
  obtain ⟨A₀, hA₀⟩ := SelfInjOrth.exists_interpolate hinjS hD a
  let A : S := DE * A₀ * P
  have hDEA : DE * A = A := by dsimp [A]; rw [← mul_assoc, ← mul_assoc, hDE.eq]
  have hAP : A * P = A := by dsimp [A]; rw [mul_assoc, hP.eq]
  have hDnDE : ∀ n, D n * DE = D n := fun n => by
    have henE : e n * E = e n :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self hE).mp (hess.le (SelfInjOrth.self_mem_orthSpan n))
    dsimp [D, DE, diagBlock]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; split_ifs <;> simp [henE]
  have hDnA : ∀ n, D n * A = a n := fun n => by
    dsimp [A]
    rw [← mul_assoc, ← mul_assoc, hDnDE n, hA₀ n, hDa n, ← hag n, mul_assoc, (hPg n).2]
  -- Right multiplication by `A` is injective on `orthSpan D`
  have hYAb : ∀ Y ∈ SelfInjOrth.orthSpan D, ∀ n, (Y * A) * b n = Y * D n := by
    intro Y hY n
    induction hY using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [hDnA k]
      by_cases hkn : k = n
      · subst hkn; rw [hab k, (hD.idem k).eq]
      · rw [hD.ortho hkn, ← hag k, ← hgb n, mul_assoc, ← mul_assoc (g k), hg_orth k n hkn,
          zero_mul, mul_zero]
    | zero => simp
    | add x y _ _ ihx ihy => rw [add_mul, add_mul, add_mul, ihx, ihy]
    | smul c x _ ih => rw [smul_eq_mul, mul_assoc c x A, mul_assoc c (x * A), ih, ← mul_assoc]
  have hAinj_orth : ∀ Y ∈ SelfInjOrth.orthSpan D, Y * A = 0 → Y = 0 := by
    intro Y hY hYA
    obtain ⟨t, ht⟩ := exists_finset_mul_eq_self_of_mem_orthSpan hD hY
    rw [← ht, Finset.mul_sum]
    exact Finset.sum_eq_zero fun n _ => by rw [← hYAb Y hY n, hYA, zero_mul]
  -- By essentiality, right multiplication by `A` is injective on `Ideal.span {DE}`
  have hessD := isEssentialIn_orthSpan_diagBlock hE hess M q
  let K : Ideal S := Ideal.span {DE} ⊓ LinearMap.ker (LinearMap.mulRight S A)
  have hKbot : K = ⊥ := by
    by_contra hK0
    have hinf := hessD.2 K inf_le_left hK0
    obtain ⟨Y, ⟨hYO, hYK⟩, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
    exact hY0 (hAinj_orth Y hYO hYK.2)
  -- Von Neumann regularity gives a right inverse `B` of `A` on `DE`, hence `Embeds DE P`
  obtain ⟨W, hW⟩ := hregS A
  let B : S := P * W * DE
  have hPB : P * B = B := by dsimp [B]; rw [← mul_assoc, ← mul_assoc, hP.eq]
  have hBDE : B * DE = B := by dsimp [B]; rw [mul_assoc, hDE.eq]
  have hdiffK : DE - A * B ∈ K := by
    refine ⟨?_, ?_⟩
    · change DE - A * B ∈ Ideal.span {DE}
      rw [TauCeti.mem_span_singleton_iff_mul_eq_self hDE, sub_mul, hDE.eq, mul_assoc, hBDE]
    · change (DE - A * B) * A = 0
      rw [sub_mul, hDEA]
      have hABA : A * B * A = A := by
        dsimp [B]
        calc A * (P * W * DE) * A = (A * P) * W * (DE * A) := by noncomm_ring
          _ = A * W * A := by rw [hAP, hDEA]
          _ = A := hW.symm
      rw [hABA, sub_self]
  have hAB : A * B = DE := by
    rw [hKbot, Ideal.mem_bot, sub_eq_zero] at hdiffK
    exact hdiffK.symm
  have hEmb : CopiesEmbeds q E p 1 :=
    (copiesEmbeds_iff_embeds_diagBlock hqM hpM).mpr ⟨A, B, hDEA, hAP, hPB, hBDE, hAB⟩
  have hNE_le : N E ≤ (p : ℝ) / q := by
    rw [rankFunction_apply_idem hsim hreg hinj hdf hE]
    exact rankIdem_le_of_copiesEmbeds hqpos hEmb
  linarith

/-! ## Section 5: Subdivision (Goodearl, Prop. 10.28), rational cuts, and matrix units -/

/-- A simple, regular, non-Artinian ring has no nonzero abelian idempotents. -/
theorem not_isAbelianIdem (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hnotArt : ¬ IsArtinianRing R) {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) :
    ¬ IsAbelianIdem e := by
  intro hab
  obtain ⟨q, hq, hqe, heq, hq0, hqne⟩ := FPFSimpleTop.exists_split hreg hnotArt he he0
  have hprime := isPrime_of_isSimpleRing hsim
  have hsub0 : e - q ≠ 0 := fun h => hqne (sub_eq_zero.mp h).symm
  have hcomm : ∀ s : R, q * s * (e - q) = 0 := by
    intro s
    have h1 := hab q hq heq hqe s
    have h2 := congrArg (· * (e - q)) h1
    have hqeq : q * (e - q) = 0 := by rw [mul_sub, hqe, hq.eq, sub_self]
    have heeq : e * (e - q) = e - q := by rw [mul_sub, he.eq, heq]
    calc q * s * (e - q) = (q * e) * s * (e * (e - q)) := by rw [hqe, heeq]
      _ = q * (e * s * e) * (e - q) := by noncomm_ring
      _ = e * s * e * q * (e - q) := h2
      _ = e * s * e * (q * (e - q)) := by noncomm_ring
      _ = 0 := by rw [hqeq, mul_zero]
  rcases hprime q (e - q) hcomm with h | h
  · exact hq0 h
  · exact hsub0 h

private theorem exists_half_subidem (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    (hnotArt : ¬ IsArtinianRing R) {u : R} (hu : IsIdempotentElem u) (hu0 : u ≠ 0) :
    ∃ v : R, IsIdempotentElem v ∧ u * v = v ∧ v * u = v ∧ v ≠ 0 ∧
      rankFunction hsim hreg hinj hdf v ≤ rankFunction hsim hreg hinj hdf u / 2 := by
  have hcs : IsCSRing R := isCSRing_of_injective hinj
  have hns : IsLeftNonsingular R := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  have hno : ∀ f : R, IsIdempotentElem f → f * 1 = f → IsAbelianIdem f → f = 0 := fun f hf _ hab =>
    by_contra fun hf0 => not_isAbelianIdem hsim hreg hnotArt hf hf0 hab
  obtain ⟨e₁, e₂, a, b, he₁, he₂, h12, h21, hue₁, he₁u, hue₂, he₂u, hea, haf, hfb, hbe, hab, hba,
    hfaith⟩ := exists_halving hreg hcs hns hno hu (mul_one u)
  have he₁0 : e₁ ≠ 0 := by
    intro h0
    have := hfaith 1 fun s => by rw [h0, mul_zero]
    rw [one_mul] at this
    exact hu0 this
  let N := rankFunction hsim hreg hinj hdf
  have hNe : N e₁ = N e₂ :=
    (iso_iff_rank_eq hsim hreg hinj hdf he₁ he₂).mp ⟨a, b, hea, haf, hfb, hbe, hab, hba⟩
  have hsum : IsIdempotentElem (e₁ + e₂) := he₁.add he₂ (by rw [h12, h21, add_zero])
  have hle : N (e₁ + e₂) ≤ N u :=
    (embeds_iff_rank_le hsim hreg hinj hdf hsum hu).mp
      (embeds_of_mul_eq_left hsum hu (by rw [add_mul, he₁u, he₂u]))
  rw [N.add_of_orthogonal he₁ he₂ h12 h21, ← hNe] at hle
  exact ⟨e₁, he₁, hue₁, he₁u, he₁0, by linarith⟩

private theorem exists_small_subidem (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    (hnotArt : ¬ IsArtinianRing R) {u : R} (hu : IsIdempotentElem u) (hu0 : u ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : R, IsIdempotentElem v ∧ u * v = v ∧ v * u = v ∧ v ≠ 0 ∧
      rankFunction hsim hreg hinj hdf v < ε := by
  let N := rankFunction hsim hreg hinj hdf
  have hpow : ∀ k : ℕ, ∃ v : R, IsIdempotentElem v ∧ u * v = v ∧ v * u = v ∧ v ≠ 0 ∧
      N v ≤ N u / (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => exact ⟨u, hu, hu.eq, hu.eq, hu0, by simp⟩
    | succ k ih =>
      obtain ⟨v, hv, huv, hvu, hv0, hNv⟩ := ih
      obtain ⟨w, hw, hvw, hwv, hw0, hNw⟩ :=
        exists_half_subidem hsim hreg hinj hdf hnotArt hv hv0
      refine ⟨w, hw, by rw [← hvw, ← mul_assoc, huv], by rw [← hwv, mul_assoc, hvu], hw0, ?_⟩
      calc N w ≤ N v / 2 := hNw
        _ ≤ (N u / (2 : ℝ) ^ k) / 2 := div_le_div_of_nonneg_right hNv (by norm_num)
        _ = N u / (2 : ℝ) ^ (k + 1) := by rw [pow_succ, div_div]
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨v, hv, huv, hvu, hv0, hNv⟩ := hpow (k + 1)
  have hle1 : N u ≤ 1 := N.le_one u
  have hpow_ge : (k + 1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    have : k + 1 ≤ 2 ^ (k + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    exact_mod_cast this
  have hpos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  refine ⟨v, hv, huv, hvu, hv0, ?_⟩
  have h1 : N u / (2 : ℝ) ^ (k + 1) ≤ 1 / (k + 1 : ℝ) := by
    calc N u / (2 : ℝ) ^ (k + 1) ≤ 1 / (2 : ℝ) ^ (k + 1) :=
          div_le_div_of_nonneg_right hle1 (by positivity)
      _ ≤ 1 / (k + 1 : ℝ) := one_div_le_one_div_of_le (by positivity) hpow_ge
  have hk' : (1 : ℝ) / (k + 1 : ℝ) < ε := by simpa using hk
  linarith

/-- Every real rank `α ∈ [0, N(e)]` is realized by a sub-idempotent `f ≤ e` in a simple,
regular, left self-injective, Dedekind-finite, non-Artinian ring. -/
theorem exists_idempotent_of_rank_eq (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    (hnotArt : ¬ IsArtinianRing R) {u : R} (hu : IsIdempotentElem u)
    {α : ℝ} (h0 : 0 ≤ α) (hle : α ≤ rankFunction hsim hreg hinj hdf u) :
    ∃ f : R, IsIdempotentElem f ∧ u * f = f ∧ f * u = f ∧
      rankFunction hsim hreg hinj hdf f = α := by
  let N := rankFunction hsim hreg hinj hdf
  have hfaith := rankFunction_isRankFunction hsim hreg hinj hdf
  let State := { F : R // IsIdempotentElem F ∧ u * F = F ∧ F * u = F ∧ N F ≤ α }
  let T : State → Set ℝ := fun st =>
    { t : ℝ | ∃ v : R, IsIdempotentElem v ∧ (u - st.val) * v = v ∧ v * (u - st.val) = v ∧
      N v ≤ α - N st.val ∧ t = N v }
  have hTne : ∀ st : State, (T st).Nonempty := fun st =>
    ⟨0, 0, IsIdempotentElem.zero, mul_zero _, zero_mul _, by simp [st.property.2.2.2], by simp⟩
  have hTbdd : ∀ st : State, BddAbove (T st) := fun st =>
    ⟨α - N st.val, by rintro _ ⟨v, -, -, -, hle', rfl⟩; exact hle'⟩
  let m : State → ℝ := fun st => sSup (T st)
  have hm_nonneg : ∀ st : State, 0 ≤ m st := fun st =>
    le_csSup (hTbdd st) ⟨0, IsIdempotentElem.zero, mul_zero _, zero_mul _,
      by simp [st.property.2.2.2], by simp⟩
  have hstep : ∀ st : State, ∃ p : R × State,
      let v := p.1
      let st' := p.2
      st'.val = st.val + v ∧ IsIdempotentElem v ∧ (u - st.val) * v = v ∧ v * (u - st.val) = v ∧
      m st / 2 ≤ N v := by
    intro st
    obtain ⟨v, hv, hrem_v, hv_rem, hNv_le, hNv_ge⟩ :
        ∃ v : R, IsIdempotentElem v ∧ (u - st.val) * v = v ∧ v * (u - st.val) = v ∧
          N v ≤ α - N st.val ∧ m st / 2 ≤ N v := by
      by_cases hm0 : m st = 0
      · exact ⟨0, IsIdempotentElem.zero, mul_zero _, zero_mul _, by simp [st.property.2.2.2],
          by simp [hm0]⟩
      · have hmpos : 0 < m st := lt_of_le_of_ne (hm_nonneg st) (Ne.symm hm0)
        obtain ⟨_, ⟨v, hv, h1, h2, h3, rfl⟩, hgt⟩ :=
          exists_lt_of_lt_csSup (hTne st) (show m st / 2 < m st by linarith)
        exact ⟨v, hv, h1, h2, h3, hgt.le⟩
    have hF := st.property.1
    have huF := st.property.2.1
    have hFu := st.property.2.2.1
    have hFv : st.val * v = 0 := by
      rw [← hrem_v, ← mul_assoc, mul_sub, hFu, hF.eq, sub_self, zero_mul]
    have hvF : v * st.val = 0 := by
      rw [← hv_rem, mul_assoc, sub_mul, huF, hF.eq, sub_self, mul_zero]
    have huv : u * v = v := by
      rw [← hrem_v, ← mul_assoc, mul_sub, hu.eq, huF]
    have hvu : v * u = v := by
      rw [← hv_rem, mul_assoc, sub_mul, hu.eq, hFu]
    have hsum_idem : IsIdempotentElem (st.val + v) := hF.add hv (by rw [hFv, hvF, add_zero])
    have hNsum : N (st.val + v) ≤ α := by
      rw [N.add_of_orthogonal hF hv hFv hvF]; linarith
    exact ⟨⟨v, ⟨st.val + v, hsum_idem, by rw [mul_add, huF, huv],
      by rw [add_mul, hFu, hvu], hNsum⟩⟩, rfl, hv, hrem_v, hv_rem, hNv_ge⟩
  choose stepFn hstepSpec using hstep
  let seq : ℕ → State :=
    Nat.rec ⟨0, IsIdempotentElem.zero, mul_zero u, zero_mul u, by simp [h0]⟩
      (fun _ st => (stepFn st).2)
  let e : ℕ → R := fun n => (stepFn (seq n)).1
  have hsucc : ∀ n, (seq (n + 1)).val = (seq n).val + e n := fun n => (hstepSpec (seq n)).1
  have he_idem : ∀ n, IsIdempotentElem (e n) := fun n => (hstepSpec (seq n)).2.1
  have hrem_e : ∀ n, (u - (seq n).val) * e n = e n := fun n => (hstepSpec (seq n)).2.2.1
  have he_rem : ∀ n, e n * (u - (seq n).val) = e n := fun n => (hstepSpec (seq n)).2.2.2.1
  have hNe_ge : ∀ n, m (seq n) / 2 ≤ N (e n) := fun n => (hstepSpec (seq n)).2.2.2.2
  have hseq_e_zero : ∀ n, (seq n).val * e n = 0 ∧ e n * (seq n).val = 0 := fun n => by
    have hF := (seq n).property.1
    have huF := (seq n).property.2.1
    have hFu := (seq n).property.2.2.1
    exact ⟨by rw [← hrem_e n, ← mul_assoc, mul_sub, hFu, hF.eq, sub_self, zero_mul],
      by rw [← he_rem n, mul_assoc, sub_mul, huF, hF.eq, sub_self, mul_zero]⟩
  have he_under : ∀ i j, i < j → e i * (seq j).val = e i ∧ (seq j).val * e i = e i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base =>
      rw [hsucc i]
      exact ⟨by rw [mul_add, (hseq_e_zero i).2, (he_idem i).eq, zero_add],
        by rw [add_mul, (hseq_e_zero i).1, (he_idem i).eq, zero_add]⟩
    | succ j _ ih =>
      have h1 : e i * e j = 0 := by rw [← ih.1, mul_assoc, (hseq_e_zero j).1, mul_zero]
      have h2 : e j * e i = 0 := by rw [← ih.2, ← mul_assoc, (hseq_e_zero j).2, zero_mul]
      rw [hsucc j]
      exact ⟨by rw [mul_add, ih.1, h1, add_zero], by rw [add_mul, ih.2, h2, add_zero]⟩
  have he_orth : OrthogonalIdempotents e :=
    ⟨he_idem, fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · rw [← (he_under i j h).1, mul_assoc, (hseq_e_zero j).1, mul_zero]
      · rw [← (he_under j i h).2, ← mul_assoc, (hseq_e_zero i).2, zero_mul]⟩
  have hseq_sum : ∀ n, (seq n).val = ∑ i ∈ Finset.range n, e i := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [hsucc n, ih, Finset.sum_range_succ]
  -- Essential closure of `orthSpan e`, moved under `u`
  have hcs : IsCSRing R := isCSRing_of_injective hinj
  have hns : IsLeftNonsingular R := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  obtain ⟨E₀, hE₀, hess₀⟩ := exists_idem_isEssentialIn hcs (SelfInjOrth.orthSpan e)
  have horth_le : SelfInjOrth.orthSpan e ≤ Ideal.span {u} := by
    rw [SelfInjOrth.orthSpan, Ideal.span_le]
    rintro _ ⟨n, rfl⟩
    change e n ∈ Ideal.span {u}
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self hu]
    rw [← he_rem n, mul_assoc, sub_mul, hu.eq, (seq n).property.2.2.1]
  have hE₀u : E₀ * u = E₀ :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self hu).mp
      (le_span_of_isEssentialIn hns hess₀ hu horth_le (Ideal.mem_span_singleton_self E₀))
  let E : R := u * E₀
  have hE : IsIdempotentElem E := by
    change u * E₀ * (u * E₀) = u * E₀
    rw [show u * E₀ * (u * E₀) = u * (E₀ * u) * E₀ by noncomm_ring, hE₀u, mul_assoc, hE₀.eq]
  have huE : u * E = E := by dsimp [E]; rw [← mul_assoc, hu.eq]
  have hEu : E * u = E := by dsimp [E]; rw [mul_assoc, hE₀u]
  have hspanE : (Ideal.span {E} : Ideal R) = Ideal.span {E₀} := by
    refine le_antisymm
      (DartLean.BezoutKasch.span_le_span_of_mul_eq (by dsimp [E]; rw [mul_assoc, hE₀.eq])) ?_
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_singleton'.mpr ⟨E₀, by dsimp [E]; rw [← mul_assoc, hE₀u, hE₀.eq]⟩
  have hess : IsEssentialIn (SelfInjOrth.orthSpan e) (Ideal.span {E}) := hspanE.symm ▸ hess₀
  have htend := rank_closure_eq_tsum hsim hreg hinj hdf he_orth hE hess
  have hNseq : ∀ n, N (seq n).val = ∑ i ∈ Finset.range n, N (e i) := fun n => by
    rw [hseq_sum n]
    exact (rank_sum_orthogonal N (Finset.range n) e (fun i _ => he_orth.idem i)
      (fun i _ j _ hij => he_orth.ortho hij)).2
  have hNE_le : N E ≤ α := by
    refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
    rw [← hNseq n]
    exact (seq n).property.2.2.2
  refine ⟨E, hE, huE, hEu, le_antisymm hNE_le ?_⟩
  by_contra hlt
  push Not at hlt
  have hδ : 0 < α - N E := by linarith
  have huE_idem : IsIdempotentElem (u - E) := IsIdempotentElem.sub hE hu hEu huE
  have huE_ne : u - E ≠ 0 := by
    intro h0
    have hNE_eq : N E = N u := by
      have : E = u := (sub_eq_zero.mp h0).symm
      rw [this]
    linarith
  obtain ⟨v, hv, huEv, hvuE, hv0, hNv_lt⟩ :=
    exists_small_subidem hsim hreg hinj hdf hnotArt huE_idem huE_ne hδ
  have hNv_pos : 0 < N v :=
    lt_of_le_of_ne (N.nonneg v) (fun h => hv0 (hfaith v h.symm))
  have hEv : E * v = 0 := by
    rw [← huEv, ← mul_assoc, mul_sub, hEu, hE.eq, sub_self, zero_mul]
  have huv : u * v = v := by
    rw [← huEv, ← mul_assoc, mul_sub, hu.eq, huE]
  have hvu : v * u = v := by
    rw [← hvuE, mul_assoc, sub_mul, hu.eq, hEu]
  -- For every `n`, `w = v * (1 - seq n)` lies in `T (seq n)` with `N w = N v`
  have hNv_le_m : ∀ n, N v ≤ 2 * N (e n) := by
    intro n
    let F := (seq n).val
    have hF : IsIdempotentElem F := (seq n).property.1
    have huF : u * F = F := (seq n).property.2.1
    have hFu : F * u = F := (seq n).property.2.2.1
    have hFE : F * E = F :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self hE).mp
        (hess.le (by dsimp only [F]; rw [hseq_sum n]; exact Submodule.sum_mem _ fun i _ =>
          SelfInjOrth.self_mem_orthSpan i))
    have hFv : F * v = 0 := by rw [← hFE, mul_assoc, hEv, mul_zero]
    let w : R := v * (1 - F)
    have hw : IsIdempotentElem w := by
      change v * (1 - F) * (v * (1 - F)) = v * (1 - F)
      rw [show v * (1 - F) * (v * (1 - F)) = v * (v - F * v) * (1 - F) by noncomm_ring,
        hFv, sub_zero, hv.eq]
    have hrem_w : (u - F) * w = w := by
      dsimp [w]
      rw [← mul_assoc, sub_mul, huv, hFv, sub_zero]
    have hw_rem : w * (u - F) = w := by
      dsimp [w]
      rw [mul_assoc, show (1 - F) * (u - F) = u - F - F * u + F * F by noncomm_ring,
        hFu, hF.eq, show u - F - F + F = u - F by abel, mul_sub, hvu, mul_sub, mul_one]
    have hNw : N w = N v := by
      have hwv : w * v = v := by
        dsimp [w]; rw [mul_sub, mul_one, sub_mul, mul_assoc, hFv, mul_zero, sub_zero, hv.eq]
      exact le_antisymm (N.mul_le_left v (1 - F)) (hwv ▸ N.mul_le_left w v)
    have hNF_le_NE : N F ≤ N E := by
      have hEmb : Embeds F E := embeds_of_mul_eq_left hF hE hFE
      exact (embeds_iff_rank_le hsim hreg hinj hdf hF hE).mp hEmb
    have hmemT : N v ∈ T (seq n) :=
      ⟨w, hw, hrem_w, hw_rem, by rw [hNw]; linarith, hNw.symm⟩
    have hle_m : N v ≤ m (seq n) := le_csSup (hTbdd (seq n)) hmemT
    linarith [hNe_ge n]
  -- But `N (e n) → 0`
  have hNe_tend : Filter.Tendsto (fun n => N (e n)) Filter.atTop (nhds 0) := by
    have h1 := (htend.comp (Filter.tendsto_add_atTop_nat 1)).sub htend
    rw [sub_self] at h1
    refine h1.congr fun n => ?_
    simp [Finset.sum_range_succ]; rfl
  have hle0 : N v ≤ 0 := by
    have h2 : Filter.Tendsto (fun n => 2 * N (e n)) Filter.atTop (nhds 0) := by
      simpa using hNe_tend.const_mul 2
    exact ge_of_tendsto h2 (Filter.eventually_atTop.mpr ⟨0, fun n _ => hNv_le_m n⟩)
  linarith

/-- **Goodearl, Prop. 10.28 (subdivision)**: For every `m > 0`, `1` decomposes into `m` pairwise
orthogonal idempotents, each of rank `1 / m`. -/
theorem exists_subdivision (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    (hnotArt : ¬ IsArtinianRing R) (m : ℕ) (hm : 0 < m) :
    ∃ e : Fin m → R, (∀ i, IsIdempotentElem (e i)) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧ (∑ i, e i = 1) ∧
      (∀ i, rankFunction hsim hreg hinj hdf (e i) = 1 / (m : ℝ)) := by
  let N := rankFunction hsim hreg hinj hdf
  have hbuild : ∀ (k : ℕ) (u : R), IsIdempotentElem u →
      N u = (k : ℝ) / (m : ℝ) →
      ∃ e : Fin k → R, (∀ i, IsIdempotentElem (e i)) ∧
        (∀ i j, i ≠ j → e i * e j = 0) ∧
        (∀ i, u * e i = e i ∧ e i * u = e i) ∧
        (∑ i, e i = u) ∧ (∀ i, N (e i) = 1 / (m : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro u hu hNu
      have hu0 : u = 0 := rankFunction_isRankFunction hsim hreg hinj hdf u (by simpa using hNu)
      exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        by simp [hu0], fun i => i.elim0⟩
    | succ k ih =>
      intro u hu hNu
      have h1le : (1 : ℝ) / (m : ℝ) ≤ N u := by
        rw [hNu]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : (1 : ℕ) ≤ k + 1 := Nat.succ_pos k
        exact_mod_cast this
      obtain ⟨f, hf, huf, hfu, hNf⟩ :=
        exists_idempotent_of_rank_eq hsim hreg hinj hdf hnotArt hu (by positivity) h1le
      have hrem : IsIdempotentElem (u - f) := IsIdempotentElem.sub hf hu hfu huf
      have hNrem : N (u - f) = (k : ℝ) / (m : ℝ) := by
        rw [N.sub_of_le hf hu hfu huf, hNu, hNf]
        push_cast; ring
      obtain ⟨e', he', ho', hu', hsum', hN'⟩ := ih (u - f) hrem hNrem
      have hfu_rem : f * (u - f) = 0 := by rw [mul_sub, hfu, hf.eq, sub_self]
      have hrem_f : (u - f) * f = 0 := by rw [sub_mul, huf, hf.eq, sub_self]
      have hu_rem : u * (u - f) = u - f := by rw [mul_sub, hu.eq, huf]
      have hrem_u : (u - f) * u = u - f := by rw [sub_mul, hu.eq, hfu]
      refine ⟨Fin.cons f e', fun i => Fin.cases hf he' i, ?_, ?_, ?_,
        fun i => Fin.cases hNf hN' i⟩
      · intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j =>
            simp only [Fin.cons_zero, Fin.cons_succ]
            rw [← (hu' j).1, ← mul_assoc, hfu_rem, zero_mul]
        | succ i =>
          induction j using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero, Fin.cons_succ]
            rw [← (hu' i).2, mul_assoc, hrem_f, mul_zero]
          | succ j =>
            simp only [Fin.cons_succ]
            exact ho' i j fun h => hij (by rw [h])
      · intro i
        induction i using Fin.cases with
        | zero => exact ⟨huf, hfu⟩
        | succ i =>
          simp only [Fin.cons_succ]
          exact ⟨by rw [← (hu' i).1, ← mul_assoc, hu_rem],
            by rw [← (hu' i).2, mul_assoc, hrem_u]⟩
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        rw [hsum']; abel
  have h1 : N 1 = (m : ℝ) / (m : ℝ) := by
    rw [N.map_one, div_self (by exact_mod_cast hm.ne')]
  obtain ⟨e, he, ho, -, hsum, hNe⟩ := hbuild m 1 IsIdempotentElem.one h1
  exact ⟨e, he, ho, hsum, hNe⟩

/-- Rational idempotent cuts: any idempotent `e` with `p / q ≤ N(e)` contains a sub-idempotent
`f ≤ e` of rank `p / q`. -/
theorem exists_idempotent_cut_rat (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    (hnotArt : ¬ IsArtinianRing R) {e : R} (he : IsIdempotentElem e)
    {p q : ℕ} (hq : 0 < q) (hle : (p : ℝ) / q ≤ rankFunction hsim hreg hinj hdf e) :
    ∃ f : R, IsIdempotentElem f ∧ e * f = f ∧ f * e = f ∧
      rankFunction hsim hreg hinj hdf f = (p : ℝ) / q :=
  exists_idempotent_of_rank_eq hsim hreg hinj hdf hnotArt he (by positivity) hle

/-- **Corner matrix units from a large idempotent**: given an idempotent `h` with `1 / m ≤ N(h)`,
there is a sub-idempotent `g ≤ h` of rank `1 / m` and matrix-unit legs `a, b : Fin m → R` with
`a i * g = a i`, `g * b i = b i`, `b i * a j = if i = j then g else 0`, and `∑ i, a i * b i = 1`.
Matches the signatures of `CentralRankPacking.exists_packing_in_matrix_base` and
`AmbientCornerRank.MatrixBlockLegs`. -/
theorem exists_corner_matrixUnits (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    (hnotArt : ¬ IsArtinianRing R) {h : R} (hh : IsIdempotentElem h)
    {m : ℕ} (hm : 0 < m) (hle : 1 / (m : ℝ) ≤ rankFunction hsim hreg hinj hdf h) :
    ∃ (g : R) (a b : Fin m → R),
      IsIdempotentElem g ∧ h * g = g ∧ g * h = g ∧
      rankFunction hsim hreg hinj hdf g = 1 / (m : ℝ) ∧
      (∀ i, a i * g = a i) ∧ (∀ i, g * b i = b i) ∧
      (∀ i j, b i * a j = if i = j then g else 0) ∧ (∑ i, a i * b i = 1) := by
  obtain ⟨g, hg, hhg, hgh, hNg⟩ :=
    exists_idempotent_of_rank_eq hsim hreg hinj hdf hnotArt hh (by positivity) hle
  obtain ⟨e, he, ho, hsum, hNe⟩ := exists_subdivision hsim hreg hinj hdf hnotArt m hm
  have hiso : ∀ i : Fin m, ∃ a b : R, e i * a = a ∧ a * g = a ∧ g * b = b ∧ b * e i = b ∧
      a * b = e i ∧ b * a = g := fun i =>
    (iso_iff_rank_eq hsim hreg hinj hdf (he i) hg).mpr (by rw [hNe i, hNg])
  choose a b hea hag hgb hbe hab hba using hiso
  refine ⟨g, a, b, hg, hhg, hgh, hNg, hag, hgb, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, hba i]
    · rw [ite_eq_right hij, ← hbe i, ← hea j, mul_assoc, ← mul_assoc (e i), ho i j hij, zero_mul,
        mul_zero]
  · simp_rw [hab]; exact hsum

/-- **Matrix units from an `m`-fold subdivision** (`exists_corner_matrixUnits` at `h = 1`). -/
theorem exists_matrixUnits_of_subdivision (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    (hnotArt : ¬ IsArtinianRing R) (m : ℕ) (hm : 0 < m) :
    ∃ (g : R) (a b : Fin m → R),
      IsIdempotentElem g ∧ rankFunction hsim hreg hinj hdf g = 1 / (m : ℝ) ∧
      (∀ i, a i * g = a i) ∧ (∀ i, g * b i = b i) ∧
      (∀ i j, b i * a j = if i = j then g else 0) ∧ (∑ i, a i * b i = 1) := by
  have h1le : 1 / (m : ℝ) ≤ rankFunction hsim hreg hinj hdf 1 := by
    rw [(rankFunction hsim hreg hinj hdf).map_one]
    exact div_le_one_of_le₀ (by exact_mod_cast hm) (by positivity)
  obtain ⟨g, a, b, hg, -, -, hNg, hag, hgb, hba, hsum⟩ :=
    exists_corner_matrixUnits hsim hreg hinj hdf hnotArt IsIdempotentElem.one hm h1le
  exact ⟨g, a, b, hg, hNg, hag, hgb, hba, hsum⟩

/-! ## Section 6: Orthogonal sequences of prescribed ranks and vanishing -/

/-- Existence of a pairwise orthogonal sequence of idempotents with any prescribed sequence of
nonnegative real ranks whose partial sums are `≤ 1`. -/
theorem exists_orthogonal_seq (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    (hnotArt : ¬ IsArtinianRing R) (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n)
    (hsum : ∀ n, (∑ i ∈ Finset.range n, r i) ≤ 1) :
    ∃ e : ℕ → R, OrthogonalIdempotents e ∧ ∀ n, rankFunction hsim hreg hinj hdf (e n) = r n := by
  let N := rankFunction hsim hreg hinj hdf
  let State := fun n : ℕ =>
    { S : R // IsIdempotentElem S ∧ N S = ∑ i ∈ Finset.range n, r i }
  have hstep : ∀ (n : ℕ) (st : State n),
      ∃ p : R × State (n + 1),
        let f := p.1
        let st' := p.2
        st'.val = st.val + f ∧ IsIdempotentElem f ∧
        (1 - st.val) * f = f ∧ f * (1 - st.val) = f ∧ N f = r n := by
    intro n st
    have hrem : IsIdempotentElem (1 - st.val) := st.property.1.one_sub
    have hNrem : N (1 - st.val) = 1 - ∑ i ∈ Finset.range n, r i := by
      rw [N.sub_of_le st.property.1 IsIdempotentElem.one (mul_one _) (one_mul _),
        N.map_one, st.property.2]
    have hle : r n ≤ N (1 - st.val) := by
      rw [hNrem]
      have := hsum (n + 1)
      rw [Finset.sum_range_succ] at this
      linarith
    obtain ⟨f, hf, h1f, hf1, hNf⟩ :=
      exists_idempotent_of_rank_eq hsim hreg hinj hdf hnotArt hrem (hr0 n) hle
    have hSf : st.val * f = 0 := by
      rw [← h1f, ← mul_assoc, mul_sub, mul_one, st.property.1.eq, sub_self, zero_mul]
    have hfS : f * st.val = 0 := by
      rw [← hf1, mul_assoc, sub_mul, one_mul, st.property.1.eq, sub_self, mul_zero]
    have hsum_idem : IsIdempotentElem (st.val + f) :=
      st.property.1.add hf (by rw [hSf, hfS, add_zero])
    have hNsum : N (st.val + f) = ∑ i ∈ Finset.range (n + 1), r i := by
      rw [N.add_of_orthogonal st.property.1 hf hSf hfS, st.property.2, hNf, Finset.sum_range_succ]
    exact ⟨⟨f, ⟨st.val + f, hsum_idem, hNsum⟩⟩, rfl, hf, h1f, hf1, hNf⟩
  choose stepFn hstepSpec using hstep
  let Sseq : ∀ n : ℕ, State n :=
    Nat.rec ⟨0, IsIdempotentElem.zero, by simp⟩ (fun n st => (stepFn n st).2)
  let e : ℕ → R := fun n => (stepFn n (Sseq n)).1
  have hsucc : ∀ n, (Sseq (n + 1)).val = (Sseq n).val + e n := fun n =>
    (hstepSpec n (Sseq n)).1
  have he_idem : ∀ n, IsIdempotentElem (e n) := fun n => (hstepSpec n (Sseq n)).2.1
  have h1e : ∀ n, (1 - (Sseq n).val) * e n = e n := fun n => (hstepSpec n (Sseq n)).2.2.1
  have he1 : ∀ n, e n * (1 - (Sseq n).val) = e n := fun n => (hstepSpec n (Sseq n)).2.2.2.1
  have hNe : ∀ n, N (e n) = r n := fun n => (hstepSpec n (Sseq n)).2.2.2.2
  have hSe_zero : ∀ n, (Sseq n).val * e n = 0 ∧ e n * (Sseq n).val = 0 := fun n =>
    ⟨by rw [← h1e n, ← mul_assoc, mul_sub, mul_one, (Sseq n).property.1.eq, sub_self, zero_mul],
     by rw [← he1 n, mul_assoc, sub_mul, one_mul, (Sseq n).property.1.eq, sub_self, mul_zero]⟩
  have he_under : ∀ i j, i < j → e i * (Sseq j).val = e i ∧ (Sseq j).val * e i = e i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base =>
      rw [hsucc i]
      exact ⟨by rw [mul_add, (hSe_zero i).2, (he_idem i).eq, zero_add],
        by rw [add_mul, (hSe_zero i).1, (he_idem i).eq, zero_add]⟩
    | succ j _ ih =>
      have h1 : e i * e j = 0 := by rw [← ih.1, mul_assoc, (hSe_zero j).1, mul_zero]
      have h2 : e j * e i = 0 := by rw [← ih.2, ← mul_assoc, (hSe_zero j).2, zero_mul]
      rw [hsucc j]
      exact ⟨by rw [mul_add, ih.1, h1, add_zero], by rw [add_mul, ih.2, h2, add_zero]⟩
  refine ⟨e, ⟨he_idem, fun i j hij => ?_⟩, hNe⟩
  rcases lt_or_gt_of_ne hij with h | h
  · rw [← (he_under i j h).1, mul_assoc, (hSe_zero j).1, mul_zero]
  · rw [← (he_under j i h).2, ← mul_assoc, (hSe_zero i).2, zero_mul]

/-- Existence of a pairwise orthogonal sequence of idempotents with prescribed rational ranks
whose partial sums are `≤ 1`. -/
theorem exists_orthogonal_seq_rat (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    (hnotArt : ¬ IsArtinianRing R) (r : ℕ → ℚ) (hr0 : ∀ n, 0 ≤ r n)
    (hsum : ∀ n, (∑ i ∈ Finset.range n, (r i : ℝ)) ≤ 1) :
    ∃ e : ℕ → R, OrthogonalIdempotents e ∧ ∀ n, rankFunction hsim hreg hinj hdf (e n) = (r n : ℝ) :=
  exists_orthogonal_seq hsim hreg hinj hdf hnotArt (fun n => (r n : ℝ))
    (fun n => by exact_mod_cast hr0 n) hsum

/-- **Column vanishing**: if `e : ℕ → R` is an orthogonal sequence of idempotents of total rank
`1`, then any `z : R` with `e n * z = 0` for all `n` must be `0`. -/
theorem eq_zero_of_orthogonal_mul_left (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    {e : ℕ → R} (he : OrthogonalIdempotents e)
    (hsum : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, rankFunction hsim hreg hinj hdf (e i))
      Filter.atTop (nhds 1))
    {z : R} (hz : ∀ n, e n * z = 0) : z = 0 := by
  let N := rankFunction hsim hreg hinj hdf
  have hle : ∀ n, N z ≤ 1 - ∑ i ∈ Finset.range n, N (e i) := by
    intro n
    let F := ∑ i ∈ Finset.range n, e i
    have hF := rank_sum_orthogonal N (Finset.range n) e (fun i _ => he.idem i)
      (fun i _ j _ hij => he.ortho hij)
    have hFz : F * z = 0 := by
      dsimp [F]; rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun i _ => hz i
    have h1z : (1 - F) * z = z := by rw [sub_mul, one_mul, hFz, sub_zero]
    have hN1F : N (1 - F) = 1 - N F := by
      rw [N.sub_of_le hF.1 IsIdempotentElem.one (mul_one _) (one_mul _), N.map_one]
    calc N z = N ((1 - F) * z) := by rw [h1z]
      _ ≤ N (1 - F) := N.mul_le_left _ _
      _ = 1 - ∑ i ∈ Finset.range n, N (e i) := by rw [hN1F, hF.2]
  have hlim : Filter.Tendsto (fun n => 1 - ∑ i ∈ Finset.range n, N (e i))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum
  have hz0 : N z ≤ 0 := ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨0, fun n _ => hle n⟩)
  exact rankFunction_isRankFunction hsim hreg hinj hdf z (le_antisymm hz0 (N.nonneg z))

/-- **Row vanishing**: if `e : ℕ → R` is an orthogonal sequence of idempotents of total rank `1`,
then any `z : R` with `z * e n = 0` for all `n` must be `0`. -/
theorem eq_zero_of_orthogonal_mul_right (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R)
    {e : ℕ → R} (he : OrthogonalIdempotents e)
    (hsum : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, rankFunction hsim hreg hinj hdf (e i))
      Filter.atTop (nhds 1))
    {z : R} (hz : ∀ n, z * e n = 0) : z = 0 := by
  let N := rankFunction hsim hreg hinj hdf
  have hle : ∀ n, N z ≤ 1 - ∑ i ∈ Finset.range n, N (e i) := by
    intro n
    let F := ∑ i ∈ Finset.range n, e i
    have hF := rank_sum_orthogonal N (Finset.range n) e (fun i _ => he.idem i)
      (fun i _ j _ hij => he.ortho hij)
    have hzF : z * F = 0 := by
      dsimp [F]; rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun i _ => hz i
    have hz1 : z * (1 - F) = z := by rw [mul_sub, mul_one, hzF, sub_zero]
    have hN1F : N (1 - F) = 1 - N F := by
      rw [N.sub_of_le hF.1 IsIdempotentElem.one (mul_one _) (one_mul _), N.map_one]
    calc N z = N (z * (1 - F)) := by rw [hz1]
      _ ≤ N (1 - F) := N.mul_le_right _ _
      _ = 1 - ∑ i ∈ Finset.range n, N (e i) := by rw [hN1F, hF.2]
  have hlim : Filter.Tendsto (fun n => 1 - ∑ i ∈ Finset.range n, N (e i))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum
  have hz0 : N z ≤ 0 := ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨0, fun n _ => hle n⟩)
  exact rankFunction_isRankFunction hsim hreg hinj hdf z (le_antisymm hz0 (N.nonneg z))

end DartLean.SimpleRegularRank
