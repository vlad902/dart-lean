module

public import DartLean.Slop.Rings.R_100243.NoetherianWitness
public import DartLean.Slop.Matrix.Compressible

/-! # Compressibility is not preserved by (noncommutative) `I`-adic completion

`T = T₂(K[X])` (`T2`, upper triangular `2 × 2` matrices over `K[X]`, `K` a field) is
**compressible** (`P_144_T2`): since `K[X]` is a domain, an idempotent `E ≠ 1` of `T` is `0`,
`[[1, β], [0, 0]]` or `[[0, β], [0, 1]]`, and for each of these every compression `E r E` is a
central scalar times `E` (`corner_scalar`), so `Z(ETE) ⊆ ETE = E Z(T) E`.

For the two-sided ideal `I = [[0, K[X]], [0, (X)]]` the completion is
`T̂ ≅ [[K[X], K⟦X⟧], [0, K⟦X⟧]]`: the two diagonal blocks are completed *differently*. Its centre
is `K[X]` (acting diagonally), while the corner at `ê = E₂₂` is `K⟦X⟧`. The element
`ŵ = Σ Xⁱ` in the `(1,1)` slot (`wHat`) lies in `Z(ê T̂ ê)` (`wHat_mem_cornerCenter`), but not in
`ê Z(T̂) ê` (`wHat_not_mem_centerCorner`): a central `ẑ` has a fixed polynomial `a` as
`(0,0)`-entry, commuting with `E₁₂` forces its `(1,1)`-entry to agree with `a` mod `Xⁿ⁻¹` at
level `n`, and `ê ẑ ê = ŵ` would give `a ≡ Σ_{i<n} Xⁱ (mod Xⁿ⁻¹)` for every `n`. Everything is
checked level by level; the isomorphism `T̂ ≅ [[K[X], K⟦X⟧], [0, K⟦X⟧]]` is never built. -/

@[expose] public section

open Polynomial

namespace DartLean

namespace R_100243

universe u

variable {K : Type u} [Field K]

theorem alg00 (c : K[X]) : (algebraMap K[X] (T2 K) c).val 0 0 = c := by
  rw [Subalgebra.coe_algebraMap, Matrix.algebraMap_matrix_apply]; simp

theorem alg01 (c : K[X]) : (algebraMap K[X] (T2 K) c).val 0 1 = 0 := by
  rw [Subalgebra.coe_algebraMap, Matrix.algebraMap_matrix_apply]; simp

theorem alg11 (c : K[X]) : (algebraMap K[X] (T2 K) c).val 1 1 = c := by
  rw [Subalgebra.coe_algebraMap, Matrix.algebraMap_matrix_apply]; simp

theorem one00 : (1 : T2 K).val 0 0 = 1 := rfl
theorem one01 : (1 : T2 K).val 0 1 = 0 := rfl
theorem one11 : (1 : T2 K).val 1 1 = 1 := rfl

/-- Every compression by an idempotent `E ≠ 1` of `T₂(K[X])` is a central scalar multiple of
`E`. -/
theorem corner_scalar {E : T2 K} (hE : IsIdempotentElem E) (hE1 : E ≠ 1) (r : T2 K) :
    ∃ c : K[X], E * r * E = algebraMap K[X] (T2 K) c * E := by
  have h00 : E.val 0 0 * E.val 0 0 = E.val 0 0 := by rw [← mul00, hE.eq]
  have h11 : E.val 1 1 * E.val 1 1 = E.val 1 1 := by rw [← mul11, hE.eq]
  have h01 : E.val 0 0 * E.val 0 1 + E.val 0 1 * E.val 1 1 = E.val 0 1 := by rw [← mul01, hE.eq]
  rcases (IsIdempotentElem.iff_eq_zero_or_one.mp h00) with ha | ha <;>
    rcases (IsIdempotentElem.iff_eq_zero_or_one.mp h11) with hd | hd
  · refine ⟨0, ext' ?_ ?_ ?_⟩
    · simp only [mul00, alg00, ha]; ring
    · have hb : E.val 0 1 = 0 := by rw [ha, hd] at h01; simpa using h01.symm
      simp only [mul01, mul00, alg00, alg01, ha, hd, hb]; ring
    · simp only [mul11, alg11, hd]; ring
  · refine ⟨r.val 1 1, ext' ?_ ?_ ?_⟩
    · simp only [mul00, alg00, ha]; ring
    · simp only [mul01, mul00, alg00, alg01, ha, hd]; ring
    · simp only [mul11, alg11, hd]; ring
  · refine ⟨r.val 0 0, ext' ?_ ?_ ?_⟩
    · simp only [mul00, alg00, ha]; ring
    · simp only [mul01, mul00, alg00, alg01, ha, hd]; ring
    · simp only [mul11, alg11, hd]; ring
  · exfalso
    refine hE1 (ext' (by rw [ha, one00]) ?_ (by rw [hd, one11]))
    rw [ha, hd, one_mul, mul_one] at h01
    rw [one01]
    have : E.val 0 1 + E.val 0 1 - E.val 0 1 = E.val 0 1 - E.val 0 1 := by rw [h01]
    simpa using this

/-- **`T₂(K[X])` is compressible.** -/
theorem P_144_T2 : P_144 (T2 K) := by
  intro E hE
  refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter hE)
  rintro x ⟨⟨r, rfl⟩, hx⟩
  by_cases hE1 : E = 1
  · subst hE1
    refine ⟨1 * r * 1, ?_, by simp⟩
    rw [Semigroup.mem_center_iff]
    intro g
    have := hx (1 * g * 1) ⟨g, rfl⟩
    simp only [mul_one, one_mul] at this ⊢
    exact this.symm
  · obtain ⟨c, hc⟩ := corner_scalar hE hE1 r
    refine ⟨algebraMap K[X] (T2 K) c, ?_, ?_⟩
    · rw [Semigroup.mem_center_iff]
      intro g
      exact (Algebra.commutes c g).symm
    · change E * algebraMap K[X] (T2 K) c * E = E * r * E
      rw [hc, ← Algebra.commutes c E, mul_assoc, hE.eq]

open _root_.NCAdicCompletion

section Generic

variable {R : Type*} [Ring R] (J : Ideal R) [J.IsTwoSided]

private theorem ofCauchy_mul_corner (a : R) (C : ℕ → R) (hC : ∀ m n, m ≤ n → C n - C m ∈ J ^ m)
    (hcomm : ∀ n ρ, C n * (a * ρ * a) = a * ρ * a * C n) (y : NCAdicCompletion J R) :
    Chain.ofCauchy J C hC * (ofRingHom J a * y * ofRingHom J a) =
      ofRingHom J a * y * ofRingHom J a * Chain.ofCauchy J C hC := by
  ext n
  obtain ⟨ρ, hρ⟩ := Ideal.Quotient.mk_surjective (y.val n)
  simp only [val_mul]
  change Ideal.Quotient.mk _ (C n) * (Ideal.Quotient.mk _ a * y.val n * Ideal.Quotient.mk _ a) =
    Ideal.Quotient.mk _ a * y.val n * Ideal.Quotient.mk _ a *
      Ideal.Quotient.mk (J ^ n • ⊤ : Ideal R) (C n)
  rw [← hρ]
  simp only [← map_mul]
  rw [hcomm]

omit [J.IsTwoSided] in
private theorem val_ofRingHom_mul (a : R) (z : NCAdicCompletion J R) {n : ℕ} {ζ : R}
    (hζ : Ideal.Quotient.mk _ ζ = z.val n) :
    (ofRingHom J a * z).val n = Ideal.Quotient.mk (J ^ n • ⊤ : Ideal R) (a * ζ) := by
  rw [val_mul, ← hζ, map_mul]
  rfl

omit [J.IsTwoSided] in
private theorem val_mul_ofRingHom (a : R) (z : NCAdicCompletion J R) {n : ℕ} {ζ : R}
    (hζ : Ideal.Quotient.mk _ ζ = z.val n) :
    (z * ofRingHom J a).val n = Ideal.Quotient.mk (J ^ n • ⊤ : Ideal R) (ζ * a) := by
  rw [val_mul, ← hζ, map_mul]
  rfl

end Generic

/-- The diagonal element `[[0, 0], [0, p]]`. -/
noncomputable def diag1 (p : K[X]) : T2 K := ⟨!![0, 0; 0, p], rfl⟩

@[simp] theorem diag1_00 (p : K[X]) : (diag1 p).val 0 0 = 0 := rfl
@[simp] theorem diag1_01 (p : K[X]) : (diag1 p).val 0 1 = 0 := rfl
@[simp] theorem diag1_11 (p : K[X]) : (diag1 p).val 1 1 = p := rfl

/-- The corner idempotent `E₂₂ = [[0, 0], [0, 1]]`. -/
noncomputable def f : T2 K := diag1 1

theorem f_idem : IsIdempotentElem (f : T2 K) :=
  ext' (by rw [mul00]; simp [f]) (by rw [mul01]; simp [f]) (by rw [mul11]; simp [f])

theorem f_diag1_f (p : K[X]) : f * diag1 p * f = diag1 p :=
  ext' (by rw [mul00, mul00]; simp [f]) (by rw [mul01, mul01, mul00]; simp [f])
    (by rw [mul11, mul11]; simp [f])

theorem diag1_mem_pow : ∀ k : ℕ, diag1 (X ^ k : K[X]) ∈ (I : Ideal (T2 K)) ^ k
  | 0 => by rw [pow_zero, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | k + 1 => by
    have h : diag1 (X ^ (k + 1) : K[X]) = diag1 (X ^ k) * dX := by
      refine ext' ?_ ?_ ?_
      · rw [mul00]; simp
      · rw [mul01]; simp [dX]
      · rw [mul11]; simp [dX, pow_succ]
    rw [h, Submodule.pow_succ]
    exact Submodule.mul_mem_mul (diag1_mem_pow k) ⟨rfl, by simp [dX]⟩

theorem diag1_sub (p q : K[X]) : diag1 (p - q) = diag1 p - diag1 q :=
  ext' (by simp) (by simp) (by simp)

/-- The partial sums `Σ_{i < n} Xⁱ`. -/
noncomputable def ssum (n : ℕ) : K[X] := ∑ i ∈ Finset.range n, X ^ i

theorem diag_cauchy :
    ∀ m n, m ≤ n → diag1 (ssum n : K[X]) - diag1 (ssum m) ∈ (I : Ideal (T2 K)) ^ m := by
  refine Chain.cauchy_of_succ (I := (I : Ideal (T2 K))) fun k ↦ ?_
  rw [← diag1_sub, ssum, ssum, Finset.sum_range_succ, add_sub_cancel_left]
  exact diag1_mem_pow k

/-- `ŵ = Σ Xⁱ` in the `(1,1)` slot of the completion. -/
noncomputable def wHat : NCAdicCompletion (I : Ideal (T2 K)) (T2 K) :=
  Chain.ofCauchy _ (fun n ↦ diag1 (ssum n)) diag_cauchy

theorem diag1_comm_corner (p : K[X]) (ρ : T2 K) :
    diag1 p * (f * ρ * f) = f * ρ * f * diag1 p :=
  ext' (by simp only [mul00]; simp [f]) (by simp only [mul01, mul00, mul11]; simp [f])
    (by simp only [mul11]; simp [f]; ring)

theorem wHat_mem_cornerCenter :
    wHat ∈ cornerCenter (ofRingHom (I : Ideal (T2 K)) f) := by
  rw [cornerCenter, Set.mem_ofPred_eq]
  refine ⟨⟨wHat, Chain.ofRingHom_mul_ofCauchy_mul _ _ _ _ _ fun n ↦ f_diag1_f _⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact ofCauchy_mul_corner (I : Ideal (T2 K)) f (fun n ↦ diag1 (ssum n)) diag_cauchy
    (fun n ρ ↦ diag1_comm_corner (ssum n) ρ) y

theorem ofRingHom_val (r : T2 K) (n : ℕ) :
    (ofRingHom (I : Ideal (T2 K)) r).val n = Ideal.Quotient.mk _ r :=
  rfl

theorem wHat_val (n : ℕ) :
    (wHat (K := K)).val n = Ideal.Quotient.mk _ (diag1 (ssum n)) :=
  rfl

theorem coeff_ssum {d n : ℕ} (hd : d < n) : (ssum n : K[X]).coeff d = 1 := by
  rw [ssum, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range.mpr hd]

theorem wHat_not_mem_centerCorner :
    wHat ∉ centerCorner (ofRingHom (I : Ideal (T2 K)) f) := by
  rw [centerCorner, Set.mem_image]
  rintro ⟨z, hz, hze⟩
  rw [Semigroup.mem_center_iff] at hz
  obtain ⟨ζ₁, h₁⟩ := Ideal.Quotient.mk_surjective (z.val 1)
  set a := ζ₁.val 0 0
  obtain ⟨m, hm⟩ : ∃ m, m = a.natDegree + 2 := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ := Ideal.Quotient.mk_surjective (z.val (m + 1))
  -- the `(0,0)`-entry is constant along the tower
  have ha : ζ.val 0 0 = a := by
    have h := (Chain.mk_eq_mk_iff (I : Ideal (T2 K)) (n := 1) (a := ζ) (b := ζ₁)).mp
      (by rw [h₁, ← z.property (show 1 ≤ m + 1 by omega), ← hζ]; rfl)
    rw [Submodule.pow_one] at h
    have h' := h.1
    rw [Subalgebra.coe_sub, Matrix.sub_apply] at h'
    exact sub_eq_zero.mp h'
  -- commuting with `E₁₂`
  have hc := (val_ofRingHom_mul (I : Ideal (T2 K)) (off 1) z hζ).symm.trans
    ((congrArg (fun y ↦ y.val (m + 1)) (hz (ofRingHom (I : Ideal (T2 K)) (off 1)))).trans
      (val_mul_ofRingHom (I : Ideal (T2 K)) (off 1) z hζ))
  have h1 := (pow_succ_le_J m ((Chain.mk_eq_mk_iff (I : Ideal (T2 K)) (n := m + 1)
    (a := off 1 * ζ) (b := ζ * off 1)).mp hc)).2.1
  rw [Subalgebra.coe_sub, Matrix.sub_apply, mul01, mul01] at h1
  simp only [off00, off01, off11] at h1
  -- the corner equation
  have hz' : z.val (m + 1) = (ofRingHom (I : Ideal (T2 K)) ζ).val (m + 1) := by
    rw [ofRingHom_val, hζ]
  have he : (ofRingHom (I : Ideal (T2 K)) (f * ζ * f)).val (m + 1) = wHat.val (m + 1) := by
    have := congrArg (fun w => w.val (m + 1)) hze
    simp only [val_mul, hz'] at this
    simp only [RingHom.map_mul (ofRingHom (I : Ideal (T2 K))), val_mul]
    exact this
  have h2 := (pow_succ_le_J m ((Chain.mk_eq_mk_iff (I : Ideal (T2 K)) (n := m + 1)
    (a := f * ζ * f) (b := diag1 (ssum (m + 1)))).mp he)).2.2
  rw [Subalgebra.coe_sub, Matrix.sub_apply, mul11, mul11] at h2
  simp only [f, diag1_11, one_mul, mul_one] at h2
  -- combine: `Xᵐ ∣ a - Σ_{i ≤ m} Xⁱ`
  have h3 : (X : K[X]) ^ m ∣ a - ssum (m + 1) := by
    have e : a - ssum (m + 1) = -(0 * ζ.val 0 1 + 1 * ζ.val 1 1 - (ζ.val 0 0 * 1 + ζ.val 0 1 * 0)) +
        (ζ.val 1 1 - ssum (m + 1)) := by rw [ha]; ring
    rw [e]
    exact dvd_add (dvd_neg.mpr h1) ((pow_dvd_pow X (Nat.le_succ m)).trans h2)
  have hco := (Polynomial.X_pow_dvd_iff.mp h3) (a.natDegree + 1) (by omega)
  rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (by omega), coeff_ssum (by omega)] at hco
  simp at hco

/-- **The completion of `T₂(K[X])` at `I` is not compressible**, at the idempotent `E₂₂`. -/
theorem not_P_144_completion : ¬ P_144 (NCAdicCompletion (I : Ideal (T2 K)) (T2 K)) := by
  intro h
  have := h _ (f_idem.map (ofRingHom (I : Ideal (T2 K))))
  exact wHat_not_mem_centerCorner (this ▸ wHat_mem_cornerCenter)

end R_100243

end DartLean
