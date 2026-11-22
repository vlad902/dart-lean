module

public import DartLean.Slop.Rings.R_169.P_64
public import DartLean.Slop.Rings.R_169.P_86
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_169

/-! # Structure of Kerr's ring `R_169 = T/I` through the map `F : R_169 → D`

Kerr's `f : T → D` kills `I`, so it descends to `F : R_169 → D = ℚ[u, xᵢ, yᵢ]`, a ring hom into a
**domain** whose kernel is exactly the one-dimensional ideal `ℚ·γ` (`F_eq_zero_iff`, which is
Kerr's `P₂` basis lemma).  Together with the augmentation `ε : R_169 → ℚ` (constant term) and
`r·γ = ε(r)·γ` (`mul_γ`) this is all the structure the property proofs for `R_169` use:

* `R_169 / ℚγ ≅ F(R_169) ⊆ D` is a domain whose units are the nonzero constants, so `r` is a unit
  as soon as `F r` is (`isUnit_of_isUnit_F`);
* every element of `ℚγ` is `κ c · γ` with `κ : ℚ → R_169` the scalars (`mem_span_γ`), and `γ² = 0`.
-/

/-- `γ₀₀²` lies in `P₄`: `γ₀₀ ∈ P` and `P` is an ideal, and `γ₀₀` is homogeneous of degree `2`. -/
theorem γ_sq_mem_Pcomp : γ_169 0 0 ^ 2 ∈ Pcomp_169 4 := by
  refine ⟨?_, ?_⟩
  · rw [sq]
    exact Ideal.mul_mem_left _ _ (γ_169_mem 0 0)
  · rw [sq]
    exact (γ_isHomogeneous 0 0).mul (γ_isHomogeneous 0 0)

/-- **`γ² = 0` in `R_169`**: `γ₀₀²` is homogeneous of degree `4 ≥ 3`, and all of `P` in degrees
`≥ 3` is killed by Kerr's ideal `I`. -/
theorem γ_R169_sq : (γ_R169 : R_169) ^ 2 = 0 := by
  rw [γ_R169, ← map_pow]
  exact π_169_Pcomp (by norm_num) γ_sq_mem_Pcomp

/-- `F : R_169 → D`, induced by Kerr's `f` (which kills `I ⊆ P = ker f`). -/
noncomputable def F : R_169 →+* D_169 :=
  Ideal.Quotient.lift I_169 (f_169 : T169sub →+* D_169) fun p hp => by
    have : (f_169 : T169sub →+* D_169) p = 0 := I_169_le_Pker_169 hp
    exact this

@[simp] theorem F_π (q : T169sub) : F (π_169 q) = f_169 q := rfl

/-- The augmentation `ε : R_169 → ℚ` (constant term). -/
noncomputable def ε : R_169 →+* ℚ :=
  Ideal.Quotient.lift I_169 (constantCoeff : T169sub →+* ℚ) fun _ hp =>
    RingHom.mem_ker.mp (I_169_le_ker_constantCoeff hp)

@[simp] theorem ε_π (q : T169sub) : ε (π_169 q) = constantCoeff q := rfl

/-- The scalars `κ : ℚ → R_169`. -/
noncomputable def κ : ℚ →+* R_169 := π_169.comp C

theorem κ_apply (c : ℚ) : κ c = π_169 (C c) := rfl

@[simp] theorem ε_κ (c : ℚ) : ε (κ c) = c := by simp [κ_apply]

@[simp] theorem F_κ (c : ℚ) : F (κ c) = C c := by
  rw [κ_apply, F_π, f_169, aeval_C, MvPolynomial.algebraMap_eq]

theorem constantCoeff_f_169 (q : T169sub) : constantCoeff (f_169 q) = constantCoeff q := by
  have h : (constantCoeff : D_169 →+* ℚ).comp (f_169 : T169sub →+* D_169)
      = (constantCoeff : T169sub →+* ℚ) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun v => ?_)
    · simp [f_169]
    · cases v <;> simp [f_169, sub_169]
  exact congrArg (fun φ : T169sub →+* ℚ => φ q) h

/-- `ε` is the constant term of `F`. -/
theorem ε_eq (r : R_169) : ε r = constantCoeff (F r) := by
  obtain ⟨q, rfl⟩ := π_169_surjective r
  rw [ε_π, F_π, constantCoeff_f_169]

theorem F_b (i : ℕ) : F (π_169 (X (.b i))) = X (.x i) := by simp
theorem F_c (i : ℕ) : F (π_169 (X (.c i))) = X (.y i) := by simp
theorem ε_b (i : ℕ) : ε (π_169 (X (.b i))) = 0 := by simp
theorem ε_c (i : ℕ) : ε (π_169 (X (.c i))) = 0 := by simp

/-- **`ker F = ℚγ`** (Kerr's `P₂` basis lemma). -/
theorem F_eq_zero_iff (r : R_169) : F r = 0 ↔ r ∈ Ideal.span ({γ_R169} : Set R_169) := by
  obtain ⟨q, rfl⟩ := π_169_surjective r
  rw [mem_span_γ_iff, F_π]
  exact Iff.rfl

theorem ker_F : RingHom.ker F = Ideal.span ({γ_R169} : Set R_169) := by
  ext r; rw [RingHom.mem_ker, F_eq_zero_iff]

instance isPrime_span_γ : (Ideal.span ({γ_R169} : Set R_169)).IsPrime := by
  rw [← ker_F]; exact RingHom.ker_isPrime F

/-- `r · γ = ε(r) · γ`. -/
theorem mul_γ (r : R_169) : r * γ_R169 = κ (ε r) * γ_R169 := by
  obtain ⟨q, rfl⟩ := π_169_surjective r
  exact π_mul_γ q

theorem γ_mul (r : R_169) : γ_R169 * r = κ (ε r) * γ_R169 := by
  rw [mul_comm, mul_γ]

theorem ε_γ : ε γ_R169 = 0 := by simp [γ_R169, γ_169]

theorem F_γ : F γ_R169 = 0 := (F_eq_zero_iff _).mpr (Ideal.subset_span rfl)

theorem γ_mul_γ : γ_R169 * γ_R169 = 0 := by rw [← sq]; exact γ_R169_sq

/-- Elements of `ℚγ` are the `κ c · γ`. -/
theorem mem_span_γ {r : R_169} : r ∈ Ideal.span ({γ_R169} : Set R_169) ↔ ∃ c, r = κ c * γ_R169 := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp h
    exact ⟨ε a, mul_γ a⟩
  · rintro ⟨c, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

theorem κ_mul_γ_eq_zero {c : ℚ} (h : κ c * γ_R169 = 0) : c = 0 := by
  by_contra hc
  apply γ_R169_ne_zero
  have := congrArg (κ c⁻¹ * ·) h
  simp only [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at this
  exact this

theorem ε_eq_zero_of_mem_span {r : R_169} (h : r ∈ Ideal.span ({γ_R169} : Set R_169)) :
    ε r = 0 := by
  obtain ⟨c, rfl⟩ := mem_span_γ.mp h
  rw [map_mul, ε_γ, mul_zero]

theorem mul_eq_zero_of_mem_span {r s : R_169} (hr : r ∈ Ideal.span ({γ_R169} : Set R_169))
    (hs : s ∈ Ideal.span ({γ_R169} : Set R_169)) : r * s = 0 := by
  obtain ⟨c, rfl⟩ := mem_span_γ.mp hr
  rw [mul_assoc, γ_mul, ε_eq_zero_of_mem_span hs, map_zero, zero_mul, mul_zero]

theorem isNilpotent_of_mem_span {r : R_169} (h : r ∈ Ideal.span ({γ_R169} : Set R_169)) :
    IsNilpotent r := ⟨2, by rw [sq]; exact mul_eq_zero_of_mem_span h h⟩

theorem F_ne_zero_of_not_isNilpotent {r : R_169} (h : ¬ IsNilpotent r) : F r ≠ 0 :=
  fun h0 => h (isNilpotent_of_mem_span ((F_eq_zero_iff r).mp h0))

/-- If `F r = c ≠ 0` is a nonzero constant then `r` is a unit (`r ∈ c + ℚγ`). -/
theorem isUnit_of_F_eq_C {r : R_169} {c : ℚ} (h : F r = C c) (hc : c ≠ 0) : IsUnit r := by
  have hmem : r - κ c ∈ Ideal.span ({γ_R169} : Set R_169) := by
    rw [← F_eq_zero_iff, map_sub, h, F_κ, sub_self]
  have hu : IsUnit (κ c) := (IsUnit.mk0 c hc).map κ
  have := (isNilpotent_of_mem_span hmem).isUnit_add_left_of_commute hu (Commute.all _ _)
  simpa using this

theorem isUnit_of_isUnit_F {r : R_169} (h : IsUnit (F r)) : IsUnit r := by
  obtain ⟨c, hc, hrc⟩ := isUnit_iff_eq_C_of_isReduced.mp h
  exact isUnit_of_F_eq_C hrc hc.ne_zero

/-- In `D`, `X v * p` is never a constant unless `p = 0` (degree count). -/
theorem X_mul_eq_C {v : VarD169} {p : D_169} {c : ℚ} (h : X v * p = C c) : p = 0 := by
  by_contra hp
  have h1 := totalDegree_mul_of_isDomain (X_ne_zero v) hp
  rw [h, totalDegree_C, totalDegree_X] at h1
  omega

theorem X_mul_ne_one {v : VarD169} (p : D_169) : X v * p ≠ 1 := by
  intro h
  have h0 := X_mul_eq_C (c := 1) (by rw [h, C_1])
  rw [h0, mul_zero] at h
  exact zero_ne_one h

/-- **`γ ∉ R·bᵢ`**: `γ = bᵢ r` forces `F r = 0`, so `r ∈ ℚγ` and `bᵢ r = ε(bᵢ)·(…) = 0`. -/
theorem γ_notMem_span_b (i : ℕ) : γ_R169 ∉ Ideal.span ({π_169 (X (.b i))} : Set R_169) := by
  intro h
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h
  have hF : F r = 0 := by
    have := congrArg F hr
    rw [map_mul, F_γ, F_b] at this
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · exact absurd h' (X_ne_zero _)
  obtain ⟨c, rfl⟩ := mem_span_γ.mp ((F_eq_zero_iff r).mp hF)
  rw [mul_assoc, γ_mul, ε_b, map_zero, zero_mul, mul_zero] at hr
  exact γ_R169_ne_zero hr.symm

/-- **Every countable commutative `ℚ`-algebra is a homomorphic image of `R_169`** (through
`Φ_169 : R_169 ↠ ℚ[x₀, x₁, …]`). -/
theorem exists_surjective (A : Type*) [CommRing A] [Algebra ℚ A] [Countable A] [Nonempty A] :
    ∃ f : R_169 →+* A, Function.Surjective f := by
  obtain ⟨g, hg⟩ := exists_surjective_nat A
  refine ⟨(MvPolynomial.aeval g : MvPolynomial ℕ ℚ →ₐ[ℚ] A).toRingHom.comp Φ_169, fun a => ?_⟩
  obtain ⟨n, rfl⟩ := hg a
  obtain ⟨r, hr⟩ := Φ_169_surjective (X n)
  exact ⟨r, by simp [hr]⟩

end R_169

/-! ## The ideals `(bᵢ)` and `ℚγ` of `RING_000169` are disjoint -/

namespace R_169

theorem b_ne_zero (i : ℕ) : π_169 (X (.b i)) ≠ 0 := by
  intro h
  have := congrArg F h
  rw [F_b, map_zero] at this
  exact X_ne_zero _ this

theorem span_b_inf_span_γ (i : ℕ) :
    Ideal.span ({π_169 (X (.b i))} : Set R_169) ⊓ Ideal.span ({γ_R169} : Set R_169) = ⊥ := by
  rcases isAtom_span_γ.le_iff.mp (inf_le_right :
      Ideal.span ({π_169 (X (.b i))} : Set R_169) ⊓ Ideal.span ({γ_R169} : Set R_169) ≤ _)
    with h | h
  · exact h
  · exact absurd (h ▸ inf_le_left : Ideal.span ({γ_R169} : Set R_169) ≤ _ )
      (fun hle => γ_notMem_span_b i (hle (Ideal.subset_span rfl)))

end R_169

end DartLean
