module

public import DartLean.Slop.Rings.R_100231.QZeroReduction

@[expose] public section

/-! # Roitman's lifting construction: `A = B[Z, f/Zⁿ : f ∈ I, deg f ≥ 2n]`

Section 2 of M. Roitman, *On Mori domains and commutative rings with CC¹ II*, J. Pure Appl.
Algebra **61** (1989) 53–77.  Let `B` be a polynomial ring over a field and `I ⊆ B` an ideal with
`B_{≥3} ⊆ I ⊆ B_{≥2}`.  Inside `E = B[Z, Z⁻¹]` (weights `deg + 2·(Z-degree)`),

`A = {x ∈ E : x has weight ≥ 0 and x.coeff (-1) ∈ I}`

(Roitman's Lemma 2.3: the conditions `φ_m(x) ∈ I ∩ B_{≥ -2m}` for `m ≤ -2` are implied by the
weight condition since `B_{≥4} ⊆ I`).  This file proves:

* `mem_A_iff_dvd`: `Zᵏ ∣ x` in `A` iff `Z⁻ᵏ x ∈ A`;
* `Z_dvd_C_iff` (Lemma 2.4): `Z ∣ b` in `A` iff `b ∈ I`, for `b ∈ B`;
* `Z_dvd_or_of_Z_pow_three_dvd` (Lemma 2.6);
* `Z_sq_dvd_iff` (Lemma 2.10): `Z² ∣ y x` iff `y x` has weight `≥ 4` and `(y₀ + y₁z)(x₀ + x₁z) = 0`
  in `(B/I)[z]/(z²)`;
* `cc1_Z_pow` (Lemmas 2.2, 2.11, 1.7): if `(B/I)[z]/(z²)` has `CC¹` then so does every `A/(Zᵐ)`.
-/

namespace DartLean

namespace R_100231

open LaurentPolynomial R_100231 R_100231 MoriCC1

variable {σ K : Type*} [Field K]

/-- An ideal `I` with `B_{≥3} ⊆ I ⊆ B_{≥2}`. -/
structure LiftData (σ K : Type*) [Field K] where
  /-- the ideal -/
  I : Ideal (MvPolynomial σ K)
  ge3 : ∀ f ∈ Bge (σ := σ) (K := K) 3, f ∈ I
  le2 : ∀ f ∈ I, f ∈ Bge (σ := σ) (K := K) 2

variable (D : LiftData σ K)

theorem LiftData.coeff_mem {x : E σ K} (hW : x ∈ W 0) (h1 : x.coeff (-1) ∈ D.I) {j : ℤ}
    (hj : j < 0) : x.coeff j ∈ D.I := by
  rcases eq_or_lt_of_le (show j ≤ -1 by omega) with rfl | hlt
  · exact h1
  · exact D.ge3 _ (Bge_anti (by omega) (hW j))

/-- Roitman's domain `A`. -/
def A : Subring (E σ K) where
  carrier := {x | x ∈ W 0 ∧ x.coeff (-1) ∈ D.I}
  zero_mem' := ⟨zero_mem _, by simp⟩
  one_mem' := ⟨by simpa using C_mem_W_zero (σ := σ) (K := K) 1, by
    rw [show (1 : E σ K) = C 1 from rfl, lcoeff_C]; simp⟩
  add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact D.I.add_mem hx.2 hy.2⟩
  neg_mem' := fun {x} hx => ⟨neg_mem hx.1, by
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]; exact D.I.neg_mem hx.2⟩
  mul_mem' := fun {x y} hx hy => ⟨by simpa using mul_mem_W hx.1 hy.1, by
    refine coeff_mul_mem D.I.toAddSubgroup fun j₁ j₂ hj => ?_
    rcases lt_or_ge j₁ 0 with h | h
    · exact D.I.mul_mem_right _ (D.coeff_mem hx.1 hx.2 h)
    · exact D.I.mul_mem_left _ (D.coeff_mem hy.1 hy.2 (by omega))⟩

variable {D}

theorem mem_A {x : E σ K} : x ∈ A D ↔ x ∈ W 0 ∧ x.coeff (-1) ∈ D.I := Iff.rfl

theorem A_le_W (x : A D) : (x : E σ K) ∈ W 0 := x.property.1

theorem A_coeff_mem (x : A D) {j : ℤ} (hj : j < 0) : (x : E σ K).coeff j ∈ D.I :=
  D.coeff_mem x.property.1 x.property.2 hj

theorem mem_A_toLaurent (f : Polynomial (MvPolynomial σ K)) :
    (Polynomial.toLaurent f : E σ K) ∈ A D :=
  ⟨toLaurent_mem_W_zero f, by rw [coeff_toLaurent_neg f (by omega)]; exact zero_mem _⟩

theorem mem_A_of_W_one {x : E σ K} (hx : x ∈ W 1) : x ∈ A D :=
  ⟨W_anti (by omega) hx, D.ge3 _ (Bge_anti (by omega) (hx (-1)))⟩

variable (D)

/-- The element `Z ∈ A`. -/
noncomputable def Z : A D := ⟨T 1, by
  simpa using mem_A_toLaurent (D := D) (Polynomial.X : Polynomial (MvPolynomial σ K))⟩

/-- `B → A`, `b ↦ b`. -/
noncomputable def ι : MvPolynomial σ K →+* A D :=
  (LaurentPolynomial.C.codRestrict (A D) fun b => by
    simpa using mem_A_toLaurent (D := D) (Polynomial.C b))

variable {D}

@[simp] theorem coe_ι (b : MvPolynomial σ K) : ((ι D b : A D) : E σ K) = C b := rfl

@[simp] theorem coe_Z_pow (k : ℕ) : ((Z D ^ k : A D) : E σ K) = T k := by
  rw [SubmonoidClass.coe_pow]; simp [Z, T_pow]

theorem Z_ne_zero : Z D ≠ 0 := fun h => by
  have := congrArg (fun a : A D => (a : E σ K)) h
  simp only [Z, ZeroMemClass.coe_zero] at this
  exact (isUnit_T (R := MvPolynomial σ K) 1).ne_zero this

/-- `Zᵏ ∣ x` in `A` iff `Z⁻ᵏ x ∈ A`. -/
theorem Z_pow_dvd_iff {k : ℕ} {x : A D} : Z D ^ k ∣ x ↔ T (-(k : ℤ)) * (x : E σ K) ∈ A D := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [Subring.coe_mul, coe_Z_pow, ← mul_assoc, ← T_add]; simp
  · intro h
    refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
    rw [Subring.coe_mul, coe_Z_pow]
    change (x : E σ K) = T k * (T (-(k : ℤ)) * (x : E σ K))
    rw [← mul_assoc, ← T_add]; simp

/-- **Lemma 2.4**: `Z ∣ b` in `A` iff `b ∈ I`. -/
theorem Z_dvd_ι_iff {b : MvPolynomial σ K} : Z D ∣ ι D b ↔ b ∈ D.I := by
  have := Z_pow_dvd_iff (D := D) (k := 1) (x := ι D b)
  rw [pow_one] at this
  rw [this, coe_ι, mem_A]
  have hc : (T (-((1 : ℕ) : ℤ)) * C b : E σ K).coeff (-1) = b := by
    rw [lcoeff_T_mul, lcoeff_C]; simp
  rw [hc]
  constructor
  · exact fun h => h.2
  · intro hb
    refine ⟨fun m => ?_, hb⟩
    rw [lcoeff_T_mul, lcoeff_C]
    split_ifs with hm
    · rw [show m = -1 by omega]; exact Bge_anti (by omega) (D.le2 b hb)
    · exact zero_mem _

theorem mem_W_of_Z_pow_dvd {k : ℕ} {x : A D} (h : Z D ^ k ∣ x) : (x : E σ K) ∈ W (2 * k) := by
  have := (Z_pow_dvd_iff.mp h).1
  rw [T_mul_mem_W_iff] at this
  simpa using this

/-- Bounded `Z`-divisibility of nonzero elements. -/
theorem exists_not_Z_pow_dvd {p : A D} (hp : p ≠ 0) : ∃ j, ¬ Z D ^ j ∣ p := by
  have hp' : (p : E σ K) ≠ 0 := fun h => hp (Subtype.ext h)
  obtain ⟨-, h2⟩ := wt_spec (A_le_W p) hp'
  refine ⟨wt (p : E σ K) + 1, fun h => h2 (W_anti ?_ (mem_W_of_Z_pow_dvd h))⟩
  push_cast; omega

/-- **Lemma 2.6**: `Z³ ∣ x y` implies `Z ∣ x` or `Z ∣ y`. -/
theorem Z_dvd_or_of_Z_pow_three_dvd (x y : A D) (h : Z D ^ 3 ∣ x * y) : Z D ∣ x ∨ Z D ∣ y := by
  by_cases hx : x = 0
  · exact Or.inl (hx ▸ dvd_zero _)
  by_cases hy : y = 0
  · exact Or.inr (hy ▸ dvd_zero _)
  have hx' : (x : E σ K) ≠ 0 := fun h => hx (Subtype.ext h)
  have hy' : (y : E σ K) ≠ 0 := fun h => hy (Subtype.ext h)
  have hW := mem_W_of_Z_pow_dvd h
  rw [Subring.coe_mul, mul_mem_W_iff (A_le_W x) hx' (A_le_W y) hy'] at hW
  have key : ∀ u : A D, (u : E σ K) ≠ 0 → 3 ≤ wt (u : E σ K) → Z D ∣ u := by
    intro u hu h3
    have hu3 : (u : E σ K) ∈ W 3 := W_anti (by omega) (wt_spec (A_le_W u) hu).1
    have := Z_pow_dvd_iff (D := D) (k := 1) (x := u)
    rw [pow_one] at this
    refine this.mpr (mem_A_of_W_one ?_)
    rw [T_mul_mem_W_iff]; simpa using hu3
  push_cast at hW
  rcases le_or_gt 3 (wt (x : E σ K)) with h3 | h3
  · exact Or.inl (key x hx' h3)
  · exact Or.inr (key y hy' (by omega))

/-! ### Lemma 2.10 -/

/-- The pair `(x₀, x₁)` of coefficients of `Z⁰` and `Z¹`. -/
def q (x : E σ K) : MvPolynomial σ K × MvPolynomial σ K := (x.coeff 0, x.coeff 1)

/-- The part `x₀ + x₁ Z`. -/
noncomputable def low (x : E σ K) : E σ K := C (x.coeff 0) + T 1 * C (x.coeff 1)

theorem coeff_low (x : E σ K) (m : ℤ) :
    (low x).coeff m = if m = 0 then x.coeff 0 else if m = 1 then x.coeff 1 else 0 := by
  simp only [low, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, lcoeff_T_mul, lcoeff_C]
  split_ifs <;> first | omega | simp

theorem coeff_sub_low (x : E σ K) (m : ℤ) :
    (x - low x).coeff m = if m = 0 ∨ m = 1 then 0 else x.coeff m := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_low]
  by_cases h0 : m = 0
  · subst h0; simp
  · by_cases h1 : m = 1
    · subst h1; simp
    · simp [h0, h1]

theorem coeff_sub_low_of (x : E σ K) {m : ℤ} (h : m = 0 ∨ m = 1) : (x - low x).coeff m = 0 := by
  rw [coeff_sub_low]; simp [h]

theorem coeff_sub_low_of_not (x : E σ K) {m : ℤ} (h : ¬(m = 0 ∨ m = 1)) :
    (x - low x).coeff m = x.coeff m := by
  rw [coeff_sub_low]; simp only [h, ite_false]

theorem coeff_low_mul_low (x y : E σ K) :
    (low y * low x).coeff 0 = y.coeff 0 * x.coeff 0 ∧
      (low y * low x).coeff 1 = y.coeff 0 * x.coeff 1 + y.coeff 1 * x.coeff 0 := by
  have e : low y * low x = C (y.coeff 0 * x.coeff 0) +
      T 1 * C (y.coeff 0 * x.coeff 1 + y.coeff 1 * x.coeff 0) +
      T 2 * C (y.coeff 1 * x.coeff 1) := by
    simp only [low, map_mul, map_add, show (T 2 : E σ K) = T 1 * T 1 by rw [← T_add]; rfl]
    ring
  rw [e]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, lcoeff_T_mul, lcoeff_C]
  norm_num

/-- `(y x).coeff m ≡ (low y · low x).coeff m (mod I)` for `m ∈ {0, 1}` and `x, y ∈ A`. -/
theorem coeff_mul_sub_low_mem (x y : A D) {m : ℤ} (hm : m = 0 ∨ m = 1) :
    ((y : E σ K) * x).coeff m - (low (y : E σ K) * low (x : E σ K)).coeff m ∈ D.I := by
  set X : E σ K := (x : E σ K); set Y : E σ K := (y : E σ K)
  have e : Y * X - low Y * low X =
      low Y * (X - low X) + (Y - low Y) * low X + (Y - low Y) * (X - low X) := by ring
  have hs : (Y * X).coeff m - (low Y * low X).coeff m = (Y * X - low Y * low X).coeff m := by
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  rw [hs, e]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  -- the three error terms
  have hneg : ∀ (u : A D) j, j < 0 → ((u : E σ K) - low u).coeff j ∈ D.I := fun u j hj => by
    rw [coeff_sub_low_of_not _ (by omega)]; exact A_coeff_mem u hj
  refine D.I.add_mem (D.I.add_mem ?_ ?_) ?_
  · refine coeff_mul_mem D.I.toAddSubgroup fun j₁ j₂ hj => ?_
    rw [coeff_low]
    split_ifs with h1 h2
    · rcases hm with rfl | rfl
      · rw [coeff_sub_low_of _ (by omega)]; simp
      · rw [coeff_sub_low_of _ (by omega)]; simp
    · rcases hm with rfl | rfl
      · exact D.I.mul_mem_left _ (hneg x j₂ (by omega))
      · rw [coeff_sub_low_of _ (by omega)]; simp
    · simp
  · refine coeff_mul_mem D.I.toAddSubgroup fun j₁ j₂ hj => ?_
    rw [coeff_low (X) j₂]
    split_ifs with h1 h2
    · rcases hm with rfl | rfl
      · rw [coeff_sub_low_of _ (by omega)]; simp
      · rw [coeff_sub_low_of _ (by omega)]; simp
    · rcases hm with rfl | rfl
      · exact D.I.mul_mem_right _ (hneg y j₁ (by omega))
      · rw [coeff_sub_low_of _ (by omega)]; simp
    · simp
  · refine coeff_mul_mem D.I.toAddSubgroup fun j₁ j₂ hj => ?_
    by_cases h1 : j₁ = 0 ∨ j₁ = 1
    · rw [coeff_sub_low_of Y h1]; simp
    by_cases h2 : j₂ = 0 ∨ j₂ = 1
    · rw [coeff_sub_low_of X h2]; simp
    rcases lt_or_ge j₁ 0 with h | h
    · exact D.I.mul_mem_right _ (hneg y j₁ h)
    · exact D.I.mul_mem_left _ (hneg x j₂ (by omega))

/-- **Lemma 2.10.** -/
theorem Z_sq_dvd_iff (x y : A D) :
    Z D ^ 2 ∣ y * x ↔ ((y : E σ K) * x ∈ W 4 ∧ QZero D.I (q (y : E σ K)) (q (x : E σ K))) := by
  rw [Z_pow_dvd_iff, mem_A, Subring.coe_mul, T_mul_mem_W_iff, lcoeff_T_mul]
  have e1 : (0 : ℤ) - 2 * -((2 : ℕ) : ℤ) = 4 := by norm_num
  have e2 : (-1 : ℤ) - -((2 : ℕ) : ℤ) = 1 := by norm_num
  rw [e1, e2]
  obtain ⟨c0, c1⟩ := coeff_low_mul_low (x : E σ K) (y : E σ K)
  have d0 := coeff_mul_sub_low_mem (D := D) x y (Or.inl rfl)
  have d1 := coeff_mul_sub_low_mem (D := D) x y (Or.inr rfl)
  rw [c0] at d0; rw [c1] at d1
  unfold QZero q
  simp only
  constructor
  · rintro ⟨hW, h1⟩
    have h0 : ((y : E σ K) * x).coeff 0 ∈ D.I := D.ge3 _ (Bge_anti (by omega) (hW 0))
    exact ⟨hW, by simpa using D.I.sub_mem h0 d0, by simpa using D.I.sub_mem h1 d1⟩
  · rintro ⟨hW, -, h1⟩
    exact ⟨hW, by simpa using D.I.add_mem h1 d1⟩

/-! ### `CC¹` for `A/(Z²)` and all `A/(Zᵐ)` -/

/-- **Lemma 2.2 (weight form).** -/
theorem eventually_W4 {x y : ℕ → A D} (h : ∀ n i, i < n → ((y n : E σ K) * x i) ∈ W 4) :
    ∃ N, ∀ n ≥ N, ((y n : E σ K) * x n) ∈ W 4 := by
  by_contra hne
  push Not at hne
  obtain ⟨s, hs, hsP⟩ :=
    Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hne)
  have hnz : ∀ k, (x (s k) : E σ K) ≠ 0 ∧ (y (s k) : E σ K) ≠ 0 := fun k =>
    ⟨fun h0 => hsP k (by rw [h0, mul_zero]; exact zero_mem _),
     fun h0 => hsP k (by rw [h0, zero_mul]; exact zero_mem _)⟩
  have hdec : ∀ k, wt (x (s (k + 1)) : E σ K) < wt (x (s k) : E σ K) := by
    intro k
    have h1 := h (s (k + 1)) (s k) (hs (Nat.lt_succ_self k))
    have h2 := hsP (k + 1)
    rw [mul_mem_W_iff (A_le_W _) (hnz _).2 (A_le_W _) (hnz _).1] at h1
    rw [mul_mem_W_iff (A_le_W _) (hnz _).2 (A_le_W _) (hnz _).1] at h2
    omega
  have : ∀ k, wt (x (s k) : E σ K) + k ≤ wt (x (s 0) : E σ K) := by
    intro k; induction k with
    | zero => simp
    | succ k ih => have := hdec k; omega
  have := this (wt (x (s 0) : E σ K) + 1); omega

/-- **Lemma 2.11**: if `(B/I)[z]/(z²)` has `CC¹`, so does `A/(Z²)`. -/
theorem cc1_Z_sq (hQ : CC1 (QZero D.I)) : CC1 (dvdRel (Z D ^ 2)) := by
  rintro x y ⟨hlt, hdiag⟩
  have hlt' := fun n i hin => (Z_sq_dvd_iff (D := D) (x i) (y n)).mp (hlt n i hin)
  obtain ⟨N1, hN1⟩ := eventually_W4 (D := D) (x := x) (y := y) fun n i hin => (hlt' n i hin).1
  obtain ⟨N2, hN2⟩ := hQ.eventually (x := fun i => q (x i : E σ K))
    (y := fun n => q (y n : E σ K)) fun n i hin => (hlt' n i hin).2
  exact hdiag (N1 + N2) ((Z_sq_dvd_iff (D := D) _ _).mpr
    ⟨hN1 _ (by omega), hN2 _ (by omega)⟩)

/-- **Lemmas 1.7 + 2.6 + 2.11**: every `A/(Zᵐ)` has `CC¹`. -/
theorem cc1_Z_pow (hQ : CC1 (QZero D.I)) (m : ℕ) : CC1 (dvdRel (Z D ^ m)) :=
  cc1_pow_of (a := Z D) (Z_ne_zero (D := D)) 3 (Z_dvd_or_of_Z_pow_three_dvd (D := D)) (cc1_Z_sq hQ) m

end R_100231

end DartLean
