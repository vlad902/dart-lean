module

public import DartLean.Slop.Divisibility.AtomicClosureAtoms
public import DartLean.Slop.Rings.R_210.Def

@[expose] public section

namespace DartLean

universe u

/-! # The base ring `T = K[Z, {X/Zⁿ, Y/Zⁿ | n ≥ 0}]` of `RING_000210`

Roitman's `R` of Example 5.1 (p. 196).  Everything the `RING_000210` / `RING_000211` cells need
about it is proved here:

* `R_210.exists_num` — `T` sits inside the localization `K[X, Y, Z][1/Z]`, and the "numerator" of
  an element of `T` is killed by `X ↦ 0, Y ↦ 0` to the extent of the denominator.  (This is the
  `(0,0)`-graded piece of `T ⊆ K[Z, 1/Z][X, Y]` being `K[Z]`.)
* `R_210.Xelt_not_isUnit`, `R_210.Zelt_not_isUnit` — `T` is not a field.
* `R_210.no_isMCD_X_Y` — Roitman's *"Obviously, `X` and `Y` have no MCD in `R`, so `R` is not a
  weak GCD domain"* (p. 197): the common divisors of `X` and `Y` in `T` are the `c · Zⁱ`
  (`R_210.eq_const_mul_Zpow_of_common_divisor`), and multiplying any one of them by `Z` gives a
  strictly larger one.
-/

namespace R_210

/-- The `K`-algebra endomorphism `X ↦ 0, Y ↦ 0, Z ↦ Z` of `K[X, Y, Z]`; its image is `K[Z]`. -/
noncomputable def evZ (prm : R_210.Param.{u}) : Poly prm →+* Poly prm :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i : Fin 3 ↦ if i = 2 then (MvPolynomial.X 2 : Poly prm) else 0)

@[simp] theorem evZ_C (prm : R_210.Param.{u}) (c : K prm) :
    evZ prm (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [evZ]

@[simp] theorem evZ_X (prm : R_210.Param.{u}) (i : Fin 3) :
    evZ prm (MvPolynomial.X i) = if i = 2 then (MvPolynomial.X 2 : Poly prm) else 0 := by
  simp [evZ]

/-- **`T ⊆ K[X, Y, Z][1/Z]`, with a bound on the `X, Y`-constant part.**  Every element of `T` is
`g / Zᵏ` for a polynomial `g` whose image under `X ↦ 0, Y ↦ 0` is divisible by `Zᵏ`. -/
theorem exists_num (prm : R_210.Param.{u}) {f : Frac prm} (hf : f ∈ baseSubring prm) :
    ∃ (k : ℕ) (g : Poly prm),
      f * algebraMap (Poly prm) (Frac prm) ((MvPolynomial.X 2 : Poly prm) ^ k)
        = algebraMap (Poly prm) (Frac prm) g ∧
      (MvPolynomial.X 2 : Poly prm) ^ k ∣ evZ prm g := by
  have hZpow : ∀ n : ℕ,
      algebraMap (Poly prm) (Frac prm) ((MvPolynomial.X 2 : Poly prm) ^ n) = Zg prm ^ n := by
    intro n
    rw [map_pow]
    rfl
  have hevZpow : ∀ n : ℕ,
      evZ prm ((MvPolynomial.X 2 : Poly prm) ^ n) = (MvPolynomial.X 2 : Poly prm) ^ n := by
    intro n
    rw [map_pow, evZ_X]
    simp
  refine mem_baseSubring_induction prm (p := fun f ↦ ∃ (k : ℕ) (g : Poly prm),
      f * algebraMap (Poly prm) (Frac prm) ((MvPolynomial.X 2 : Poly prm) ^ k)
        = algebraMap (Poly prm) (Frac prm) g ∧
      (MvPolynomial.X 2 : Poly prm) ^ k ∣ evZ prm g) hf ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun c ↦ ⟨0, MvPolynomial.C c, by simp [coeHom], by simp⟩
  · exact ⟨0, MvPolynomial.X 2, by simp [Zg, gen], by simp⟩
  · intro n
    refine ⟨n, MvPolynomial.X 0, ?_, by simp⟩
    rw [hZpow, xDiv, div_mul_cancel₀ _ (pow_ne_zero n (Zg_ne_zero prm))]
    rfl
  · intro n
    refine ⟨n, MvPolynomial.X 1, ?_, by simp⟩
    rw [hZpow, yDiv, div_mul_cancel₀ _ (pow_ne_zero n (Zg_ne_zero prm))]
    rfl
  · exact ⟨0, 1, by simp, by simp⟩
  · exact ⟨0, 0, by simp, by simp⟩
  · rintro x y ⟨k₁, g₁, h₁, d₁⟩ ⟨k₂, g₂, h₂, d₂⟩
    refine ⟨k₁ + k₂, g₁ * MvPolynomial.X 2 ^ k₂ + g₂ * MvPolynomial.X 2 ^ k₁, ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, pow_add, map_mul, add_mul, ← mul_assoc, h₁]
      rw [mul_comm (algebraMap (Poly prm) (Frac prm) ((MvPolynomial.X 2 : Poly prm) ^ k₁))
        (algebraMap (Poly prm) (Frac prm) ((MvPolynomial.X 2 : Poly prm) ^ k₂)), ← mul_assoc, h₂]
    · rw [map_add, map_mul, map_mul, hevZpow, hevZpow, pow_add]
      refine dvd_add (mul_dvd_mul d₁ dvd_rfl) ?_
      rw [mul_comm ((MvPolynomial.X 2 : Poly prm) ^ k₁) ((MvPolynomial.X 2 : Poly prm) ^ k₂)]
      exact mul_dvd_mul d₂ dvd_rfl
  · rintro x ⟨k, g, h, d⟩
    exact ⟨k, -g, by rw [map_neg, ← h, neg_mul], by rw [map_neg]; exact d.neg_right⟩
  · rintro x y ⟨k₁, g₁, h₁, d₁⟩ ⟨k₂, g₂, h₂, d₂⟩
    refine ⟨k₁ + k₂, g₁ * g₂, ?_, ?_⟩
    · rw [map_mul, ← h₁, ← h₂, pow_add, map_mul]
      ring
    · rw [map_mul, pow_add]
      exact mul_dvd_mul d₁ d₂

theorem Zpoly_not_isUnit (prm : R_210.Param.{u}) :
    ¬ IsUnit (MvPolynomial.X 2 : Poly prm) := MvPolynomial.prime_X.not_isUnit

/-- `Z` is not invertible in `T`. -/
theorem Zg_not_isUnit_aux (prm : R_210.Param.{u}) :
    ¬ ∃ u ∈ baseSubring prm, Zg prm * u = 1 := by
  rintro ⟨u, hu, hZu⟩
  obtain ⟨k, g, hg, hdvd⟩ := exists_num prm hu
  have hinj := IsFractionRing.injective (Poly prm) (Frac prm)
  have key : (MvPolynomial.X 2 : Poly prm) * g = (MvPolynomial.X 2 : Poly prm) ^ k := by
    refine hinj ?_
    rw [map_mul, ← hg, ← mul_assoc,
      show algebraMap (Poly prm) (Frac prm) (MvPolynomial.X 2) = Zg prm from rfl, hZu, one_mul]
  have hev := congrArg (evZ prm) key
  rw [map_mul, map_pow, evZ_X] at hev
  simp only [reduceIte] at hev
  obtain ⟨w, hw⟩ := hdvd
  rw [hw] at hev
  have hcancel : (MvPolynomial.X 2 : Poly prm) ^ k * ((MvPolynomial.X 2 : Poly prm) * w)
      = (MvPolynomial.X 2 : Poly prm) ^ k * 1 := by
    rw [mul_one]
    calc (MvPolynomial.X 2 : Poly prm) ^ k * ((MvPolynomial.X 2 : Poly prm) * w)
        = (MvPolynomial.X 2 : Poly prm) * ((MvPolynomial.X 2 : Poly prm) ^ k * w) := by ring
      _ = (MvPolynomial.X 2 : Poly prm) ^ k := hev
  have hZne : ((MvPolynomial.X 2 : Poly prm)) ^ k ≠ 0 :=
    pow_ne_zero k (MvPolynomial.X_ne_zero 2)
  exact Zpoly_not_isUnit prm (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hZne hcancel))

/-- `X` is not invertible in `T`. -/
theorem Xg_not_isUnit_aux (prm : R_210.Param.{u}) :
    ¬ ∃ u ∈ baseSubring prm, Xg prm * u = 1 := by
  rintro ⟨u, hu, hXu⟩
  obtain ⟨k, g, hg, -⟩ := exists_num prm hu
  have hinj := IsFractionRing.injective (Poly prm) (Frac prm)
  have key : (MvPolynomial.X 0 : Poly prm) * g = (MvPolynomial.X 2 : Poly prm) ^ k := by
    refine hinj ?_
    rw [map_mul, ← hg, ← mul_assoc,
      show algebraMap (Poly prm) (Frac prm) (MvPolynomial.X 0) = Xg prm from rfl, hXu, one_mul]
  have hprime : Prime (MvPolynomial.X 0 : Poly prm) := MvPolynomial.prime_X
  have := MvPolynomial.X_dvd_X.mp (hprime.dvd_of_dvd_pow ⟨g, key.symm⟩)
  exact absurd this (by decide)

/-- `X · Zᵃ / Zᵇ ∈ T` for all `a, b`: for `b ≤ a` it is a polynomial multiple of `X`, otherwise it
is one of the generators `X / Zⁿ`. -/
theorem xShift_mem (prm : R_210.Param.{u}) (a b : ℕ) :
    Xg prm * Zg prm ^ a / Zg prm ^ b ∈ baseSubring prm := by
  rcases le_total b a with hba | hab
  · have h : Xg prm * Zg prm ^ a / Zg prm ^ b = Xg prm * Zg prm ^ (a - b) := by
      rw [div_eq_iff (pow_ne_zero b (Zg_ne_zero prm)), mul_assoc, ← pow_add]
      congr 2
      omega
    rw [h]
    exact Subring.mul_mem _ (Xg_mem prm) (Subring.pow_mem _ (Zg_mem prm) _)
  · have h : Xg prm * Zg prm ^ a / Zg prm ^ b = xDiv prm (b - a) := by
      rw [xDiv, div_eq_div_iff (pow_ne_zero b (Zg_ne_zero prm))
        (pow_ne_zero (b - a) (Zg_ne_zero prm)), mul_assoc, ← pow_add]
      congr 2
      omega
    rw [h]
    exact xDiv_mem prm _

theorem yShift_mem (prm : R_210.Param.{u}) (a b : ℕ) :
    Yg prm * Zg prm ^ a / Zg prm ^ b ∈ baseSubring prm := by
  rcases le_total b a with hba | hab
  · have h : Yg prm * Zg prm ^ a / Zg prm ^ b = Yg prm * Zg prm ^ (a - b) := by
      rw [div_eq_iff (pow_ne_zero b (Zg_ne_zero prm)), mul_assoc, ← pow_add]
      congr 2
      omega
    rw [h]
    exact Subring.mul_mem _ (Yg_mem prm) (Subring.pow_mem _ (Zg_mem prm) _)
  · have h : Yg prm * Zg prm ^ a / Zg prm ^ b = yDiv prm (b - a) := by
      rw [yDiv, div_eq_div_iff (pow_ne_zero b (Zg_ne_zero prm))
        (pow_ne_zero (b - a) (Zg_ne_zero prm)), mul_assoc, ← pow_add]
      congr 2
      omega
    rw [h]
    exact yDiv_mem prm _

/-- **The common divisors of `X` and `Y` in `T` are the `c · Zⁱ`** (Roitman, Example 5.1, p. 197:
"Clearly `CD_R(V) = {f Zⁿ | f ∈ F∖{0} and n ≥ 0}`").

Stated as: `d · Zᵏ = c · Zⁱ` for some `k, i ≥ 0` and `c ∈ K∖{0}`. -/
theorem eq_const_mul_Zpow_of_common_divisor (prm : R_210.Param.{u}) {d : Frac prm}
    (hd : d ∈ baseSubring prm) {a b : Frac prm} (ha : a ∈ baseSubring prm)
    (hb : b ∈ baseSubring prm) (hda : d * a = Xg prm) (hdb : d * b = Yg prm) :
    ∃ (c : K prm) (i k : ℕ), c ≠ 0 ∧
      d * Zg prm ^ k = coeHom prm c * Zg prm ^ i := by
  classical
  have hZpow : ∀ n : ℕ,
      algebraMap (Poly prm) (Frac prm) ((MvPolynomial.X 2 : Poly prm) ^ n) = Zg prm ^ n := by
    intro n; rw [map_pow]; rfl
  obtain ⟨k, p, hp, -⟩ := exists_num prm hd
  obtain ⟨l, q, hq, -⟩ := exists_num prm ha
  obtain ⟨m, r, hr, -⟩ := exists_num prm hb
  rw [hZpow] at hp hq hr
  have hinj := IsFractionRing.injective (Poly prm) (Frac prm)
  have key₁ : p * q = MvPolynomial.X 0 * (MvPolynomial.X 2 : Poly prm) ^ (k + l) := by
    refine hinj ?_
    rw [map_mul, map_mul, map_pow, ← hp, ← hq]
    change d * Zg prm ^ k * (a * Zg prm ^ l) = Xg prm * Zg prm ^ (k + l)
    rw [← hda, pow_add]
    ring
  have key₂ : p * r = MvPolynomial.X 1 * (MvPolynomial.X 2 : Poly prm) ^ (k + m) := by
    refine hinj ?_
    rw [map_mul, map_mul, map_pow, ← hp, ← hr]
    change d * Zg prm ^ k * (b * Zg prm ^ m) = Yg prm * Zg prm ^ (k + m)
    rw [← hdb, pow_add]
    ring
  have hmon : ∀ (j : Fin 3) (n : ℕ), (MvPolynomial.X j : Poly prm) * MvPolynomial.X 2 ^ n
      = MvPolynomial.monomial (Finsupp.single j 1 + Finsupp.single 2 n) (1 : K prm) := by
    intro j n
    rw [MvPolynomial.X_pow_eq_monomial,
      show (MvPolynomial.X j : Poly prm) = MvPolynomial.monomial (Finsupp.single j 1) 1 by
        rw [← MvPolynomial.X_pow_eq_monomial, pow_one],
      MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hmon] at key₁ key₂
  obtain ⟨e₁, c₁, hle₁, hp₁⟩ :=
    Roitman.exists_eq_monomial_of_dvd_monomial (one_ne_zero (α := K prm)) (g := p) ⟨q, key₁.symm⟩
  obtain ⟨e₂, c₂, hle₂, hp₂⟩ :=
    Roitman.exists_eq_monomial_of_dvd_monomial (one_ne_zero (α := K prm)) (g := p) ⟨r, key₂.symm⟩
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hda
    exact gen_ne_zero prm 0 hda.symm
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hp
    rcases mul_eq_zero.mp hp with h | h
    · exact hd0 h
    · exact pow_ne_zero k (Zg_ne_zero prm) h
  have hc₁ : c₁ ≠ 0 := by
    intro h0
    rw [h0, MvPolynomial.monomial_zero] at hp₁
    exact hp0 hp₁
  have he : e₁ = e₂ := by
    rw [hp₁] at hp₂
    rcases MvPolynomial.monomial_eq_monomial_iff .. |>.mp hp₂ with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd h1 hc₁
  subst he
  have h0 : e₁ 0 = 0 := by
    have hle := Finsupp.le_def.mp hle₂ 0
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hle
    simp at hle
    omega
  have h1 : e₁ 1 = 0 := by
    have hle := Finsupp.le_def.mp hle₁ 1
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hle
    simp at hle
    omega
  have hesingle : e₁ = Finsupp.single 2 (e₁ 2) := by
    refine Finsupp.ext fun j ↦ ?_
    fin_cases j <;> simp [h0, h1]
  refine ⟨c₁, e₁ 2, k, hc₁, ?_⟩
  rw [hp, hp₁, hesingle, ← MvPolynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
    Finsupp.single_eq_same]
  rfl

/-- If `d · Zᵏ = c · Zⁱ` with `c ≠ 0`, then `d · Z` still divides `X` inside `T`. -/
theorem Zmul_dvd_Xg (prm : R_210.Param.{u}) {d : Frac prm} {c : K prm} {i k : ℕ} (hc : c ≠ 0)
    (hshape : d * Zg prm ^ k = coeHom prm c * Zg prm ^ i) :
    ∃ w ∈ baseSubring prm, d * Zg prm * w = Xg prm := by
  have hZk : Zg prm ^ k ≠ 0 := pow_ne_zero k (Zg_ne_zero prm)
  have hZi : Zg prm ^ (i + 1) ≠ 0 := pow_ne_zero _ (Zg_ne_zero prm)
  have hcc : coeHom prm c * coeHom prm c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  refine ⟨coeHom prm c⁻¹ * (Xg prm * Zg prm ^ k / Zg prm ^ (i + 1)),
    Subring.mul_mem _ (coeHom_mem prm _) (xShift_mem prm k (i + 1)), ?_⟩
  have hq : (Xg prm * Zg prm ^ k / Zg prm ^ (i + 1)) * Zg prm ^ (i + 1)
      = Xg prm * Zg prm ^ k := div_mul_cancel₀ _ hZi
  refine mul_right_cancel₀ (mul_ne_zero hZk hZi) ?_
  calc d * Zg prm * (coeHom prm c⁻¹ * (Xg prm * Zg prm ^ k / Zg prm ^ (i + 1)))
        * (Zg prm ^ k * Zg prm ^ (i + 1))
      = (d * Zg prm ^ k) * coeHom prm c⁻¹ * Zg prm
          * ((Xg prm * Zg prm ^ k / Zg prm ^ (i + 1)) * Zg prm ^ (i + 1)) := by ring
    _ = (coeHom prm c * Zg prm ^ i) * coeHom prm c⁻¹ * Zg prm * (Xg prm * Zg prm ^ k) := by
        rw [hshape, hq]
    _ = (coeHom prm c * coeHom prm c⁻¹) * (Zg prm ^ i * Zg prm) * (Xg prm * Zg prm ^ k) := by ring
    _ = Zg prm ^ (i + 1) * (Xg prm * Zg prm ^ k) := by rw [hcc, one_mul, ← pow_succ]
    _ = Xg prm * (Zg prm ^ k * Zg prm ^ (i + 1)) := by ring

/-- The same for `Y`. -/
theorem Zmul_dvd_Yg (prm : R_210.Param.{u}) {d : Frac prm} {c : K prm} {i k : ℕ} (hc : c ≠ 0)
    (hshape : d * Zg prm ^ k = coeHom prm c * Zg prm ^ i) :
    ∃ w ∈ baseSubring prm, d * Zg prm * w = Yg prm := by
  have hZk : Zg prm ^ k ≠ 0 := pow_ne_zero k (Zg_ne_zero prm)
  have hZi : Zg prm ^ (i + 1) ≠ 0 := pow_ne_zero _ (Zg_ne_zero prm)
  have hcc : coeHom prm c * coeHom prm c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  refine ⟨coeHom prm c⁻¹ * (Yg prm * Zg prm ^ k / Zg prm ^ (i + 1)),
    Subring.mul_mem _ (coeHom_mem prm _) (yShift_mem prm k (i + 1)), ?_⟩
  have hq : (Yg prm * Zg prm ^ k / Zg prm ^ (i + 1)) * Zg prm ^ (i + 1)
      = Yg prm * Zg prm ^ k := div_mul_cancel₀ _ hZi
  refine mul_right_cancel₀ (mul_ne_zero hZk hZi) ?_
  calc d * Zg prm * (coeHom prm c⁻¹ * (Yg prm * Zg prm ^ k / Zg prm ^ (i + 1)))
        * (Zg prm ^ k * Zg prm ^ (i + 1))
      = (d * Zg prm ^ k) * coeHom prm c⁻¹ * Zg prm
          * ((Yg prm * Zg prm ^ k / Zg prm ^ (i + 1)) * Zg prm ^ (i + 1)) := by ring
    _ = (coeHom prm c * Zg prm ^ i) * coeHom prm c⁻¹ * Zg prm * (Yg prm * Zg prm ^ k) := by
        rw [hshape, hq]
    _ = (coeHom prm c * coeHom prm c⁻¹) * (Zg prm ^ i * Zg prm) * (Yg prm * Zg prm ^ k) := by ring
    _ = Zg prm ^ (i + 1) * (Yg prm * Zg prm ^ k) := by rw [hcc, one_mul, ← pow_succ]
    _ = Yg prm * (Zg prm ^ k * Zg prm ^ (i + 1)) := by ring

end R_210

namespace R_210

/-- The subring `T` as a ring hom into the ambient field (the `Subring.subtype` of `T`). -/
noncomputable def tHom (prm : R_210.Param.{u}) : R_210.T prm →+* R_210.Frac prm :=
  (R_210.baseSubring prm).subtype

theorem tHom_injective (prm : R_210.Param.{u}) : Function.Injective (tHom prm) :=
  Subtype.val_injective

theorem tHom_mem (prm : R_210.Param.{u}) (x : R_210.T prm) :
    tHom prm x ∈ R_210.baseSubring prm := (show R_210.baseSubring prm from x).property

/-- An element of `T` from an element of the ambient field together with a membership proof. -/
noncomputable def tMk (prm : R_210.Param.{u}) (f : R_210.Frac prm)
    (hf : f ∈ R_210.baseSubring prm) : R_210.T prm := (⟨f, hf⟩ : R_210.baseSubring prm)

@[simp] theorem tHom_tMk (prm : R_210.Param.{u}) (f : R_210.Frac prm)
    (hf : f ∈ R_210.baseSubring prm) : tHom prm (tMk prm f hf) = f := rfl

/-- `X`, as an element of `T`. -/
noncomputable def Xelt (prm : R_210.Param.{u}) : R_210.T prm :=
  tMk prm (R_210.Xg prm) (R_210.Xg_mem prm)

/-- `Y`, as an element of `T`. -/
noncomputable def Yelt (prm : R_210.Param.{u}) : R_210.T prm :=
  tMk prm (R_210.Yg prm) (R_210.Yg_mem prm)

/-- `Z`, as an element of `T`. -/
noncomputable def Zelt (prm : R_210.Param.{u}) : R_210.T prm :=
  tMk prm (R_210.Zg prm) (R_210.Zg_mem prm)

theorem Xelt_ne_zero (prm : R_210.Param.{u}) : Xelt prm ≠ 0 := by
  intro h
  exact R_210.gen_ne_zero prm 0 (by simpa [Xelt] using congrArg (tHom prm) h)

theorem Yelt_ne_zero (prm : R_210.Param.{u}) : Yelt prm ≠ 0 := by
  intro h
  exact R_210.gen_ne_zero prm 1 (by simpa [Yelt] using congrArg (tHom prm) h)

theorem Zelt_ne_zero (prm : R_210.Param.{u}) : Zelt prm ≠ 0 := by
  intro h
  exact R_210.gen_ne_zero prm 2 (by simpa [Zelt] using congrArg (tHom prm) h)

theorem Xelt_not_isUnit (prm : R_210.Param.{u}) : ¬ IsUnit (Xelt prm) := by
  rintro ⟨v, hv⟩
  have h1 : Xelt prm * ((v⁻¹ : (R_210.T prm)ˣ) : R_210.T prm) = 1 := by
    rw [← hv]; exact v.mul_inv
  refine R_210.Xg_not_isUnit_aux prm ⟨tHom prm ((v⁻¹ : (R_210.T prm)ˣ) : R_210.T prm),
    tHom_mem prm _, ?_⟩
  simpa [Xelt] using congrArg (tHom prm) h1

theorem Zelt_not_isUnit (prm : R_210.Param.{u}) : ¬ IsUnit (Zelt prm) := by
  rintro ⟨v, hv⟩
  have h1 : Zelt prm * ((v⁻¹ : (R_210.T prm)ˣ) : R_210.T prm) = 1 := by
    rw [← hv]; exact v.mul_inv
  refine R_210.Zg_not_isUnit_aux prm ⟨tHom prm ((v⁻¹ : (R_210.T prm)ˣ) : R_210.T prm),
    tHom_mem prm _, ?_⟩
  simpa [Zelt] using congrArg (tHom prm) h1

/-- **`X` and `Y` have no maximal common divisor in `T`** (Roitman, Example 5.1, p. 197,
"Obviously, `X` and `Y` have no MCD in `R`, so `R` is not a weak GCD domain"): every common
divisor is `c · Zⁱ`, and `Z` times it is again a common divisor, strictly larger because `Z` is
not a unit of `T`. -/
theorem no_isMCD_X_Y (prm : R_210.Param.{u}) :
    ¬ ∃ m : R_210.T prm, Roitman.IsMCD (Xelt prm) (Yelt prm) m := by
  rintro ⟨m, hm0, ⟨a, ha⟩, ⟨b, hb⟩, hmax⟩
  have hda : tHom prm m * tHom prm a = R_210.Xg prm := by
    have h := congrArg (tHom prm) ha.symm
    simpa [Xelt] using h
  have hdb : tHom prm m * tHom prm b = R_210.Yg prm := by
    have h := congrArg (tHom prm) hb.symm
    simpa [Yelt] using h
  obtain ⟨c, i, k, hc, hshape⟩ := R_210.eq_const_mul_Zpow_of_common_divisor prm (tHom_mem prm m)
    (tHom_mem prm a) (tHom_mem prm b) hda hdb
  obtain ⟨wx, hwx, hwx'⟩ := R_210.Zmul_dvd_Xg prm hc hshape
  obtain ⟨wy, hwy, hwy'⟩ := R_210.Zmul_dvd_Yg prm hc hshape
  have ht0 : m * Zelt prm ≠ 0 := mul_ne_zero hm0 (Zelt_ne_zero prm)
  have htX : m * Zelt prm ∣ Xelt prm := by
    refine ⟨tMk prm wx hwx, tHom_injective prm ?_⟩
    rw [map_mul, map_mul, tHom_tMk]
    simpa [Xelt, Zelt] using hwx'.symm
  have htY : m * Zelt prm ∣ Yelt prm := by
    refine ⟨tMk prm wy hwy, tHom_injective prm ?_⟩
    rw [map_mul, map_mul, tHom_tMk]
    simpa [Yelt, Zelt] using hwy'.symm
  obtain ⟨u, hu⟩ := hmax _ ht0 htX htY ⟨Zelt prm, rfl⟩
  have huz : ((u : (R_210.T prm)ˣ) : R_210.T prm) = Zelt prm := mul_left_cancel₀ hm0 hu
  exact Zelt_not_isUnit prm (huz ▸ u.isUnit)

end R_210

end DartLean
