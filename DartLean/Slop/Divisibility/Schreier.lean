module

public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Schreier domains and polynomial rings

This file develops the ingredients of P. M. Cohn's theorem (*Bezout rings and their subrings*,
Math. Proc. Camb. Phil. Soc. **64** (1968), Theorem 2.7) that a Schreier domain — an integrally
closed domain in which every element is primal — has Schreier polynomial ring.
-/

@[expose] public section

namespace DartLean

open Polynomial

/-! ## Gauss's lemma for a valuation -/

section GaussValuation

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

/-- For a nonzero polynomial over a valued field there is a *first* index at which the valuation
of the coefficients is maximal. -/
theorem exists_first_max_coeff {p : K[X]} (hp : p ≠ 0) :
    ∃ i₀, v (p.coeff i₀) ≠ 0 ∧ (∀ i, v (p.coeff i) ≤ v (p.coeff i₀)) ∧
      ∀ i < i₀, v (p.coeff i) < v (p.coeff i₀) := by
  classical
  have hsupp : p.support.Nonempty := Polynomial.nonempty_support_iff.mpr hp
  obtain ⟨i₁, hi₁mem, hi₁⟩ := Finset.exists_mem_eq_sup' hsupp (fun i ↦ v (p.coeff i))
  have hle : ∀ i, v (p.coeff i) ≤ v (p.coeff i₁) := by
    intro i
    by_cases hi : i ∈ p.support
    · rw [← hi₁]; exact Finset.le_sup' (fun i ↦ v (p.coeff i)) hi
    · rw [Polynomial.notMem_support_iff.mp hi, map_zero]
      exact zero_le
  have hne₁ : v (p.coeff i₁) ≠ 0 :=
    (Valuation.ne_zero_iff v).mpr (Polynomial.mem_support_iff.mp hi₁mem)
  have hex : ∃ i, v (p.coeff i₁) ≤ v (p.coeff i) := ⟨i₁, le_rfl⟩
  have hspec : v (p.coeff i₁) ≤ v (p.coeff (Nat.find hex)) := Nat.find_spec hex
  have heq : v (p.coeff (Nat.find hex)) = v (p.coeff i₁) :=
    le_antisymm (hle _) hspec
  refine ⟨Nat.find hex, by rw [heq]; exact hne₁, fun i ↦ by rw [heq]; exact hle i, ?_⟩
  intro i hi
  rw [heq]
  exact lt_of_not_ge (Nat.find_min hex hi)

/-- **Gauss's lemma for valuations.** For nonzero `f g : K[X]` there is a coefficient of `f * g`
whose valuation dominates every product `v (f.coeff i) * v (g.coeff j)`. -/
theorem exists_coeff_mul_ge {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ k, ∀ i j, v (f.coeff i) * v (g.coeff j) ≤ v ((f * g).coeff k) := by
  classical
  obtain ⟨i₀, hi₀ne, hi₀max, hi₀min⟩ := exists_first_max_coeff v hf
  obtain ⟨j₀, hj₀ne, hj₀max, hj₀min⟩ := exists_first_max_coeff v hg
  set α := v (f.coeff i₀)
  set β := v (g.coeff j₀)
  have hαβ : α * β ≠ 0 := mul_ne_zero hi₀ne hj₀ne
  have hmem : (i₀, j₀) ∈ Finset.antidiagonal (i₀ + j₀) := Finset.mem_antidiagonal.mpr rfl
  have hkey : v ((f * g).coeff (i₀ + j₀)) = α * β := by
    rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hlt : v (∑ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
        f.coeff x.1 * g.coeff x.2) < α * β := by
      refine Valuation.map_sum_lt v hαβ ?_
      intro x hx
      obtain ⟨hne, hx'⟩ := Finset.mem_erase.mp hx
      have hsum : x.1 + x.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp hx'
      rw [map_mul]
      rcases lt_trichotomy x.1 i₀ with h | h | h
      · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hi₀min _ h) (hj₀max _) zero_le
          (pos_iff_ne_zero.mpr hj₀ne)
      · exact absurd (Prod.ext h (by omega)) hne
      · have hx2 : x.2 < j₀ := by omega
        rw [mul_comm (v (f.coeff x.1)), mul_comm α]
        exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hj₀min _ hx2) (hi₀max _) zero_le
          (pos_iff_ne_zero.mpr hi₀ne)
    rw [Valuation.map_add_eq_of_lt_left v (by rwa [map_mul])]
    rw [map_mul]
  refine ⟨i₀ + j₀, fun i j ↦ ?_⟩
  rw [hkey]
  exact mul_le_mul' (hi₀max i) (hj₀max j)

end GaussValuation

/-! ## Kronecker's lemma -/

section Kronecker

variable {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]

omit [IsDomain R] in
/-- An integrally closed domain is the intersection of the valuation subrings of its fraction
field that contain it. -/
theorem exists_algebraMap_eq_of_forall_mem_valuationSubring {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {x : K}
    (h : ∀ V : ValuationSubring K, (∀ r : R, algebraMap R K r ∈ V) → x ∈ V) :
    ∃ r : R, algebraMap R K r = x := by
  classical
  let S : Subring K := (algebraMap R K).range
  let _ : Algebra R S := ((algebraMap R K).rangeRestrict).toAlgebra
  have _ : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.IsIntegral R S := ⟨fun y ↦ by
    obtain ⟨x, hx⟩ := (algebraMap R K).rangeRestrict_surjective y
    rw [← hx]
    exact isIntegral_algebraMap⟩
  have hSc : IsIntegrallyClosedIn S K := by
    rw [Subring.isIntegrallyClosedIn_iff]
    intro y hy
    obtain ⟨r, hr⟩ :=
      (IsIntegrallyClosed.isIntegral_iff (R := R) (K := K)).mp (isIntegral_trans y hy)
    exact ⟨r, hr⟩
  have hmem : x ∈ S := by
    rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := S)]
    rw [Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact h V fun r ↦ hV ⟨r, rfl⟩
  exact hmem

/-- **Kronecker's lemma.** Over an integrally closed domain, if a constant `c` divides a product
of two polynomials then it divides every product of a coefficient of the first with a coefficient
of the second. -/
theorem dvd_coeff_mul_coeff_of_C_dvd_mul {c : R} {f g : R[X]} (h : C c ∣ f * g) (i j : ℕ) :
    c ∣ f.coeff i * g.coeff j := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · rw [map_zero, zero_dvd_iff, mul_eq_zero] at h
    rcases h with rfl | rfl <;> simp
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  set K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hcoeff : ∀ k, c ∣ (f * g).coeff k := (C_dvd_iff_dvd_coeff _ _).mp h
  set F : K[X] := f.map (algebraMap R K) with hF
  set G : K[X] := g.map (algebraMap R K) with hG
  have hF0 : F ≠ 0 := by
    simpa [hF, Polynomial.map_eq_zero_iff hinj] using hf
  have hG0 : G ≠ 0 := by
    simpa [hG, Polynomial.map_eq_zero_iff hinj] using hg
  have hcK : algebraMap R K c ≠ 0 := fun hz ↦ hc (hinj (by simpa using hz))
  suffices hx : ∃ r : R, algebraMap R K r =
      algebraMap R K (f.coeff i * g.coeff j) / algebraMap R K c by
    obtain ⟨r, hr⟩ := hx
    refine ⟨r, hinj ?_⟩
    rw [map_mul, map_mul, hr, map_mul]
    exact (mul_div_cancel₀ _ hcK).symm
  refine exists_algebraMap_eq_of_forall_mem_valuationSubring ?_
  intro V hV
  rw [← ValuationSubring.valuation_le_one_iff]
  set v := V.valuation with hv
  have hR1 : ∀ r : R, v (algebraMap R K r) ≤ 1 := fun r ↦
    V.valuation_le_one ⟨algebraMap R K r, hV r⟩
  obtain ⟨k, hk⟩ := exists_coeff_mul_ge v hF0 hG0
  have hFG : F * G = (f * g).map (algebraMap R K) := (Polynomial.map_mul _).symm
  have hbound : v ((F * G).coeff k) ≤ v (algebraMap R K c) := by
    obtain ⟨z, hz⟩ := hcoeff k
    have : (F * G).coeff k = algebraMap R K c * algebraMap R K z := by
      rw [hFG, Polynomial.coeff_map, hz, map_mul]
    rw [this, map_mul]
    calc v (algebraMap R K c) * v (algebraMap R K z)
        ≤ v (algebraMap R K c) * 1 := mul_le_mul' le_rfl (hR1 z)
      _ = v (algebraMap R K c) := mul_one _
  have hij : v (F.coeff i) * v (G.coeff j) ≤ v (algebraMap R K c) := le_trans (hk i j) hbound
  rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr hcK))]
  calc v (algebraMap R K (f.coeff i * g.coeff j))
      = v (F.coeff i) * v (G.coeff j) := by
        rw [map_mul, map_mul, hF, hG, Polynomial.coeff_map, Polynomial.coeff_map]
    _ ≤ v (algebraMap R K c) := hij

end Kronecker

/-! ## Riesz interpolation in a decomposition monoid -/

section Riesz

variable {α : Type*} [CommMonoidWithZero α] [IsCancelMulZero α] [DecompositionMonoid α]

/-- **Riesz interpolation, one family.** If `c` divides `a * b i` for every `i` in a finite index
set, then `c` splits as `d * e` with `d ∣ a` and `e ∣ b i` for all `i`. -/
theorem exists_mul_eq_of_forall_dvd_mul {ι : Type*} {c a : α} (s : Finset ι) (b : ι → α)
    (h : ∀ i ∈ s, c ∣ a * b i) :
    ∃ d e, c = d * e ∧ d ∣ a ∧ ∀ i ∈ s, e ∣ b i := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨c, 1, (mul_one c).symm, dvd_zero c, fun i _ ↦ one_dvd _⟩
  revert h
  induction s using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨1, c, (one_mul c).symm, one_dvd _, by simp⟩
  | @insert i₀ s hi₀ ih =>
    intro h
    obtain ⟨d, e, hde, hda, heb⟩ := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    obtain ⟨a', rfl⟩ := hda
    have hd0 : d ≠ 0 := fun hz ↦ ha (by simp [hz])
    have hdvd : d * e ∣ d * (a' * b i₀) := by
      have := h i₀ (Finset.mem_insert_self _ _)
      rwa [hde, mul_assoc] at this
    obtain ⟨e₁, e₂, he1, he2, hee⟩ :=
      exists_dvd_and_dvd_of_dvd_mul ((mul_dvd_mul_iff_left hd0).mp hdvd)
    refine ⟨d * e₁, e₂, by rw [hde, hee, mul_assoc], mul_dvd_mul_left d he1, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact he2
    · exact dvd_trans ⟨e₁, by rw [hee, mul_comm]⟩ (heb i hi)

/-- **Riesz interpolation, two families.** If `c` divides `a i * b j` for all `i`, `j` in finite
index sets, then `c` splits as `d * e` with `d ∣ a i` for all `i` and `e ∣ b j` for all `j`. -/
theorem exists_mul_eq_of_forall_dvd_mul₂ {ι κ : Type*} {c : α} (s : Finset ι) (t : Finset κ)
    (a : ι → α) (b : κ → α) (h : ∀ i ∈ s, ∀ j ∈ t, c ∣ a i * b j) :
    ∃ d e, c = d * e ∧ (∀ i ∈ s, d ∣ a i) ∧ ∀ j ∈ t, e ∣ b j := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨c, 1, (mul_one c).symm, by simp, fun j _ ↦ one_dvd _⟩
  | @insert i₀ s hi₀ ih =>
    intro h
    obtain ⟨d, e, hde, hda, heb⟩ := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    rcases eq_or_ne e 0 with rfl | he0
    · refine ⟨1, 0, ?_, fun i _ ↦ one_dvd _, fun j hj ↦ heb j hj⟩
      rw [hde, mul_zero, one_mul]
    · have hb : ∀ j ∈ t, ∃ x, b j = e * x := fun j hj ↦ heb j hj
      choose b' hb' using hb
      have hstep : ∀ x ∈ t.attach, d ∣ a i₀ * b' x.val x.property := by
        rintro ⟨j, hj⟩ -
        have hc := h i₀ (Finset.mem_insert_self _ _) j hj
        rw [hb' j hj, hde] at hc
        refine (mul_dvd_mul_iff_left he0).mp ?_
        calc e * d = d * e := mul_comm _ _
          _ ∣ a i₀ * (e * b' j hj) := hc
          _ = e * (a i₀ * b' j hj) := mul_left_comm _ _ _
      obtain ⟨d₁, e₁, hd1, hd1a, he1b⟩ :=
        exists_mul_eq_of_forall_dvd_mul (c := d) (a := a i₀) t.attach
          (fun x ↦ b' x.val x.property) hstep
      refine ⟨d₁, e₁ * e, by rw [hde, hd1, mul_assoc], fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hd1a
        · exact dvd_trans ⟨e₁, hd1⟩ (hda i hi)
      · rw [hb' j hj, mul_comm e]
        exact mul_dvd_mul_right (he1b ⟨j, hj⟩ (Finset.mem_attach _ _)) e

end Riesz

/-! ## Cohn's theorem: `R[X]` is Schreier when `R` is -/

section PolynomialSchreier

variable {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [DecompositionMonoid R]

/-- Over a Schreier domain every constant polynomial is primal in `R[X]`. This is the heart of
Cohn's argument: Kronecker's lemma turns `C c ∣ f * g` into coefficientwise divisibilities
`c ∣ f.coeff i * g.coeff j`, and Riesz interpolation in `R` splits `c` accordingly. -/
theorem isPrimal_C (c : R) : IsPrimal (C c : R[X]) := by
  intro f g h
  obtain ⟨d, e, hde, hd, he⟩ :=
    exists_mul_eq_of_forall_dvd_mul₂ (c := c) (Finset.range (f.natDegree + 1))
      (Finset.range (g.natDegree + 1)) (fun i ↦ f.coeff i) (fun j ↦ g.coeff j)
      (fun i _ j _ ↦ dvd_coeff_mul_coeff_of_C_dvd_mul h i j)
  refine ⟨C d, C e, ?_, ?_, by rw [hde, map_mul]⟩
  · rw [C_dvd_iff_dvd_coeff]
    intro i
    by_cases hi : i < f.natDegree + 1
    · exact hd i (Finset.mem_range.mpr hi)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact dvd_zero _
  · rw [C_dvd_iff_dvd_coeff]
    intro j
    by_cases hj : j < g.natDegree + 1
    · exact he j (Finset.mem_range.mpr hj)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact dvd_zero _

omit [IsIntegrallyClosed R] [DecompositionMonoid R] in
/-- Clearing denominators: every polynomial over the fraction field becomes the image of a
polynomial over `R` after multiplying by a nonzero constant. -/
theorem exists_C_mul_eq_map (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (P : K[X]) :
    ∃ s : R, s ≠ 0 ∧ ∃ Q : R[X], Q.map (algebraMap R K) = C (algebraMap R K s) * P := by
  obtain ⟨b, hb, hbe⟩ :=
    IsLocalization.integerNormalization_spec (M := nonZeroDivisors R) (S := K) P
  refine ⟨b, mem_nonZeroDivisors_iff_ne_zero.mp hb,
    IsLocalization.integerNormalization (nonZeroDivisors R) P, ?_⟩
  rw [hbe]
  ext n
  simp [Algebra.smul_def]

omit [IsIntegrallyClosed R] [DecompositionMonoid R] in
/-- A divisor of a nonzero constant is a constant. -/
theorem eq_C_of_dvd_C {s : R} (hs : s ≠ 0) {u w : R[X]} (h : u * w = C s) :
    ∃ r : R, u = C r := by
  have hC : (C s : R[X]) ≠ 0 := by simpa using hs
  have hu : u ≠ 0 := by rintro rfl; simp at h; exact hC h.symm
  have hw : w ≠ 0 := by rintro rfl; simp at h; exact hC h.symm
  have hdeg := Polynomial.natDegree_mul hu hw
  rw [h, Polynomial.natDegree_C] at hdeg
  exact ⟨u.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero (by omega)⟩

/-- **Cohn's theorem** (*Bezout rings and their subrings*, Thm 2.7): the polynomial ring over a
Schreier domain is again a pre-Schreier domain. -/
theorem isPrimal_polynomial (a : R[X]) : IsPrimal a := by
  intro b c hdvd
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨a, 1, dvd_zero a, one_dvd c, (mul_one a).symm⟩
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨1, a, one_dvd b, dvd_zero a, (one_mul a).symm⟩
  set K := FractionRing R with hKdef
  set φ := Polynomial.mapRingHom (algebraMap R K) with hφ
  have hφinj : Function.Injective φ :=
    Polynomial.map_injective _ (IsFractionRing.injective R K)
  have hφC : ∀ r : R, φ (C r) = C (algebraMap R K r) := by
    intro r; simp [hφ]
  -- split in `K[X]`, which is a UFD
  have hK : φ a ∣ φ b * φ c := by rw [← map_mul]; exact map_dvd φ hdvd
  obtain ⟨B₁, C₁, hB₁, hC₁, haBC⟩ := exists_dvd_and_dvd_of_dvd_mul hK
  obtain ⟨s, hs, B', hB'⟩ := exists_C_mul_eq_map (R := R) K B₁
  obtain ⟨t, ht, C', hC'⟩ := exists_C_mul_eq_map (R := R) K C₁
  have hmapB' : φ B' = C (algebraMap R K s) * B₁ := hB'
  have hmapC' : φ C' = C (algebraMap R K t) * C₁ := hC'
  -- `a * C (s * t) = B' * C'`
  have h6 : a * C (s * t) = B' * C' := by
    refine hφinj ?_
    rw [map_mul φ a (C (s * t)), map_mul φ B' C', hmapB', hmapC', hφC, haBC]
    simp only [map_mul]
    ring
  -- `B'` divides a constant multiple of `b`, and `C'` a constant multiple of `c`
  obtain ⟨U, hU⟩ := hB₁
  obtain ⟨v, hv, U', hU'⟩ := exists_C_mul_eq_map (R := R) K U
  have hmapU' : φ U' = C (algebraMap R K v) * U := hU'
  have h7 : B' ∣ C (s * v) * b := by
    refine ⟨U', hφinj ?_⟩
    rw [map_mul φ (C (s * v)) b, map_mul φ B' U', hmapB', hmapU', hφC, hU]
    simp only [map_mul]
    ring
  obtain ⟨W, hW⟩ := hC₁
  obtain ⟨w, hw, W', hW'⟩ := exists_C_mul_eq_map (R := R) K W
  have hmapW' : φ W' = C (algebraMap R K w) * W := hW'
  have h8 : C' ∣ C (t * w) * c := by
    refine ⟨W', hφinj ?_⟩
    rw [map_mul φ (C (t * w)) c, map_mul φ C' W', hmapC', hmapW', hφC, hW]
    simp only [map_mul]
    ring
  -- peel the constant `C (s * t)` off `B' * C'`
  have hst0 : (C (s * t) : R[X]) ≠ 0 := by simpa using mul_ne_zero hs ht
  obtain ⟨p, q, hp, hq, hpq⟩ := isPrimal_C (s * t) (⟨a, by rw [← h6]; ring⟩ : C (s * t) ∣ B' * C')
  obtain ⟨B₂, rfl⟩ := hp
  obtain ⟨C₂, rfl⟩ := hq
  have h9 : a = B₂ * C₂ := by
    refine mul_left_cancel₀ hst0 ?_
    calc C (s * t) * a = a * C (s * t) := mul_comm _ _
      _ = p * B₂ * (q * C₂) := h6
      _ = (p * q) * (B₂ * C₂) := by ring
      _ = C (s * t) * (B₂ * C₂) := by rw [← hpq]
  -- strip the spurious constant from `B₂`
  have hsv0 : (C (s * v) : R[X]) ≠ 0 := by simpa using mul_ne_zero hs hv
  obtain ⟨m, hm⟩ := dvd_trans (Dvd.intro_left p rfl) h7
  obtain ⟨u₁, u₂, hu₁, hu₂, hu⟩ := isPrimal_C (s * v) (⟨b, hm.symm⟩ : C (s * v) ∣ B₂ * m)
  obtain ⟨B₃, rfl⟩ := hu₁
  obtain ⟨m₃, rfl⟩ := hu₂
  have hbB₃ : b = B₃ * m₃ := by
    refine mul_left_cancel₀ hsv0 ?_
    calc C (s * v) * b = u₁ * B₃ * (u₂ * m₃) := hm
      _ = (u₁ * u₂) * (B₃ * m₃) := by ring
      _ = C (s * v) * (B₃ * m₃) := by rw [← hu]
  obtain ⟨r₁, rfl⟩ := eq_C_of_dvd_C (mul_ne_zero hs hv) hu.symm
  -- and from `C₂`
  have htw0 : (C (t * w) : R[X]) ≠ 0 := by simpa using mul_ne_zero ht hw
  obtain ⟨n, hn⟩ := dvd_trans (Dvd.intro_left q rfl) h8
  obtain ⟨z₁, z₂, hz₁, hz₂, hz⟩ := isPrimal_C (t * w) (⟨c, hn.symm⟩ : C (t * w) ∣ C₂ * n)
  obtain ⟨C₃, rfl⟩ := hz₁
  obtain ⟨n₃, rfl⟩ := hz₂
  have hcC₃ : c = C₃ * n₃ := by
    refine mul_left_cancel₀ htw0 ?_
    calc C (t * w) * c = z₁ * C₃ * (z₂ * n₃) := hn
      _ = (z₁ * z₂) * (C₃ * n₃) := by ring
      _ = C (t * w) * (C₃ * n₃) := by rw [← hz]
  obtain ⟨r₂, rfl⟩ := eq_C_of_dvd_C (mul_ne_zero ht hw) hz.symm
  -- final splitting
  have hB₃0 : B₃ ≠ 0 := fun h ↦ hb (by rw [hbB₃, h, zero_mul])
  have hC₃0 : C₃ ≠ 0 := fun h ↦ hc (by rw [hcC₃, h, zero_mul])
  have hprod0 : B₃ * C₃ ≠ 0 := mul_ne_zero hB₃0 hC₃0
  have hfinal : (C (r₁ * r₂) : R[X]) ∣ m₃ * n₃ := by
    refine (mul_dvd_mul_iff_left hprod0).mp ?_
    have haeq : a = C (r₁ * r₂) * (B₃ * C₃) := by
      rw [h9, map_mul]; ring
    calc B₃ * C₃ * C (r₁ * r₂) = a := by rw [haeq]; ring
      _ ∣ b * c := hdvd
      _ = B₃ * C₃ * (m₃ * n₃) := by rw [hbB₃, hcC₃]; ring
  obtain ⟨w₁, w₂, hw₁, hw₂, hww⟩ := isPrimal_C (r₁ * r₂) hfinal
  refine ⟨w₁ * B₃, w₂ * C₃, ?_, ?_, ?_⟩
  · rw [hbB₃, mul_comm B₃ m₃]
    exact mul_dvd_mul_right hw₁ B₃
  · rw [hcC₃, mul_comm C₃ n₃]
    exact mul_dvd_mul_right hw₂ C₃
  · rw [h9]
    calc C r₁ * B₃ * (C r₂ * C₃) = C r₁ * C r₂ * (B₃ * C₃) := by ring
      _ = C (r₁ * r₂) * (B₃ * C₃) := by rw [map_mul]
      _ = w₁ * w₂ * (B₃ * C₃) := by rw [hww]
      _ = w₁ * B₃ * (w₂ * C₃) := by ring

/-- The polynomial ring over a Schreier domain is a decomposition monoid. -/
theorem decompositionMonoid_polynomial : DecompositionMonoid R[X] :=
  ⟨isPrimal_polynomial⟩

end PolynomialSchreier

end DartLean
