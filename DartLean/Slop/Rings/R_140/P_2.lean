module

public import DartLean.RingProperties.P_2.Def
public import DartLean.Slop.Rings.R_140.Def
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

namespace DartLean

open Polynomial

/-! # `RING_000140` is a division ring (`PROP_000002`) -/

/-- The norm form `N_{K/F}` of `K₁₄₀ = F₁₄₀(θ)`, `θ³ = 18θ − 18`, in the basis `1, θ, θ²`:
`N(x + yθ + zθ²) = x³ + 36x²z − 18xy² + 54xyz + 324xz² − 18y³ + 324yz² + 324z³`.
Its coefficients are rational integers (they come from `x³ − 18x + 18` alone), which is what lets
the non-representability of `11` be checked `11`-adically. -/
def N140 {R : Type*} [CommRing R] (x y z : R) : R :=
  x ^ 3 + 36 * x ^ 2 * z - 18 * x * y ^ 2 + 54 * x * y * z + 324 * x * z ^ 2
    - 18 * y ^ 3 + 324 * y * z ^ 2 + 324 * z ^ 3

theorem map_N140 {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (x y z : A) :
    f (N140 x y z) = N140 (f x) (f y) (f z) := by
  simp only [N140, map_add, map_sub, map_mul, map_pow, map_ofNat]

/-! ### The norm form in coordinates -/

theorem norm_ring_identity (X Y Z : K140) :
    (X + Y * θ140 + Z * θ140 ^ 2) * (X + Y * g140 + Z * g140 ^ 2)
      * (X + Y * G140 + Z * G140 ^ 2) = N140 X Y Z := by
  rw [g140_eq, G140, N140]
  linear_combination ((81 / 100) * sK140 ^ 2 * θ140 ^ 2 * Z ^ 3 - (81 / 200) * sK140 ^ 2 * θ140 ^ 2 * Y * Z ^ 2 - (27 / 40) * sK140 ^ 2 * θ140 ^ 2 * X * Z ^ 2 + (243 / 50) * sK140 ^ 2 * θ140 * Z ^ 3 + (81 / 100) * sK140 ^ 2 * θ140 * Y * Z ^ 2 - (81 / 200) * sK140 ^ 2 * θ140 * X * Z ^ 2 - (81 / 20) * θ140 ^ 2 * Z ^ 3 - (27 / 40) * θ140 ^ 2 * Y * Z ^ 2 - (81 / 40) * θ140 ^ 2 * X * Z ^ 2 + (3 / 20) * θ140 ^ 2 * X * Y ^ 2 - (3 / 10) * θ140 ^ 2 * X ^ 2 * Z + (729 / 100) * sK140 ^ 2 * Z ^ 3 + (243 / 20) * sK140 ^ 2 * Y * Z ^ 2 + (324 / 25) * sK140 ^ 2 * X * Z ^ 2 + (81 / 10) * θ140 * Z ^ 3 + (243 / 20) * θ140 * Y * Z ^ 2 - (9 / 10) * θ140 * Y ^ 3 + (81 / 40) * θ140 * X * Z ^ 2 + (27 / 10) * θ140 * X * Y * Z + (243 / 4) * Z ^ 3 + (1053 / 20) * Y * Z ^ 2 - (27 / 10) * Y ^ 3 + (324 / 5) * X * Z ^ 2 + (81 / 10) * X * Y * Z - (18 / 5) * X * Y ^ 2 + (36 / 5) * X ^ 2 * Z) * sK140_sq + ((1 / 625) * sK140 ^ 4 * θ140 ^ 7 * Z ^ 3 + (6 / 625) * sK140 ^ 4 * θ140 ^ 6 * Z ^ 3 + (1 / 625) * sK140 ^ 4 * θ140 ^ 6 * Y * Z ^ 2 - (33 / 1250) * sK140 ^ 4 * θ140 ^ 5 * Z ^ 3 + (6 / 625) * sK140 ^ 4 * θ140 ^ 5 * Y * Z ^ 2 + (1 / 625) * sK140 ^ 4 * θ140 ^ 5 * X * Z ^ 2 - (9 / 50) * sK140 ^ 4 * θ140 ^ 4 * Z ^ 3 - (33 / 1250) * sK140 ^ 4 * θ140 ^ 4 * Y * Z ^ 2 + (6 / 625) * sK140 ^ 4 * θ140 ^ 4 * X * Z ^ 2 - (1 / 50) * sK140 ^ 2 * θ140 ^ 5 * Z ^ 3 + (2241 / 10000) * sK140 ^ 4 * θ140 ^ 3 * Z ^ 3 - (9 / 50) * sK140 ^ 4 * θ140 ^ 3 * Y * Z ^ 2 - (33 / 1250) * sK140 ^ 4 * θ140 ^ 3 * X * Z ^ 2 - (3 / 50) * sK140 ^ 2 * θ140 ^ 4 * Z ^ 3 + (1 / 50) * sK140 ^ 2 * θ140 ^ 4 * Y * Z ^ 2 + (702 / 625) * sK140 ^ 4 * θ140 ^ 2 * Z ^ 3 + (2241 / 10000) * sK140 ^ 4 * θ140 ^ 2 * Y * Z ^ 2 - (9 / 50) * sK140 ^ 4 * θ140 ^ 2 * X * Z ^ 2 + (3 / 40) * sK140 ^ 2 * θ140 ^ 3 * Z ^ 3 + (3 / 50) * sK140 ^ 2 * θ140 ^ 3 * Y * Z ^ 2 + (3 / 50) * sK140 ^ 2 * θ140 ^ 3 * X * Z ^ 2 - (27 / 40) * sK140 ^ 4 * θ140 * Z ^ 3 + (702 / 625) * sK140 ^ 4 * θ140 * Y * Z ^ 2 + (2241 / 10000) * sK140 ^ 4 * θ140 * X * Z ^ 2 - (3 / 40) * sK140 ^ 2 * θ140 ^ 2 * Y * Z ^ 2 - (1 / 25) * sK140 ^ 2 * θ140 ^ 2 * Y ^ 3 + (9 / 50) * sK140 ^ 2 * θ140 ^ 2 * X * Z ^ 2 + (3 / 25) * sK140 ^ 2 * θ140 ^ 2 * X * Y * Z - (81 / 200) * sK140 ^ 4 * Z ^ 3 - (27 / 40) * sK140 ^ 4 * Y * Z ^ 2 + (702 / 625) * sK140 ^ 4 * X * Z ^ 2 + (1 / 16) * θ140 ^ 3 * Z ^ 3 - (9 / 20) * sK140 ^ 2 * θ140 * Z ^ 3 - (3 / 25) * sK140 ^ 2 * θ140 * Y ^ 3 - (9 / 40) * sK140 ^ 2 * θ140 * X * Z ^ 2 + (9 / 25) * sK140 ^ 2 * θ140 * X * Y * Z - (1 / 25) * sK140 ^ 2 * θ140 * X * Y ^ 2 + (2 / 25) * sK140 ^ 2 * θ140 * X ^ 2 * Z - (3 / 16) * θ140 ^ 2 * Y * Z ^ 2 - (27 / 20) * sK140 ^ 2 * Z ^ 3 + (9 / 20) * sK140 ^ 2 * Y * Z ^ 2 + (3 / 20) * sK140 ^ 2 * Y ^ 3 - (9 / 20) * sK140 ^ 2 * X * Y * Z - (3 / 25) * sK140 ^ 2 * X * Y ^ 2 + (6 / 25) * sK140 ^ 2 * X ^ 2 * Z + (9 / 8) * θ140 * Z ^ 3 + (9 / 16) * θ140 * X * Z ^ 2 - (9 / 8) * Z ^ 3 - (27 / 8) * Y * Z ^ 2 + (1 / 4) * Y ^ 3 - (3 / 4) * X * Y * Z) * θ140_cubic

theorem norm_coords140 (x y z : F140) :
    (algebraMap F140 K140 x + algebraMap F140 K140 y * θ140
        + algebraMap F140 K140 z * θ140 ^ 2) *
      σ140 (algebraMap F140 K140 x + algebraMap F140 K140 y * θ140
        + algebraMap F140 K140 z * θ140 ^ 2) *
      σ140 (σ140 (algebraMap F140 K140 x + algebraMap F140 K140 y * θ140
        + algebraMap F140 K140 z * θ140 ^ 2))
      = algebraMap F140 K140 (N140 x y z) := by
  have h1 : σ140 (algebraMap F140 K140 x + algebraMap F140 K140 y * θ140
      + algebraMap F140 K140 z * θ140 ^ 2)
      = algebraMap F140 K140 x + algebraMap F140 K140 y * g140
        + algebraMap F140 K140 z * g140 ^ 2 := by
    rw [σ140_apply, σ140A_lin, σ140A_θ]
  have h2 : σ140 (algebraMap F140 K140 x + algebraMap F140 K140 y * g140
      + algebraMap F140 K140 z * g140 ^ 2)
      = algebraMap F140 K140 x + algebraMap F140 K140 y * G140
        + algebraMap F140 K140 z * G140 ^ 2 := by
    rw [σ140_apply, σ140A_lin, σ140A_g140_eq]
  rw [h1, h2, norm_ring_identity, map_N140]

/-! ### `11` is not a norm: the `11`-adic obstruction -/

instance : Fact (Nat.Prime 11) := ⟨by decide⟩

@[simp, norm_cast]
theorem padicInt_coe_ofNat (m : ℕ) [m.AtLeastTwo] :
    ((OfNat.ofNat m : ℤ_[11]) : ℚ_[11]) = OfNat.ofNat m := by
  rw [show (OfNat.ofNat m : ℤ_[11]) = ((OfNat.ofNat m : ℕ) : ℤ_[11]) from (Nat.cast_ofNat).symm,
    PadicInt.coe_natCast, Nat.cast_ofNat]

/-- Mod `11`, `N₁₄₀` is the norm form of `𝔽₁₁³ / 𝔽₁₁`, hence vanishes only at the origin.  This
is exactly the statement that `x³ − 18x + 18` is irreducible mod `11`, i.e. that `11` is inert in
the cubic extension. -/
theorem N140_zmod_eleven (x y z : ZMod 11) (h : N140 x y z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  revert x y z
  decide

theorem padicInt_dvd_iff (x : ℤ_[11]) : PadicInt.toZMod x = 0 ↔ (11 : ℤ_[11]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  norm_num

theorem N140_padicInt_dvd {A B C : ℤ_[11]} (h : (11 : ℤ_[11]) ∣ N140 A B C) :
    (11 : ℤ_[11]) ∣ A ∧ (11 : ℤ_[11]) ∣ B ∧ (11 : ℤ_[11]) ∣ C := by
  have hz : N140 (PadicInt.toZMod A) (PadicInt.toZMod B) (PadicInt.toZMod C) = 0 := by
    rw [← map_N140, padicInt_dvd_iff]
    exact h
  obtain ⟨h1, h2, h3⟩ := N140_zmod_eleven _ _ _ hz
  exact ⟨(padicInt_dvd_iff A).mp h1, (padicInt_dvd_iff B).mp h2, (padicInt_dvd_iff C).mp h3⟩

theorem eleven_not_isUnit : ¬ IsUnit (11 : ℤ_[11]) := by
  rw [PadicInt.isUnit_iff]
  have : ‖(11 : ℤ_[11])‖ = (11 : ℝ)⁻¹ := by
    simpa using PadicInt.norm_p (p := 11)
  rw [this]
  norm_num

theorem eleven_ne_zero_padicInt : (11 : ℤ_[11]) ≠ 0 := by
  intro h
  have hn : ‖(11 : ℤ_[11])‖ = (11 : ℝ)⁻¹ := by simpa using PadicInt.norm_p (p := 11)
  rw [h, norm_zero] at hn
  norm_num at hn

theorem N140_homogeneous {R : Type*} [CommRing R] (t x y z : R) :
    N140 (t * x) (t * y) (t * z) = t ^ 3 * N140 x y z := by
  simp only [N140]; ring

/-- **Descent.**  `N₁₄₀(A,B,C) = 11^{3k+1}` is impossible in `ℤ₁₁`: mod-`11` anisotropy divides
`A, B, C` by `11`, which divides `N` by `11³`, so the exponent stays `≡ 1 (mod 3)` forever. -/
theorem N140_padicInt_descent :
    ∀ k : ℕ, ∀ A B C : ℤ_[11], N140 A B C ≠ 11 ^ (3 * k + 1) := by
  intro k
  induction k with
  | zero =>
    intro A B C h
    obtain ⟨⟨A', rfl⟩, ⟨B', rfl⟩, ⟨C', rfl⟩⟩ :=
      N140_padicInt_dvd (A := A) (B := B) (C := C) ⟨1, by rw [h]; norm_num⟩
    rw [N140_homogeneous] at h
    have h3 : (11 : ℤ_[11]) * ((11 : ℤ_[11]) ^ 2 * N140 A' B' C' - 1) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h3 with h' | h'
    · exact eleven_ne_zero_padicInt h'
    · exact eleven_not_isUnit ⟨⟨11, 11 * N140 A' B' C', by linear_combination h',
        by linear_combination h'⟩, rfl⟩
  | succ k ih =>
    intro A B C h
    obtain ⟨⟨A', rfl⟩, ⟨B', rfl⟩, ⟨C', rfl⟩⟩ :=
      N140_padicInt_dvd (A := A) (B := B) (C := C) ⟨11 ^ (3 * k + 3), by rw [h]; ring⟩
    rw [N140_homogeneous] at h
    have hexp : (11 : ℤ_[11]) ^ (3 * (k + 1) + 1) = 11 ^ 3 * 11 ^ (3 * k + 1) := by ring
    rw [hexp] at h
    exact ih A' B' C' (mul_left_cancel₀ (pow_ne_zero 3 eleven_ne_zero_padicInt) h)

/-- **`11` is not a norm from the unramified cubic extension of `ℚ₁₁`.**  (Scaling by `11` scales
`N₁₄₀` by `11³`, so the valuation of a nonzero value of `N₁₄₀` is always a multiple of `3`.) -/
theorem N140_padic_ne_eleven (a b c : ℚ_[11]) : N140 a b c ≠ 11 := by
  intro h
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖a‖ + ‖b‖ + ‖c‖ < 11 ^ n :=
    pow_unbounded_of_one_lt _ (by norm_num)
  have hp : ‖(11 : ℚ_[11])‖ = (11 : ℝ)⁻¹ := by
    simpa using Padic.norm_p (p := 11)
  have key : ∀ w : ℚ_[11], ‖w‖ < 11 ^ n → ‖(11 : ℚ_[11]) ^ n * w‖ ≤ 1 := by
    intro w hw
    rw [norm_mul, norm_pow, hp]
    have h1 : ((11 : ℝ)⁻¹) ^ n * ‖w‖ < ((11 : ℝ)⁻¹) ^ n * 11 ^ n :=
      mul_lt_mul_of_pos_left hw (by positivity)
    have h2 : ((11 : ℝ)⁻¹) ^ n * (11 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    linarith
  have ha : ‖a‖ < 11 ^ n := by linarith [norm_nonneg b, norm_nonneg c]
  have hb : ‖b‖ < 11 ^ n := by linarith [norm_nonneg a, norm_nonneg c]
  have hc : ‖c‖ < 11 ^ n := by linarith [norm_nonneg a, norm_nonneg b]
  set A : ℤ_[11] := ⟨(11 : ℚ_[11]) ^ n * a, key a ha⟩ with hA
  set B : ℤ_[11] := ⟨(11 : ℚ_[11]) ^ n * b, key b hb⟩ with hB
  set C : ℤ_[11] := ⟨(11 : ℚ_[11]) ^ n * c, key c hc⟩ with hC
  refine N140_padicInt_descent n A B C ?_
  have hinj : Function.Injective ((↑) : ℤ_[11] → ℚ_[11]) := Subtype.val_injective
  apply hinj
  rw [show ((N140 A B C : ℤ_[11]) : ℚ_[11])
      = N140 ((A : ℚ_[11])) ((B : ℚ_[11])) ((C : ℚ_[11])) from
    map_N140 PadicInt.Coe.ringHom A B C]
  have hAv : (A : ℚ_[11]) = (11 : ℚ_[11]) ^ n * a := rfl
  have hBv : (B : ℚ_[11]) = (11 : ℚ_[11]) ^ n * b := rfl
  have hCv : (C : ℚ_[11]) = (11 : ℚ_[11]) ^ n * c := rfl
  rw [hAv, hBv, hCv, N140_homogeneous, h]
  have h11 : ((11 : ℤ_[11]) : ℚ_[11]) = 11 := padicInt_coe_ofNat 11
  push_cast [h11]
  ring

/-! ### The `11`-adic place of `F₁₄₀` -/

/-- `x⁴ + 5x + 5` has a root in `ℤ₁₁`: `1` is a simple root mod `11` (`1 + 5 + 5 = 11`, and the
derivative `4 + 5 = 9` is a unit), so Hensel lifts it. -/
theorem exists_root_padic : ∃ w : ℤ_[11], w ^ 4 + 5 * w + 5 = 0 := by
  have hq : Polynomial.derivative q140Z = 4 * X ^ 3 + 5 := by simp [q140Z]
  have hf : Polynomial.aeval (1 : ℤ_[11]) q140Z = 11 := by norm_num [q140Z, map_ofNat]
  have hd : Polynomial.aeval (1 : ℤ_[11]) (Polynomial.derivative q140Z) = 9 := by
    rw [hq]; norm_num [map_ofNat]
  have h9 : ‖(9 : ℤ_[11])‖ = 1 := by
    have hcast : ((9 : ℤ) : ℤ_[11]) = (9 : ℤ_[11]) := by push_cast; ring
    have hlt : ¬ ‖((9 : ℤ) : ℤ_[11])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]
      decide
    rw [hcast] at hlt
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hlt)
  have hnorm : ‖Polynomial.aeval (1 : ℤ_[11]) q140Z‖
      < ‖Polynomial.aeval (1 : ℤ_[11]) (Polynomial.derivative q140Z)‖ ^ 2 := by
    rw [hf, hd, h9, one_pow]
    have hp : ‖(11 : ℤ_[11])‖ = (11 : ℝ)⁻¹ := by simpa using PadicInt.norm_p (p := 11)
    rw [hp]
    norm_num
  obtain ⟨w, hw, -⟩ := hensels_lemma (F := q140Z) (a := (1 : ℤ_[11])) hnorm
  exact ⟨w, by simpa only [q140Z, map_add, map_mul, map_pow, map_ofNat,
    Polynomial.aeval_X] using hw⟩

/-- An embedding `F₁₄₀ ↪ ℚ₁₁`: the `11`-adic place of `F₁₄₀` coming from the simple root of
`x⁴+5x+5` mod `11`.  Its existence is the whole content of the division-algebra claim. -/
noncomputable def ψ140 : F140 →+* ℚ_[11] :=
  AdjoinRoot.lift (Rat.castHom ℚ_[11]) ((exists_root_padic.choose : ℤ_[11]) : ℚ_[11]) (by
    have hw0 := exists_root_padic.choose_spec
    have hw : ((exists_root_padic.choose : ℤ_[11]) : ℚ_[11]) ^ 4
        + 5 * ((exists_root_padic.choose : ℤ_[11]) : ℚ_[11]) + 5 = 0 := by
      have h5 : ((5 : ℤ_[11]) : ℚ_[11]) = 5 := padicInt_coe_ofNat 5
      have := congrArg (fun t : ℤ_[11] => (t : ℚ_[11])) hw0
      push_cast [h5] at this
      linear_combination this
    simpa only [q140, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_ofNat] using hw)

/-! ### `11` is not a norm from `K₁₄₀` -/

theorem eleven_not_norm_F140 (x y z : F140) : N140 x y z ≠ 11 := by
  intro h
  refine N140_padic_ne_eleven (ψ140 x) (ψ140 y) (ψ140 z) ?_
  rw [← map_N140, h, map_ofNat]

theorem eleven_not_norm (μ : K140) : μ * σ140 μ * σ140 (σ140 μ) ≠ 11 := by
  obtain ⟨x, y, z, rfl⟩ := exists_coords140 μ
  rw [norm_coords140]
  intro h
  refine eleven_not_norm_F140 x y z ((algebraMap F140 K140).injective ?_)
  rw [h, map_ofNat]

/-- `RING_000140` is a division ring. -/
theorem R_140_isDivisionRing : IsDivisionRing R_140 where
  nontrivial := inferInstance
  forall_isUnit := Cyclic3.isUnit_of_ne_zero eleven_not_norm

/-- **`PROP_000002` holds for `RING_000140`**, as DART records. -/
@[dart_ring_property]
theorem P_2_R_140 : P_2 R_140 := R_140_isDivisionRing


end DartLean
