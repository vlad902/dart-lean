module

public import DartLean.Slop.Rings.R_70.Toeplitz
public import DartLean.Slop.Rings.R_70.ShiftPair
public import DartLean.Slop.Regular.EndVonNeumannRegular
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

namespace DartLean

/-! # `RING_000070` is von Neumann regular

DART records `PROP_000014` for `RING_000070` citing Goodearl, *Von Neumann Regular Rings*,
Example 4.26 — Bergman's ring, there presented as
`S = {x ∈ End_F(F[[t]]) : x agrees with multiplication by some Laurent series on some t^n F[[t]]}`.
Goodearl's proof is: the "symbol" map `S → F((t))` is a surjective ring map whose kernel
`I` (the finite-rank elements) is a regular ideal, and `S/I` is a field, hence regular; and a ring
with a regular ideal and regular quotient is regular.

Šter's matrix form (this repo's `R_70`) is the opposite ring, and the same proof works.  We avoid
constructing the Laurent-series quotient by normalising the order first:

* `I = {f : ∃ n, RowsVanish n f}` is exactly the finite-rank part, and every such `f` is regular
  **inside** `R_70` — a quasi-inverse `g` of `f` in `End_F(V)` can be replaced by `g f g`, whose
  rows vanish eventually by `exists_rowsVanish_mul` (`regular_of_rowsVanish`).
* If `f ∉ I` it has a well-defined order `d` and nonzero leading coefficient (`Order.lean`).
  Multiplying on the right by `shiftUp^d` (for `d ≥ 0`) or by `toep(X^{-d})` (for `d < 0`) — both
  in `R_70` — normalises the order to `0` (`exists_shift_ordGe_zero`).
* An element `f'` of order `0` differs from `toep τ` by an element of `I`, where `τ : F⟦X⟧` reads
  off the diagonals (`rowsVanish_sub_toep`), and `τ` has invertible constant term, so
  `toep τ * toep τ⁻¹ = 1`: `f` has a **right inverse modulo `I`**.
* The standard patch `y = y₀ + (1 - y₀ f) p (1 - f y₀)`, with `p` a quasi-inverse of
  `u = f - f y₀ f ∈ I`, then satisfies `f y f = f`.

Everything happens inside the subring, so there is no appeal to the Laurent-series
isomorphism. -/

open Finsupp

universe u

variable {F : Type u} [Field F]

/-! ### Reading off the symbol as a power series -/

/-- The power series of diagonal entries of `f`, read from row `n` on. -/
noncomputable def psym (n : ℕ) (f : E_70 F) : PowerSeries F :=
  PowerSeries.mk (fun k => entry_70 f n (n + k))

/-- An element which is upper triangular from row `n` on differs from the Toeplitz matrix of its
symbol by a matrix with only finitely many nonzero rows. -/
theorem rowsVanish_sub_toep {f : E_70 F} {n : ℕ}
    (hT : ∀ i j : ℕ, n ≤ i → entry_70 f (i + 1) (j + 1) = entry_70 f i j)
    (hO : ∀ i j : ℕ, n ≤ i → j < i → entry_70 f i j = 0) :
    RowsVanish n (f - toep (psym n f)) := by
  refine rowsVanish_of_entry fun i j hi => ?_
  rw [entry_70_sub, entry_toep, sub_eq_zero]
  by_cases h : i ≤ j
  · rw [ite_eq_left h, psym, PowerSeries.coeff_mk]
    obtain ⟨t, rfl⟩ : ∃ t, i = n + t := ⟨i - n, by omega⟩
    have hdc := entry_70_diag_const hT n (n + (j - (n + t))) t le_rfl
    rw [show (n + (j - (n + t))) + t = j by omega] at hdc
    exact hdc
  · rw [ite_eq_right h, hO i j hi (by omega)]

/-- If `f` has order `≥ d` for *every* `d`, its tail is identically zero. -/
theorem rowsVanish_of_forall_ordGe {f : E_70 F} {n : ℕ}
    (hT : ∀ i j : ℕ, n ≤ i → entry_70 f (i + 1) (j + 1) = entry_70 f i j)
    (h : ∀ d : ℤ, OrdGe f d) : RowsVanish n f := by
  refine rowsVanish_of_entry fun i j hi => ?_
  obtain ⟨m, hm⟩ := h ((j : ℤ) - (i : ℤ) + 1)
  have h1 : entry_70 f (i + m) (j + m) = entry_70 f i j := entry_70_diag_const hT i j m hi
  rw [← h1]
  refine hm (i + m) (j + m) (by omega) ?_
  push_cast
  omega

/-! ### Shifting the order to zero -/

theorem shiftUp_pow_apply (k j : ℕ) :
    ((shiftUp : E_70 F) ^ k) (e_70 j) = e_70 (j + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ']
      change (shiftUp : E_70 F) (((shiftUp : E_70 F) ^ k) (e_70 j)) = e_70 (j + (k + 1))
      rw [ih, e_70, shiftUp_single]
      rfl

theorem entry_mul_shiftUp_pow (x : E_70 F) (k i j : ℕ) :
    entry_70 (x * shiftUp ^ k) i j = entry_70 x i (j + k) := by
  change x ((shiftUp ^ k) (e_70 j)) i = _
  rw [shiftUp_pow_apply]
  rfl

theorem toep_X_pow_apply (m j : ℕ) :
    (toep ((PowerSeries.X : PowerSeries F) ^ m)) (e_70 j) = if m ≤ j then e_70 (j - m) else 0 := by
  refine Finsupp.ext fun i => ?_
  have hent : (toep ((PowerSeries.X : PowerSeries F) ^ m)) (e_70 j) i
      = entry_70 (toep ((PowerSeries.X : PowerSeries F) ^ m)) i j := rfl
  rw [hent, entry_toep, PowerSeries.coeff_X_pow]
  by_cases hmj : m ≤ j
  · rw [ite_eq_left hmj]
    by_cases hij : i ≤ j
    · rw [ite_eq_left hij, e_70, Finsupp.single_apply]
      by_cases hh : j - i = m
      · rw [ite_eq_left hh, ite_eq_left (by omega)]
      · rw [ite_eq_right hh, ite_eq_right (by omega)]
    · rw [ite_eq_right hij, e_70, Finsupp.single_apply, ite_eq_right (by omega)]
  · rw [ite_eq_right hmj]
    by_cases hij : i ≤ j
    · rw [ite_eq_left hij, ite_eq_right (by omega)]
      rfl
    · rw [ite_eq_right hij]
      rfl

theorem entry_mul_toep_X_pow (x : E_70 F) (m i j : ℕ) :
    entry_70 (x * toep ((PowerSeries.X : PowerSeries F) ^ m)) i j
      = if m ≤ j then entry_70 x i (j - m) else 0 := by
  change x ((toep ((PowerSeries.X : PowerSeries F) ^ m)) (e_70 j)) i = _
  rw [toep_X_pow_apply]
  by_cases hmj : m ≤ j
  · rw [ite_eq_left hmj, ite_eq_left hmj]; rfl
  · rw [ite_eq_right hmj, ite_eq_right hmj, map_zero]
    rfl

/-- Right multiplication by a shift normalises the order of `f` to `0`, keeping the leading
coefficient. -/
theorem exists_shift_ordGe_zero {x : E_70 F} {d : ℤ} {c : F}
    (ho : OrdGe x d) (hl : Lead x d c) :
    ∃ v : E_70 F, Toeplitz_70 v ∧ OrdGe (x * v) 0 ∧ Lead (x * v) 0 c := by
  obtain ⟨n₀, hn₀⟩ := ho
  obtain ⟨n₁, hn₁⟩ := hl
  by_cases hd : 0 ≤ d
  · -- `d ≥ 0`: multiply by `shiftUp ^ d`
    set k : ℕ := d.toNat with hk
    have hkc : (k : ℤ) = d := Int.toNat_of_nonneg hd
    refine ⟨shiftUp ^ k, ((R_70sub F).pow_mem toeplitz_70_shiftUp k), ⟨n₀, fun i j hi hij => ?_⟩,
      ⟨n₁, fun i j hi hij => ?_⟩⟩
    · rw [entry_mul_shiftUp_pow]
      exact hn₀ i (j + k) hi (by push_cast; omega)
    · rw [entry_mul_shiftUp_pow]
      exact hn₁ i (j + k) hi (by push_cast; omega)
  · -- `d < 0`: multiply by `toep (X ^ (-d))`
    have hd' : d < 0 := by omega
    set m : ℕ := (-d).toNat with hm
    have hmc : (m : ℤ) = -d := Int.toNat_of_nonneg (by omega)
    refine ⟨toep ((PowerSeries.X : PowerSeries F) ^ m), toeplitz_70_toep _,
      ⟨n₀, fun i j hi hij => ?_⟩, ⟨n₁ + m, fun i j hi hij => ?_⟩⟩
    · rw [entry_mul_toep_X_pow]
      by_cases hmj : m ≤ j
      · rw [ite_eq_left hmj]
        refine hn₀ i (j - m) hi ?_
        have : ((j - m : ℕ) : ℤ) = (j : ℤ) - m := by omega
        omega
      · rw [ite_eq_right hmj]
    · rw [entry_mul_toep_X_pow, ite_eq_left (by omega)]
      refine hn₁ i (j - m) (by omega) ?_
      have : ((j - m : ℕ) : ℤ) = (j : ℤ) - m := by omega
      omega

/-! ### The finite-rank part is a regular ideal -/

/-- Every matrix with finitely many nonzero rows has a quasi-inverse **inside** `R_70`: replace a
quasi-inverse `g` from `End_F(V)` by `g x g`, whose rows vanish eventually. -/
theorem regular_of_rowsVanish {x : E_70 F} {n : ℕ} (hx : RowsVanish n x) :
    ∃ y : E_70 F, Toeplitz_70 y ∧ x * y * x = x := by
  obtain ⟨g, hg⟩ := EndVNR.exists_comp_comp_eq (K := F) (V := V_70 F) (W := V_70 F) x
  have hxg : x * g * x = x := hg
  obtain ⟨m, hm⟩ := exists_rowsVanish_mul g (hx.mul_right g)
  refine ⟨g * x * g, toeplitz_70_of_rowsVanish (by rwa [← mul_assoc] at hm), ?_⟩
  calc x * (g * x * g) * x = (x * g * x) * (g * x) := by simp only [mul_assoc]
    _ = x * (g * x) := by rw [hxg]
    _ = x * g * x := by rw [mul_assoc]
    _ = x := hxg

/-! ### The main theorem -/

/-- **An element of `R_70` that is not of finite rank has a right inverse modulo the finite-rank
ideal.**  Normalise the order to `0` by a shift, read off the power series `τ` of the tail, and
use `toep τ * toep τ⁻¹ = 1`. -/
theorem exists_right_quasiInverse {A : E_70 F} (hA : Toeplitz_70 A)
    (hnf : ∀ n, ¬ RowsVanish n A) :
    ∃ W : E_70 F, Toeplitz_70 W ∧ ∃ n, RowsVanish n (A * W - 1) := by
  classical
  obtain ⟨nT, hnT⟩ := hA
  have hnotall : ¬ ∀ d : ℤ, OrdGe A d := fun h => hnf nT (rowsVanish_of_forall_ordGe hnT h)
  obtain ⟨d₁, hd₁⟩ := not_forall.mp hnotall
  obtain ⟨d, c, -, hOrd, hLead, hc⟩ := exists_lead_of_not_ordGe ⟨nT, hnT⟩ hd₁
  obtain ⟨v, hv, hOrd0, hLead0⟩ := exists_shift_ordGe_zero hOrd hLead
  set B : E_70 F := A * v with hB
  have hBmem : Toeplitz_70 B := Toeplitz_70.mul ⟨nT, hnT⟩ hv
  obtain ⟨nB, hnB⟩ := hBmem
  obtain ⟨n₂, hn₂⟩ := hOrd0
  obtain ⟨n₃, hn₃⟩ := hLead0
  set N : ℕ := nB + n₂ + n₃ with hN
  have hTN : ∀ i j : ℕ, N ≤ i → entry_70 B (i + 1) (j + 1) = entry_70 B i j :=
    fun i j hi => hnB i j (by omega)
  have hON : ∀ i j : ℕ, N ≤ i → j < i → entry_70 B i j = 0 :=
    fun i j hi hji => hn₂ i j (by omega) (by omega)
  set τ : PowerSeries F := psym N B with hτ
  have hconst : PowerSeries.constantCoeff τ = c := by
    have hc0 : PowerSeries.coeff 0 τ = entry_70 B N (N + 0) := PowerSeries.coeff_mk _ _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hc0]
    exact hn₃ N (N + 0) (by omega) (by push_cast; omega)
  have hτinv : τ * τ⁻¹ = 1 := PowerSeries.mul_inv_cancel τ (by rw [hconst]; exact hc)
  have hZ : RowsVanish N (B - toep τ) := rowsVanish_sub_toep hTN hON
  refine ⟨v * toep τ⁻¹, Toeplitz_70.mul hv (toeplitz_70_toep _), N, ?_⟩
  have hAy : A * (v * toep τ⁻¹) = 1 + (B - toep τ) * toep τ⁻¹ := by
    have h1 : A * (v * toep τ⁻¹) = B * toep τ⁻¹ := by rw [hB, mul_assoc]
    rw [h1]
    have h2 : B * toep τ⁻¹ = (B - toep τ) * toep τ⁻¹ + toep τ * toep τ⁻¹ :=
      LinearMap.ext fun v => by simp [mul_apply_eq_comp]
    rw [h2, ← toep_mul, hτinv, toep_one, add_comm]
  rw [hAy]
  have hcancel : (1 : E_70 F) + (B - toep τ) * toep τ⁻¹ - 1 = (B - toep τ) * toep τ⁻¹ := by
    abel
  rw [hcancel]
  exact hZ.mul_right _

/-- **Every element of `R_70` has a quasi-inverse in `R_70`.** -/
theorem exists_toeplitz_quasiInverse {A : E_70 F} (hA : Toeplitz_70 A) :
    ∃ Y : E_70 F, Toeplitz_70 Y ∧ A * Y * A = A := by
  classical
  by_cases hfin : ∃ n, RowsVanish n A
  · obtain ⟨n, hn⟩ := hfin
    exact regular_of_rowsVanish hn
  push Not at hfin
  obtain ⟨y₀, hy₀mem, nz, hnz⟩ := exists_right_quasiInverse hA hfin
  set u : E_70 F := A - A * y₀ * A with hu
  have hurows : ∃ n, RowsVanish n u := by
    have heq : u = -((A * y₀ - 1) * A) := by
        rw [hu]; exact LinearMap.ext fun v => by simp [mul_apply_eq_comp]
    exact ⟨nz, by rw [heq]; exact (hnz.mul_right A).neg⟩
  obtain ⟨nu, hnu⟩ := hurows
  obtain ⟨p, hpmem, hp⟩ := regular_of_rowsVanish hnu
  refine ⟨y₀ + (1 - y₀ * A) * p * (1 - A * y₀), ?_, ?_⟩
  · exact (R_70sub F).add_mem hy₀mem ((R_70sub F).mul_mem
      ((R_70sub F).mul_mem ((R_70sub F).sub_mem (R_70sub F).one_mem ((R_70sub F).mul_mem hy₀mem hA)) hpmem)
      ((R_70sub F).sub_mem (R_70sub F).one_mem ((R_70sub F).mul_mem hA hy₀mem)))
  · have hu1 : A * (1 - y₀ * A) = u := by rw [hu]; exact LinearMap.ext fun v => by simp [mul_apply_eq_comp]
    have hu2 : (1 - A * y₀) * A = u := by rw [hu]; exact LinearMap.ext fun v => by simp [mul_apply_eq_comp]
    calc A * (y₀ + (1 - y₀ * A) * p * (1 - A * y₀)) * A
        = A * y₀ * A + (A * (1 - y₀ * A)) * p * ((1 - A * y₀) * A) := by noncomm_ring
      _ = A * y₀ * A + u * p * u := by rw [hu1, hu2]
      _ = A * y₀ * A + u := by rw [hp]
      _ = A := by rw [hu]; abel

end DartLean
