module

public import DartLean.Slop.Socle.MaxRingCentralRegular
public import DartLean.Slop.Rings.R_201.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_199.Properties
public import DartLean.Slop.RingProperties.P_158.Def
public import DartLean.Slop.Polynomial.OjangurenSridharan
public import DartLean.Slop.Polynomial.MatrixPolynomial
public import DartLean.Slop.RingProperties.P_72.Def
public import Mathlib.LinearAlgebra.Matrix.Notation
public import DartLean.Slop.RingProperties.P_79.Meta

@[expose] public section

/-! # `R_201`: ring-property facts

Proofs of `P_m` facts about `R_201` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

open Polynomial

/-- If the left annihilator `ker (· * x)` of `x` is a direct summand, then there is `k` with
`k x = 0` and `r = r k` for every `r` with `r x = 0`.  (Write `1 = k + q` along the
decomposition; for `r x = 0`, `r q = r - r k` lies in both summands, so it vanishes.) -/
theorem exists_right_unit_of_isCompl_ker_mulRight {S : Type*} [Ring S] (x : S)
    (h : ∃ p : Submodule S S, IsCompl (LinearMap.ker (LinearMap.mulRight S x)) p) :
    ∃ k : S, k * x = 0 ∧ ∀ r : S, r * x = 0 → r = r * k := by
  obtain ⟨p, hp⟩ := h
  have h1 : (1 : S) ∈ LinearMap.ker (LinearMap.mulRight S x) ⊔ p := hp.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨k, hk, q, hq, hkq⟩ := Submodule.mem_sup.mp h1
  rw [LinearMap.mem_ker, LinearMap.mulRight_apply] at hk
  refine ⟨k, hk, fun r hr => ?_⟩
  have hrq : r * q ∈ p := by have := p.smul_mem r hq; rwa [smul_eq_mul] at this
  have hrq' : r * q ∈ LinearMap.ker (LinearMap.mulRight S x) := by
    rw [LinearMap.mem_ker, LinearMap.mulRight_apply]
    have h2 : r = r * k + r * q := by rw [← mul_add, hkq, mul_one]
    have : r * q = r - r * k := by rw [eq_sub_iff_add_eq, add_comm, ← h2]
    rw [this, sub_mul, mul_assoc, hk, mul_zero, hr, sub_zero]
  have h0 : r * q = 0 := by
    have : r * q ∈ LinearMap.ker (LinearMap.mulRight S x) ⊓ p := ⟨hrq', hrq⟩
    rwa [hp.inf_eq_bot, Submodule.mem_bot] at this
  calc r = r * (k + q) := by rw [hkq, mul_one]
    _ = r * k := by rw [mul_add, h0, add_zero]

namespace R_201

local notation "D" => Polynomial (Quaternion ℝ)
local notation "M" => Matrix (Fin 2) (Fin 2) D

/-- `a = X E₀₀`. -/
noncomputable def a : M := !![X, 0; 0, 0]
/-- `b = E₁₀`. -/
noncomputable def b : M := !![0, 0; 1, 0]
/-- `E₀₀`. -/
noncomputable def e : M := !![1, 0; 0, 0]
/-- `n = -X E₀₁`. -/
noncomputable def n : M := !![0, -X; 0, 0]

/-- The element `x = [[X, 0], [Y, 0]] = C a + Y C b` of `M₂(ℍ[X])[Y]`. -/
noncomputable def x : Polynomial M := C a + Polynomial.X * C b
/-- The row `(Y, -X)` in position `0`: `r₀ = Y C e + C n`. -/
noncomputable def r0 : Polynomial M := Polynomial.X * C e + C n

theorem r0_mul_x : r0 * x = 0 := by
  have h1 : e * b = 0 := by
    refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [e, b, Matrix.mul_apply]
  have h2 : n * a = 0 := by
    refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [n, a, Matrix.mul_apply]
  have h3 : e * a + n * b = 0 := by
    refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [e, a, n, b]
  have hc : ∀ m : M, C m * (Polynomial.X : Polynomial M) = Polynomial.X * C m :=
    fun m => ((commute_X (C m)).eq).symm
  calc r0 * x = Polynomial.X * C (e * a + n * b) + Polynomial.X * Polynomial.X * C (e * b) +
        C (n * a) := by
        simp only [r0, x, C_mul, C_add, mul_add, add_mul, mul_assoc]
        rw [← mul_assoc (C e) Polynomial.X, hc, ← mul_assoc (C n) Polynomial.X, hc]
        simp only [mul_assoc]; abel
    _ = 0 := by rw [h1, h2, h3]; simp

end R_201

open R_201 in
/-- **`RING_000201 = M₂(ℍ[X])[Y]` is not left Rickart** (`PROP_000072`, DART side `2`).

Take `x = [[X, 0], [Y, 0]]`.  The row matrix `r₀` with rows `(Y, -X)` and `0` annihilates `x` on
the left.  If the left annihilator of `x` were a summand, there would be `k` with `k x = 0` and
`r₀ = r₀ k` (`exists_right_unit_of_isCompl_ker_mulRight`).  The constant (`Y⁰`) coefficient of
`k x = 0` gives `k₀ · (X E₀₀) = 0`, so `(k₀)₀₀ = 0`; the `Y¹` coefficient of `r₀ = r₀ k` at entry
`(0,0)` reads `1 = (k₀)₀₀ - X (k₁)₁₀ = -X (k₁)₁₀`, impossible (constant term). -/
@[dart_ring_property]
theorem not_P_72_left_R_201 : ¬ P_72.left R_201 := by
  intro h
  obtain ⟨k, hk, hr⟩ := exists_right_unit_of_isCompl_ker_mulRight (S := Polynomial
    (Matrix (Fin 2) (Fin 2) (Polynomial (Quaternion ℝ)))) x (h x)
  have hr0 := hr r0 r0_mul_x
  -- `Y⁰` coefficient of `k x = 0`.
  have hk0 : (k.coeff 0) 0 0 = 0 := by
    have h0 := congrArg (fun p => p.coeff 0) hk
    simp only [x, mul_add, ← mul_assoc, ← (commute_X k).eq] at h0
    have := congrArg (fun m => m 0 0) h0
    simpa [a, Matrix.mul_apply, Polynomial.X_ne_zero] using this
  -- `Y¹` coefficient of `r₀ = r₀ k`.
  have h1 := congrArg (fun p => (p.coeff 1) 0 0) hr0
  simp only [r0, add_mul, mul_assoc, coeff_add, coeff_X_mul, coeff_C_mul, coeff_C]
    at h1
  have h1' : (1 : Polynomial (Quaternion ℝ)) = -(Polynomial.X * (k.coeff 1) 1 0) := by
    simpa [e, n, Matrix.vecMul, dotProduct, hk0] using h1
  exact DartLean.R_199.X_mul_ne_one (-(k.coeff 1) 1 0) (by rw [mul_neg, ← h1'])

end

section

open Polynomial

namespace R_201

/-- `ℍ[X][Y]`, with `X = C X` and `Y = X` central. -/
local notation "A" => Polynomial (Polynomial (Quaternion ℝ))

/-- The constant term `κ : ℍ[X][Y] → ℍ` (evaluation at `X = Y = 0`). -/
noncomputable def κ (f : A) : Quaternion ℝ := (f.coeff 0).coeff 0

theorem κ_mul (f g : A) : κ (f * g) = κ f * κ g := by
  simp [κ, mul_coeff_zero]

theorem κ_add (f g : A) : κ (f + g) = κ f + κ g := by simp [κ]

end R_201

end

section

/-! ### `RING_000201` (`M₂(ℍ[X])[Y]`) is not a max ring (`PROP_000148`), on either side

`Y` is a central regular non-unit of `R_199[Y]`, so Camillo's lemma (Proc. AMS 50 (1975),
Thm 1; `DartLean/Slop/Socle/MaxRingCentralRegular.lean`) applies. -/

end

section

open Polynomial

/-! ### The quaternion pair `i`, `j` -/

/-- The quaternion `i`. -/
def qI : Quaternion ℝ := ⟨0, 1, 0, 0⟩

/-- The quaternion `j`. -/
def qJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩

theorem qI_mul_qI : qI * qI = -1 := by
  ext <;> simp [qI, QuaternionAlgebra.mk_mul_mk]

theorem qJ_mul_qJ : qJ * qJ = -1 := by
  ext <;> simp [qJ, QuaternionAlgebra.mk_mul_mk]

theorem qI_mul_qJ : qI * qJ = -(qJ * qI) := by
  ext <;> simp [qI, qJ, QuaternionAlgebra.mk_mul_mk]

theorem qI_mul_qJ_ne : qI * qJ ≠ qJ * qI := by
  intro h
  have h4 := congrArg QuaternionAlgebra.imK h
  simp [qI, qJ, QuaternionAlgebra.mk_mul_mk] at h4
  norm_num at h4

/-- **`R_201 = R_199[Y] = M₂(ℍ[X])[Y]` is not an IC ring** (`PROP_000158`, recorded false by
DART on both sides, `input` origin, citing `CITE_000660` = D. Khurana & T. Y. Lam, *Rings with
internal cancellation*, J. Algebra **284** (2005) 203–235, Proposition 5.10 — the proposition
this ring exists to witness; DART's own name for it is *"Non-IC polynomial ring over an IC
ring"*, the IC ring being `R_199 = M₂(ℍ[X])`, see `P_158_R_199`).

The proof is the chain of Khurana–Lam's Proposition 5.10, run in reverse:

* `M₂(ℍ[X])[Y] ≃ₐ[ℝ] M₂(ℍ[X][Y])` (`matPolyEquivNC`, the noncommutative-coefficient version of
  Mathlib's `matPolyEquiv`, which is `CommRing`-only);
* `IC (M₂(S)) ↔ ICMod S (S²)` (`ic_matrix_iff_icMod`, the Morita step);
* `S² = ℍ[X, Y]²` is **not** internally cancellable, because `ℍ[X, Y]` carries a non-principal
  stably free left ideal — Ojanguren–Sridharan, in the self-contained form of J. T. Stafford,
  *Stably free, projective right ideals*, Compositio Math. **54** (1985) 63–78, Theorem 1.2 and
  Corollary 1.5 with the explicit generators of §3(ii) (`os_not_principal`).

The quaternion pair used is `a = i`, `b = j`, with commutator `ij - ji = 2k` a unit. -/
@[dart_ring_property]
theorem not_P_158_R_201 : ¬ P_158 R_201 := by
  intro h
  have h' : P158.IC R_201 := h
  have e : R_201 ≃+* Matrix (Fin 2) (Fin 2) (Polynomial (Polynomial (Quaternion ℝ))) :=
    (matPolyEquivNC ℝ (Polynomial (Quaternion ℝ)) (n := Fin 2)).toRingEquiv.symm
  exact not_ic_matrix_polynomial₂ qI_mul_qI qJ_mul_qJ qI_mul_qJ qI_mul_qJ_ne
    (DartLean.P158.ic_map' e h')

end

end DartLean
