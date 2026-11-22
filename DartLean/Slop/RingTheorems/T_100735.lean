module

public import DartLean.Slop.Distributive.McCoyRules
public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.RingProperties.P_158.Meta


@[expose] public section

universe u

namespace DartLean

/-! # `T_100735` — McCoy ∧ `I₀` ⟹ IC

**Proof.**  Elementary, no literature source (DaRT's publications were searched).
1. *`e R (1 - e) ⊆ J` for every idempotent `e`.*  Let `x = e r (1 - e) ∉ J`, so `e x = x`,
   `x e = 0`, `x² = 0`.  `I₀` puts a nonzero idempotent `g = s x` into `R x`.  Then
   `E = x g s e`, `u = x g`, `v = s e` satisfy `E² = E`, `E u = u`, `u E = 0`, `u v = E` and
   `E ≠ 0` (`s E x = g`), which refutes left McCoy (`not_P_156_left_of_matrixUnit`, the Peirce
   pair `E + u t`, `(1 - E) - u t`).  For right McCoy run this in `Rᵐᵒᵖ` (`I₀` and `J` are
   left-right symmetric) to get `(1 - e) R e ⊆ J`, then replace `e` by `1 - e`.
2. *IC.*  By Khurana–Lam, IC is "every regular element is unit-regular" (`ic_iff_regUReg`).  Let
   `a x a = a` with `x a x = x`, `p = a x`, `q = x a`.  Modulo `J` every idempotent is central by
   step 1, so `p̄ = ā q̄ x̄ = q̄ p̄` and `q̄ = x̄ p̄ ā = p̄ q̄` give `p̄ = q̄`.  Then
   `u = x + (1 - q)` has `a u a = a`, and `ū (ā + 1 - p̄) = 1 = (ā + 1 - p̄) ū`, so `u` is a
   unit (`isUnit_of_mul_sub_one_mem_jacobson`).
-/

namespace T100735

variable {R : Type u} [Ring R]

/-- **The matrix units of step 1.**  If `e x = x`, `x e = 0` and `s x` is a nonzero idempotent,
then `R` is not left McCoy. -/
theorem not_P_156_left {e x s : R} (hex : e * x = x) (hxe : x * e = 0)
    (hg : IsIdempotentElem (s * x)) (hg0 : s * x ≠ 0) : ¬ P_156.left R := by
  set g := s * x with hgdef
  have hxx : x * x = 0 := by
    calc x * x = x * (e * x) := by rw [hex]
      _ = 0 := by rw [← mul_assoc, hxe, zero_mul]
  have hex' : ∀ t : R, e * (x * t) = x * t := fun t => by rw [← mul_assoc, hex]
  have hsx : ∀ t : R, s * (x * t) = g * t := fun t => by rw [← mul_assoc]
  have hgg : ∀ t : R, g * (g * t) = g * t := fun t => by rw [← mul_assoc, hg.eq]
  have hgx : g * x = 0 := by rw [hgdef, mul_assoc, hxx, mul_zero]
  refine ExchangeMcCoy.not_P_156_left_of_matrixUnit (E := x * g * s * e) (u := x * g) (v := s * e)
    ?_ ?_ ?_ ?_ ?_
  · change _ = _
    simp only [mul_assoc]
    rw [hex', hsx, hgg, hgg]
  · simp only [mul_assoc]
    rw [hex', hsx, hgg, hg.eq]
  · simp only [mul_assoc]
    rw [← mul_assoc g x, hgx, zero_mul, mul_zero]
  · simp only [mul_assoc]
  · intro h0
    apply hg0
    have : s * (x * g * s * e) * x = g := by
      simp only [mul_assoc]
      rw [hex, hsx, hgg, ← hgdef, hg.eq]
    rw [← this, h0, mul_zero, zero_mul]

/-- **Step 1, left McCoy.** -/
theorem peirce_mem_jacobson_left (hmc : P_156.left R) (h48 : P_48 R) {e : R}
    (he : IsIdempotentElem e) (r : R) : e * r * (1 - e) ∈ Ring.jacobson R := by
  by_contra hx
  set x := e * r * (1 - e) with hxdef
  obtain ⟨g, hgI, hg, hg0⟩ := h48 (Ideal.span {x}) (fun hle =>
    hx (hle (Ideal.mem_span_singleton_self x)))
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hgI
  refine not_P_156_left (e := e) ?_ ?_ hg hg0 hmc
  · rw [hxdef, ← mul_assoc, ← mul_assoc, he.eq]
  · rw [hxdef, mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]

/-- **Step 1, either McCoy side:** both Peirce components of every idempotent lie in `J`. -/
theorem peirce_mem_jacobson (hmc : P_156.left R ∨ P_156.right R) (h48 : P_48 R) {e : R}
    (he : IsIdempotentElem e) (r : R) : e * r * (1 - e) ∈ Ring.jacobson R := by
  rcases hmc with hl | hr
  · exact peirce_mem_jacobson_left hl h48 he r
  · -- In `Rᵐᵒᵖ`, with the idempotent `op (1 - e)`.
    have he' : IsIdempotentElem (MulOpposite.op (1 - e)) := by
      change MulOpposite.op (1 - e) * MulOpposite.op (1 - e) = MulOpposite.op (1 - e)
      rw [← MulOpposite.op_mul, he.one_sub.eq]
    have h := peirce_mem_jacobson_left (R := Rᵐᵒᵖ) hr (P_48.symmetric h48) he'
      (MulOpposite.op r)
    rw [← TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]
    convert h using 1
    simp [mul_assoc]

/-- The computation of step 2 in `R ⧸ J`: with `a x a = a`, `x a x = x` and the idempotents
`p = a x`, `q = x a` central, `x + (1 - p)` and `a + (1 - p)` are mutually inverse. -/
theorem inverse_of_central {S : Type*} [Ring S] {A X : S} (haxa : A * X * A = A)
    (hxax : X * A * X = X) (hPc : ∀ y : S, A * X * y = y * (A * X))
    (hQc : ∀ y : S, X * A * y = y * (X * A)) :
    (X + (1 - X * A)) * (A + (1 - A * X)) = 1 ∧ (A + (1 - A * X)) * (X + (1 - X * A)) = 1 := by
  have hPP : A * X * (A * X) = A * X := by rw [← mul_assoc, haxa]
  have hPQ : A * X = X * A := by
    have h1 : A * X = X * A * (A * X) := by
      calc A * X = A * (X * A) * X := by rw [← mul_assoc, haxa]
        _ = X * A * A * X := by rw [hQc A]
        _ = X * A * (A * X) := by simp only [mul_assoc]
    have h2 : X * A = A * X * (X * A) := by
      calc X * A = X * (A * X) * A := by rw [← mul_assoc, hxax]
        _ = A * X * X * A := by rw [← hPc X]
        _ = A * X * (X * A) := by simp only [mul_assoc]
    rw [h1, ← hPc (X * A), ← h2]
  rw [← hPQ]
  have hXP : X * (1 - A * X) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hxax, sub_self]
  have hPA : (1 - A * X) * A = 0 := by rw [sub_mul, one_mul, haxa, sub_self]
  have hAP : A * (1 - A * X) = 0 := by rw [hPQ, mul_sub, mul_one, ← mul_assoc, haxa, sub_self]
  have hPX : (1 - A * X) * X = 0 := by rw [hPQ, sub_mul, one_mul, hxax, sub_self]
  have hPP' : (1 - A * X) * (1 - A * X) = 1 - A * X := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
  constructor
  · rw [add_mul, mul_add, mul_add, hXP, hPA, hPP', ← hPQ]; abel
  · rw [add_mul, mul_add, mul_add, hAP, hPX, hPP']; abel

/-- **Step 2.** If every Peirce component `e R (1 - e)` lies in `J`, every regular element is
unit-regular. -/
theorem regUReg_of_peirce (H : ∀ e : R, IsIdempotentElem e → ∀ r : R,
    e * r * (1 - e) ∈ Ring.jacobson R) : P158.RegUReg R := by
  rintro a ⟨x₀, hx₀⟩
  obtain ⟨x, haxa, hxax⟩ : ∃ x : R, a * x * a = a ∧ x * a * x = x := by
    have h1 : a * (x₀ * a) = a := by rw [← mul_assoc, hx₀]
    have h2 : ∀ t, a * (x₀ * (a * t)) = a * t := fun t => by rw [← mul_assoc, ← mul_assoc, hx₀]
    exact ⟨x₀ * a * x₀, by simp only [mul_assoc, h1, h2], by simp only [mul_assoc, h2]⟩
  have hpI : IsIdempotentElem (a * x) := by
    change a * x * (a * x) = a * x
    rw [← mul_assoc, haxa]
  have hqI : IsIdempotentElem (x * a) := by
    change x * a * (x * a) = x * a
    rw [← mul_assoc, hxax]
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  have hker : ∀ t : R, π t = 0 → t ∈ Ring.jacobson R := fun t h =>
    Ideal.Quotient.eq_zero_iff_mem.mp h
  -- Idempotents are central modulo `J`.
  have hcent : ∀ e : R, IsIdempotentElem e → ∀ y, π e * y = y * π e := by
    intro e he y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 : π (e * r * (1 - e)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (H e he r)
    have h2 : π ((1 - e) * r * (1 - (1 - e))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (H (1 - e) he.one_sub r)
    rw [sub_sub_cancel] at h2
    have h3 : π (e * r - r * e) = π (e * r * (1 - e)) - π ((1 - e) * r * e) := by
      rw [← map_sub]; congr 1
      noncomm_ring
    rw [h1, h2, sub_zero, map_sub, sub_eq_zero] at h3
    simpa only [map_mul] using h3
  have hPc : ∀ y, π a * π x * y = y * (π a * π x) := by
    intro y; rw [← map_mul]; exact hcent _ hpI y
  have hQc : ∀ y, π x * π a * y = y * (π x * π a) := by
    intro y; rw [← map_mul]; exact hcent _ hqI y
  obtain ⟨h1, h2⟩ := inverse_of_central (A := π a) (X := π x)
    (by rw [← map_mul, ← map_mul, haxa]) (by rw [← map_mul, ← map_mul, hxax]) hPc hQc
  set u := x + (1 - x * a) with hu
  set v := a + (1 - a * x) with hv
  have huv : π (u * v - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero, ← h1]; simp [hu, hv]
  have hvu : π (v * u - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero, ← h2]; simp [hu, hv]
  obtain ⟨U, hU⟩ := isUnit_of_mul_sub_one_mem_jacobson (hker _ huv) (hker _ hvu)
  refine ⟨U, ?_⟩
  rw [hU, hu, mul_add, add_mul, haxa, mul_sub, mul_one, ← mul_assoc, haxa, sub_self, zero_mul,
    add_zero]

/-- **Core of T_100735.** -/
theorem core (hmc : P_156.left R ∨ P_156.right R) (h48 : P_48 R) : P_158 R :=
  ic_iff_regUReg.mpr (regUReg_of_peirce fun _ he r => peirce_mem_jacobson hmc h48 he r)

end T100735

/-- **T_100735**: a left McCoy `I₀` ring has internal cancellation. -/
@[dart_ring_theorem]
theorem T_100735 {R : Type u} [Ring R] :
    P_156.left R ∧ P_48 R → P_158 R :=
  fun ⟨h156, h48⟩ => T100735.core (Or.inl h156) h48

/-- **T_100735, mirror**: a right McCoy `I₀` ring has internal cancellation. -/
theorem T_100735_right {R : Type u} [Ring R] (h156 : P_156.right R) (h48 : P_48 R) : P_158 R :=
  T100735.core (Or.inr h156) h48

end DartLean
