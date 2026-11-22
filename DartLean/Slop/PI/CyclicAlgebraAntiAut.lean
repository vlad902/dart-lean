module

public import DartLean.Slop.PI.CyclicAlgebra
import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace DartLean

/-! # Anti-automorphisms of degree-3 cyclic algebras

This file supplies the algebra behind DART's `PROP_000162` (*anti-automorphic*) for a degree-3
cyclic algebra `(K/F, σ, u) = Cyclic3 K σ u`:

> **If `(K/F, σ, u)` admits an anti-automorphism (suitably normalised on the subfield `K`),
> then `u` is a norm from `K`.**

Since `DartLean/Slop/PI/CyclicAlgebra.lean` proves the converse-flavoured criterion "`u` not a norm
⟹ `(K/F, σ, u)` is a division ring", the two together say that a cyclic division algebra
produced by that criterion has **no** anti-automorphism at all.

## The argument

Let `ψ` be an anti-automorphism.  Write `x` for the distinguished element, so `x · ι c = ι (σ c) · x`
and `x³ = ι u`.

1. `ψ` restricted to the subfield `ι K` is a ring *homomorphism* (the subfield is commutative), so
   `c ↦ ψ (ι c)` is a second embedding of `K`.  Normalising it — conjugating `ψ` by a unit, which
   is what the caller must arrange and is recorded here as the hypotheses `hc`/`hσc` — we may
   assume `ψ (ι c) = ι t` and `ψ (ι (σ c)) = ι (σ t)` for suitable `c, t : K`.
2. Applying `ψ` to `x · ι c = ι (σ c) · x` turns the twisting relation around:
   `ι t · y = y · ι (σ t)` for `y = ψ x`.  That is exactly how `x²` twists `K`
   (`Cyclic3.ι_mul_x_sq`), so `y · x⁻²` centralises `ι t`, hence lies in `ι K`
   (`Cyclic3.eq_ι_of_commute`): `y = ι m · x²` (`Cyclic3.exists_eq_ι_mul_x_sq`).
3. Cubing, `ι u = ψ (ι u) = ψ (x³) = y³ = ι (u² · N m)` (`Cyclic3.ι_mul_x_sq_cube`), so
   `u · N m = 1` and `u = N (m⁻¹)`.

The normalisation in step 1 is the Skolem–Noether step in the textbook account
(Gille–Szamuely, *Central Simple Algebras and Galois Cohomology*, §2.5).  For a **division**
algebra it can be done by hand and with no central-simple-algebra theory at all, by
`exists_eigenvector_of_cubic` below: the three conjugates of a generator of `K` are the roots of
its characteristic cubic, and the corresponding three "eigenvalue" equations cannot all fail.
-/

/-- **A cubic relation produces an eigenvector.**  If `T` satisfies the monic cubic whose
elementary symmetric functions are those of `t₀, t₁, t₂`, then one of the three equations
`r · T = tᵢ · r` has a nonzero solution.

No commutation between `T` and the `tᵢ` is assumed, and the `tᵢ` need not commute with each
other — the three factors of the cubic are written in a fixed order, and the identity used is the
plain expansion of `(· T - t₂ ·) ∘ (· T - t₁ ·) ∘ (· T - t₀ ·)`, whose two halves (right
multiplication by `T`, left multiplication by `tᵢ`) commute by associativity alone.

In the intended application `T` is the image of a generator of a cubic subfield under an
anti-automorphism, the `tᵢ` are the images of its three conjugates, and `r` is invertible because
the ambient ring is a division ring — so `T = r⁻¹ tᵢ r`, which is the Skolem–Noether conclusion. -/
theorem exists_eigenvector_of_cubic {R : Type*} [Ring R] [Nontrivial R] (T t₀ t₁ t₂ : R)
    (h : T * T * T - (t₀ + t₁ + t₂) * (T * T) + (t₁ * t₀ + t₂ * t₀ + t₂ * t₁) * T
      - t₂ * t₁ * t₀ = 0) :
    ∃ r : R, r ≠ 0 ∧ (r * T = t₀ * r ∨ r * T = t₁ * r ∨ r * T = t₂ * r) := by
  by_cases h0 : T = t₀
  · exact ⟨1, one_ne_zero, Or.inl (by rw [one_mul, mul_one, h0])⟩
  by_cases h1 : (T - t₀) * T = t₁ * (T - t₀)
  · exact ⟨T - t₀, sub_ne_zero.mpr h0, Or.inr (Or.inl h1)⟩
  refine ⟨(T - t₀) * T - t₁ * (T - t₀), sub_ne_zero.mpr h1, Or.inr (Or.inr ?_)⟩
  have key : ((T - t₀) * T - t₁ * (T - t₀)) * T - t₂ * ((T - t₀) * T - t₁ * (T - t₀))
      = T * T * T - (t₀ + t₁ + t₂) * (T * T) + (t₁ * t₀ + t₂ * t₀ + t₂ * t₁) * T
        - t₂ * t₁ * t₀ := by
    noncomm_ring
  rw [← sub_eq_zero, key, h]

namespace Cyclic3

variable {K : Type*} [Field K] {σ : K →+* K} {u : K} [IsCyclic3 K σ u]

attribute [local simp] IsCubeId.σ_cube IsCyclic3.σ_u

/-- `x²` twists `K` the *other* way round from `x`: `ι c · x² = x² · ι (σ c)`.  (Compare
`Cyclic3.x_mul_ι`, `x · ι c = ι (σ c) · x`.) -/
theorem ι_mul_x_sq (c : K) : (ι c : Cyclic3 K σ u) * (x * x) = (x * x) * ι (σ c) := by
  ext i; fin_cases i <;> simp

/-- `(ι m · x²)³ = ι (u² · N m)`, where `N m = m · σ m · σ² m`.  This is the computation that
turns an anti-automorphism into a norm equation: an anti-automorphism sends `x` to some
`ι m · x²` and `x³ = ι u` to itself. -/
theorem ι_mul_x_sq_cube (m : K) :
    (ι m * (x * x) : Cyclic3 K σ u) * ((ι m * (x * x)) * (ι m * (x * x)))
      = ι (u * u * (m * σ m * σ (σ m))) := by
  ext i
  fin_cases i <;> simp
  ring

/-- **Anything twisting `K` the way `x²` does is a `K`-multiple of `x²`.**  A single `t : K` moved
by both `σ` and `σ²` suffices, by the centraliser computation `Cyclic3.eq_ι_of_commute`. -/
theorem exists_eq_ι_mul_x_sq (hu : u ≠ 0) {t : K} (h1 : σ t ≠ t) (h2 : σ (σ t) ≠ t)
    {y : Cyclic3 K σ u} (hy : ι t * y = y * ι (σ t)) :
    ∃ m : K, y = ι m * (x * x) := by
  obtain ⟨X, hX⟩ := isUnit_x (σ := σ) (u := u) hu
  set v : Cyclic3 K σ u := ((X * X)⁻¹ : (Cyclic3 K σ u)ˣ).val with hv
  have hxxv : (x * x : Cyclic3 K σ u) * v = 1 := by
    rw [hv, ← hX]; exact_mod_cast (X * X).mul_inv
  have hvxx : v * (x * x : Cyclic3 K σ u) = 1 := by
    rw [hv, ← hX]; exact_mod_cast (X * X).inv_mul
  -- `v` twists `K` the opposite way to `x²`.
  have hvι : ∀ c : K, v * ι c = ι (σ c) * v := by
    intro c
    calc v * ι c = v * ι c * ((x * x) * v) := by rw [hxxv, mul_one]
      _ = v * (ι c * (x * x)) * v := by noncomm_ring
      _ = v * ((x * x) * ι (σ c)) * v := by rw [ι_mul_x_sq]
      _ = (v * (x * x)) * ι (σ c) * v := by noncomm_ring
      _ = ι (σ c) * v := by rw [hvxx, one_mul]
  -- `y * v` centralises `ι t`, hence lies in `ι K`.
  have hcomm : (y * v) * ι t = ι t * (y * v) := by
    rw [mul_assoc, hvι t, ← mul_assoc, ← hy, mul_assoc]
  refine ⟨(y * v).coeff 0, ?_⟩
  rw [← eq_ι_of_commute h1 h2 hcomm, mul_assoc, hvxx, mul_one]

/-- **An anti-automorphism of `(K/F, σ, u)` makes `u` a norm.**

`ψ` is given unbundled — additive, *anti*-multiplicative and unital — because the caller builds it
by conjugating an abstract `R ≃+* Rᵐᵒᵖ` by a unit.  The two hypotheses `hc`, `hσc` are the
normalisation of `ψ` on the subfield `K` (the Skolem–Noether step; see the module docstring), and
`hψu` says `ψ` fixes `ι u` — automatic when `u` is an integer, and otherwise the statement that
`ψ` is `F`-linear, which follows from the centre of `(K/F, σ, u)` being `F`. -/
theorem exists_norm_eq_of_antiAut (hu : u ≠ 0) (ψ : Cyclic3 K σ u → Cyclic3 K σ u)
    (hmul : ∀ a b, ψ (a * b) = ψ b * ψ a) {c t : K}
    (h1 : σ t ≠ t) (h2 : σ (σ t) ≠ t)
    (hc : ψ (ι c) = ι t) (hσc : ψ (ι (σ c)) = ι (σ t)) (hψu : ψ (ι u) = ι u) :
    ∃ μ : K, μ * σ μ * σ (σ μ) = u := by
  -- `y = ψ x` twists `K` the way `x²` does.
  have hy : ι t * ψ (x : Cyclic3 K σ u) = ψ (x : Cyclic3 K σ u) * ι (σ t) := by
    have := congrArg ψ (x_mul_ι (σ := σ) (u := u) c)
    rwa [hmul, hmul, hc, hσc] at this
  obtain ⟨m, hm⟩ := exists_eq_ι_mul_x_sq hu h1 h2 hy
  -- Cubing `x` gives the norm equation.
  have hcube : ψ (ι u : Cyclic3 K σ u) = ι (u * u * (m * σ m * σ (σ m))) := by
    rw [← x_cube (σ := σ) (u := u), hmul, hmul, hm, ι_mul_x_sq_cube]
  rw [hψu] at hcube
  have hK : u = u * u * (m * σ m * σ (σ m)) := ι_injective hcube
  have hm0 : m * σ m * σ (σ m) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hK
    exact hu hK
  have hprod : u * (m * σ m * σ (σ m)) = 1 := by
    have h' : u * (u * (m * σ m * σ (σ m)) - 1) = 0 := by ring_nf; linear_combination -hK
    rcases mul_eq_zero.mp h' with h' | h'
    · exact absurd h' hu
    · linear_combination h'
  refine ⟨m⁻¹, ?_⟩
  rw [map_inv₀, map_inv₀, ← mul_inv, ← mul_inv]
  exact inv_eq_of_mul_eq_one_right (by linear_combination hprod)

end Cyclic3

end DartLean
