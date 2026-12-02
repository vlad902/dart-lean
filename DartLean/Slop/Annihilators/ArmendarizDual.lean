module

public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.RingProperties.P_91.Def

@[expose] public section

universe u

namespace DartLean

open Polynomial

/-! # Armendariz and dual rings: linear lemma and elementwise duality

* `ArmendarizDual.mul_eq_zero_of_linear` — the *linear Armendariz lemma*: if `p u = 0`,
  `q v = 0` and `p v + q u = 0`, then `(p + q t)(u + v t) = 0` in `R[t]`, so Armendariz gives
  `p v = 0`.  Equivalently `l(u) v ∩ l(v) u = 0` for all `u, v`.
* `ArmendarizDual.mem_of_dual` — left duality (`P_91.left`, `L = l(r(L))`) read elementwise: an
  element killing everything `r(L)` kills lies in `L`.
-/

namespace ArmendarizDual

variable {R : Type u} [Ring R]

/-- **Linear Armendariz lemma**: in an Armendariz ring, `p u = 0`, `q v = 0` and `p v + q u = 0`
force `p v = 0` (take `f = p + q X`, `g = u + v X`, so `f g = 0`). -/
theorem mul_eq_zero_of_linear (h : P_155 R) {p q u v : R} (hpu : p * u = 0) (hqv : q * v = 0)
    (hmid : p * v + q * u = 0) : p * v = 0 := by
  have hfg : (monomial 0 p + monomial 1 q) * (monomial 0 u + monomial 1 v) = 0 := by
    simp only [add_mul, mul_add, monomial_mul_monomial, hpu, hqv, map_zero, zero_add, add_zero]
    rw [← map_add, add_comm, hmid, map_zero]
  simpa [coeff_monomial] using h _ _ hfg 0 1

/-- Left duality, elementwise: an element killing everything `r(L)` kills lies in `L`. -/
theorem mem_of_dual (h91 : P_91.left R) (L : Ideal R) {b : R}
    (hb : ∀ y : R, (∀ a ∈ L, a * y = 0) → b * y = 0) : b ∈ L := by
  have := Set.ext_iff.mp (h91 L) b
  exact this.mp hb

end ArmendarizDual

end DartLean
