module

public import DartLean.Slop.Rings.R_121.P_157
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open Multiplicative SkewMonoidAlgebra

namespace DartLean

universe u

/-! # `RING_000121` has infinite (weak) global dimension

Goodearl (LNM 734, p. 129): *the ring `R` constructed in Example II has infinite global
dimension* (citing J. T. Stafford, *A simple noetherian ring not Morita equivalent to a domain*,
Proc. AMS 68 (1978), 159–160).  A direct proof: `ε = 1 + h` satisfies `ε² = 0` (characteristic
`2`), and writing `r = f + g h` (`f, g ∈ S`), `r ε = (f + g)(1 + h)`, so the left annihilator of
`ε` is exactly `R ε`.  Hence `R ε ≅ R ⧸ R ε` and `R ⧸ R ε` has the periodic free resolution
`⋯ → R →ε R →ε R → R ⧸ R ε`.  It is not flat: `ε ∉ ε R ε`, because
`ε (w (1 + h)) = (w + w^h)(1 + h)` and the trace `tr` (coefficient of `x⁰y⁰`) is `h`-invariant, so
`tr (w + w^h) = 2 tr w = 0 ≠ 1 = tr 1`.  `GlobalDimNonReduced.weakGlobalDim_eq_top_of_mul_self_eq_zero`
turns this into `w.gl.dim R = ∞`.
-/

namespace R_121

open R_121 R_121

variable (prm : R_121.Param.{u})

/-- `R_121` as the skew group ring it is. -/
abbrev SA : Type u := SkewMonoidAlgebra (R_121.S prm) (Multiplicative (ZMod 2))

/-- `ε = 1 + h`, as `single 1 1 + single h 1`. -/
noncomputable abbrev eps : SA prm := single 1 1 + single hTwo 1

lemma add_self_S (f : R_121.S prm) : f + f = 0 := by
  rw [← two_mul, DartLean.R_121.UGP.two_S, zero_mul]

lemma two_eq_zero_k : (2 : prm.k) = 0 := by simpa using CharP.cast_eq_zero prm.k 2

/-- `(f + g h) ε = (f + g)(1 + h)`. -/
lemma mul_eps (f g : R_121.S prm) :
    (single 1 f + single hTwo g : SA prm) * eps prm
      = (single 1 (f + g) + single hTwo (f + g) : SA prm) := by
  simp only [eps, add_mul, mul_add, single_mul_single, hTwo_mul_hTwo, one_mul, mul_one,
    smul_one, single_add]
  abel

/-- `ε (w + w h) = (w + w^h) + (w + w^h) h`. -/
lemma eps_mul (w : R_121.S prm) :
    eps prm * (single 1 w + single hTwo w : SA prm)
      = (single 1 (w + hTwo • w) + single hTwo (w + hTwo • w) : SA prm) := by
  simp only [eps, add_mul, mul_add, single_mul_single, hTwo_mul_hTwo, one_mul, mul_one,
    one_smul, single_add]
  abel

lemma eps_mul_eps : eps prm * eps prm = 0 := by
  have h := mul_eps prm 1 1
  rw [add_self_S, single_zero, single_zero, add_zero] at h
  exact h

lemma coeff_one_add (f g : R_121.S prm) :
    (single 1 f + single hTwo g : SA prm).coeff 1
      = f := by
  simp [coeff_add, one_ne_hTwo.symm]

lemma coeff_hTwo_add (f g : R_121.S prm) :
    (single 1 f + single hTwo g :
      SA prm).coeff hTwo = g := by
  simp [coeff_add]

/-- The left annihilator of `ε` is `R ε`. -/
lemma ann_eps (z : SA prm) (hz : z * eps prm = 0) : ∃ u, z = u * eps prm := by
  have hd := decompTwo z
  generalize z.coeff 1 = f at hd
  generalize z.coeff hTwo = g at hd
  change z = (single 1 f + single hTwo g :
    SA prm) at hd
  subst hd
  rw [mul_eps] at hz
  have hfg : f + g = 0 := by
    have := congrArg (fun t : SA prm =>
      t.coeff 1) hz
    simpa [coeff_one_add] using this
  have hg : g = f := by
    have := add_self_S prm f
    rw [← this] at hfg
    exact add_left_cancel hfg
  refine ⟨(single 1 f + single hTwo 0 :
    SA prm), ?_⟩
  rw [mul_eps, add_zero, hg]

/-- `ε ∉ ε R ε`. -/
lemma eps_not_mem (u : SA prm) : eps prm * (u * eps prm) ≠ eps prm := by
  intro h
  have hd := decompTwo u
  generalize u.coeff 1 = f at hd
  generalize u.coeff hTwo = g at hd
  change u = (single 1 f + single hTwo g :
    SA prm) at hd
  subst hd
  rw [mul_eps, eps_mul] at h
  have h1 := congrArg (fun t : SA prm =>
    tr prm (t.coeff 1)) h
  simp only [coeff_one_add] at h1
  rw [smul_h, tr_add, tr_hInv, tr_one, ← two_mul, two_eq_zero_k, zero_mul] at h1
  exact zero_ne_one h1

end R_121

end DartLean
