module

public import DartLean.RingProperties.P_35.Def
public import DartLean.RingProperties.P_36.Def
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Module

@[expose] public section

/-! # A symmetric ring whose polynomial ring is not reversible

**Witness** (a degree-two truncation of N.K. Kim and Y. Lee, *Extensions of reversible rings*,
J. Pure Appl. Algebra **185** (2003) 207–223, Example 2.1).  Let `V = 𝔽₂⁵` with basis
`a₀, a₁, a₂, b₀, b₁`, and let `R` be the free `𝔽₂`-algebra on `V` modulo all monomials of degree
`3` and the seven quadratic relations

* `a₀b₀ = a₀b₁ + a₁b₀ = a₁b₁ + a₂b₀ = a₂b₁ = 0` (so `(a₀ + a₁x + a₂x²)(b₀ + b₁x) = 0` in `R[x]`),
* `b₀a₀ = b₁a₂ = (b₀ + b₁)(a₀ + a₁ + a₂) = 0` (the flips of the only *rank-one* elements
  `a₀b₀, a₂b₁, (a₀+a₁+a₂)(b₀+b₁)` of the span of the first four relations).

Then `R` is symmetric (hence reversible), but in `R[x]` the product
`(b₀ + b₁x)(a₀ + a₁x + a₂x²)` has `x`-coefficient `b₀a₁ + b₁a₀ ≠ 0`, so `R[x]` is not reversible.

Compared with Kim–Lee (three generators `b₀,b₁,b₂`, an extra generator `c`, truncation at degree
`4`, and a hand case analysis), truncating at degree `3` collapses reversibility to a statement
about the bilinear multiplication `V × V → R₂` alone (`muFun_flip`, checked by `decide`), and it
makes the ring symmetric for free: in any ring `𝔽₂ ⊕ V ⊕ W` with `V·V ⊆ W`, `W·R = R·W = 0`, the
symmetric condition reduces to "`uv = 0 ⇒ vu = 0` for `u, v ∈ V`"
(`Trunc2.p36_of_flip`).

**Model.**  `Trunc2 μ` is `K ⊕ V ⊕ W` with product
`(α, v, w)(β, u, z) = (αβ, αu + βv, αz + βw + μ v u)` for a bilinear `μ : V × V → W`; here `W`
is realised as `𝔽₂^{5×5}` (monomial coordinates), and `mu` sends `u ⊗ v` to its normal form
modulo the seven relations (the seven eliminated coordinates are identically `0` on the image of
`mu`, and just sit in `W` as a square-zero ideal, which is harmless). -/

namespace DartLean

/-- The truncated algebra `K ⊕ V ⊕ W` with product `(α,v,w)(β,u,z) = (αβ, αu+βv, αz+βw+μ v u)`. -/
@[ext]
structure Trunc2 {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (μ : V →ₗ[K] V →ₗ[K] W) where
  /-- scalar component -/
  s : K
  /-- degree-one component -/
  v : V
  /-- degree-two component -/
  w : W

namespace Trunc2

variable {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] {μ : V →ₗ[K] V →ₗ[K] W}

instance : Zero (Trunc2 μ) := ⟨⟨0, 0, 0⟩⟩
instance : One (Trunc2 μ) := ⟨⟨1, 0, 0⟩⟩
instance : Add (Trunc2 μ) := ⟨fun x y => ⟨x.s + y.s, x.v + y.v, x.w + y.w⟩⟩
instance : Neg (Trunc2 μ) := ⟨fun x => ⟨-x.s, -x.v, -x.w⟩⟩
instance : Sub (Trunc2 μ) := ⟨fun x y => ⟨x.s - y.s, x.v - y.v, x.w - y.w⟩⟩
instance : Mul (Trunc2 μ) :=
  ⟨fun x y => ⟨x.s * y.s, x.s • y.v + y.s • x.v, x.s • y.w + y.s • x.w + μ x.v y.v⟩⟩

@[simp] lemma zero_s : (0 : Trunc2 μ).s = 0 := rfl
@[simp] lemma zero_v : (0 : Trunc2 μ).v = 0 := rfl
@[simp] lemma zero_w : (0 : Trunc2 μ).w = 0 := rfl
@[simp] lemma one_s : (1 : Trunc2 μ).s = 1 := rfl
@[simp] lemma one_v : (1 : Trunc2 μ).v = 0 := rfl
@[simp] lemma one_w : (1 : Trunc2 μ).w = 0 := rfl
@[simp] lemma add_s (x y : Trunc2 μ) : (x + y).s = x.s + y.s := rfl
@[simp] lemma add_v (x y : Trunc2 μ) : (x + y).v = x.v + y.v := rfl
@[simp] lemma add_w (x y : Trunc2 μ) : (x + y).w = x.w + y.w := rfl
@[simp] lemma neg_s (x : Trunc2 μ) : (-x).s = -x.s := rfl
@[simp] lemma neg_v (x : Trunc2 μ) : (-x).v = -x.v := rfl
@[simp] lemma neg_w (x : Trunc2 μ) : (-x).w = -x.w := rfl
@[simp] lemma sub_s (x y : Trunc2 μ) : (x - y).s = x.s - y.s := rfl
@[simp] lemma sub_v (x y : Trunc2 μ) : (x - y).v = x.v - y.v := rfl
@[simp] lemma sub_w (x y : Trunc2 μ) : (x - y).w = x.w - y.w := rfl
@[simp] lemma mul_s (x y : Trunc2 μ) : (x * y).s = x.s * y.s := rfl
@[simp] lemma mul_v (x y : Trunc2 μ) : (x * y).v = x.s • y.v + y.s • x.v := rfl
@[simp] lemma mul_w (x y : Trunc2 μ) : (x * y).w = x.s • y.w + y.s • x.w + μ x.v y.v := rfl

instance : Ring (Trunc2 μ) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib _ _ _ := by
    ext <;> simp only [mul_s, mul_v, mul_w, add_s, add_v, add_w, smul_add, add_smul, map_add] <;>
      first | ring | module
  right_distrib _ _ _ := by
    ext <;> simp only [mul_s, mul_v, mul_w, add_s, add_v, add_w, smul_add, add_smul, map_add,
      LinearMap.add_apply] <;>
      first | ring | module
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by
    ext <;> simp only [mul_s, mul_v, mul_w, smul_add, mul_smul, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply] <;>
      first | ring | module
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp

private lemma smul_cancel {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {c : K} {m : M}
    (hc : c ≠ 0) (h : c • m = 0) : m = 0 := by
  rw [← inv_smul_smul₀ hc m, h, smul_zero]

/-- In `Trunc2 μ` over a field, the symmetric condition `xyz = 0 ⇒ xzy = 0` holds as soon as
`μ` has flip-closed zeros: `μ u v = 0 ⇒ μ v u = 0`. -/
theorem p36_of_flip {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {μ : V →ₗ[K] V →ₗ[K] W} (hμ : ∀ u v, μ u v = 0 → μ v u = 0) :
    P_36 (Trunc2 μ) := by
  intro x y z h
  have hs := congrArg Trunc2.s h
  have hv := congrArg Trunc2.v h
  have hw := congrArg Trunc2.w h
  simp only [mul_s, mul_v, mul_w, zero_s, zero_v, zero_w, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply] at hs hv hw
  -- `xzy = xyz + x.s • (μ z.v y.v - μ y.v z.v)`, so it suffices to kill the correction.
  suffices hc : x.s • (μ z.v y.v - μ y.v z.v) = 0 by
    ext
    · simp only [mul_s, zero_s]; rw [← hs]; ring
    · simp only [mul_v, mul_s, zero_v]; rw [← hv]; module
    · simp only [mul_w, mul_s, mul_v, zero_w, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply]
      rw [← hw, ← sub_eq_zero]
      rw [smul_sub] at hc
      rw [← hc]; module
  by_cases hx : x.s = 0
  · simp [hx]
  rcases mul_eq_zero.mp hs with hs | hs
  · rcases mul_eq_zero.mp hs with hy | hy
    · exact absurd hy hx
    -- `y.s = 0`
    by_cases hz : z.s = 0
    · simp only [hy, hz, zero_smul, add_zero, zero_add, mul_zero] at hw
      have h1 := smul_cancel hx hw
      simp [h1, hμ _ _ h1]
    · simp only [hy, zero_smul, add_zero, zero_add, mul_zero, smul_smul] at hv
      simp [smul_cancel (mul_ne_zero hz hx) hv, map_zero, LinearMap.zero_apply]
  · -- `z.s = 0`
    by_cases hy : y.s = 0
    · simp only [hy, hs, zero_smul, add_zero, zero_add, mul_zero] at hw
      have h1 := smul_cancel hx hw
      simp [h1, hμ _ _ h1]
    · simp only [hs, zero_smul, add_zero] at hv
      simp [smul_cancel (mul_ne_zero hx hy) hv, map_zero, LinearMap.zero_apply]

end Trunc2

namespace R_100215

/-- Degree-one part: coordinates `0,1,2,3,4 ↔ a₀,a₁,a₂,b₀,b₁`. -/
abbrev V := Fin 5 → ZMod 2

/-- Degree-two part, in monomial coordinates (`(p, q) ↔ xₚx_q`). -/
abbrev W := Fin 5 → Fin 5 → ZMod 2

/-- Normal form of `u ⊗ v` modulo the relations `a₁b₀ = a₀b₁`, `a₂b₀ = a₁b₁`,
`b₁a₁ = b₀a₁ + b₀a₂ + b₁a₀`, `a₀b₀ = a₂b₁ = b₀a₀ = b₁a₂ = 0` (equivalent to the seven relations
in the module docstring). -/
def muFun (u v : V) : W := fun p q =>
  if (p, q) = (0, 4) then u 0 * v 4 + u 1 * v 3
  else if (p, q) = (1, 4) then u 1 * v 4 + u 2 * v 3
  else if (p, q) = (3, 1) ∨ (p, q) = (3, 2) ∨ (p, q) = (4, 0) then u p * v q + u 4 * v 1
  else if (p, q) = (0, 3) ∨ (p, q) = (1, 3) ∨ (p, q) = (2, 3) ∨ (p, q) = (2, 4) ∨
      (p, q) = (3, 0) ∨ (p, q) = (4, 2) ∨ (p, q) = (4, 1) then 0
  else u p * v q

/-- `muFun` as a bilinear map. -/
def mu : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W :=
  LinearMap.mk₂ (ZMod 2) muFun
    (fun _ _ _ => by funext p q; simp only [muFun, Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ => by funext p q; simp only [muFun, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ => by funext p q; simp only [muFun, Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ => by funext p q; simp only [muFun, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

/-- The zeros of `muFun` are closed under flipping. -/
theorem muFun_flip : ∀ u v : V, muFun u v = 0 → muFun v u = 0 := by
  decide +kernel

/-- The witness ring. -/
abbrev R := Trunc2 mu

theorem p36 : P_36 R := Trunc2.p36_of_flip (K := ZMod 2) (μ := mu) muFun_flip

/-- The degree-one generator with coordinate vector `Pi.single i 1`. -/
def gen (i : Fin 5) : R := ⟨0, Pi.single i 1, 0⟩

lemma gen_mul_gen (i j : Fin 5) :
    gen i * gen j = ⟨0, 0, muFun (Pi.single i 1) (Pi.single j 1)⟩ := by
  ext <;> simp only [gen, Trunc2.mul_s, Trunc2.mul_v, Trunc2.mul_w] <;> simp [mu]

lemma mk00_add (a b : W) : (⟨0, 0, a⟩ : R) + ⟨0, 0, b⟩ = ⟨0, 0, a + b⟩ := by
  ext1 <;> simp

lemma mk00_eq_zero (a : W) : (⟨0, 0, a⟩ : R) = 0 ↔ a = 0 := by
  constructor
  · exact fun h => congrArg Trunc2.w h
  · rintro rfl; rfl

open Polynomial in
/-- `R[X]` is not reversible: `f = a₀ + a₁X + a₂X²`, `g = b₀ + b₁X` have `f g = 0 ≠ g f`. -/
theorem not_p35_polynomial : ¬ P_35 R[X] := by
  set f : R[X] := monomial 0 (gen 0) + monomial 1 (gen 1) + monomial 2 (gen 2)
  set g : R[X] := monomial 0 (gen 3) + monomial 1 (gen 4)
  intro h
  have hfg : f * g = 0 := by
    simp only [f, g, add_mul, mul_add, monomial_mul_monomial, gen_mul_gen]
    refine AddMonoidAlgebra.ext <| Finsupp.ext fun n => ?_
    simp only [coeff_add, coeff_monomial, coeff_zero, Finsupp.single_apply]
    rcases n with _ | _ | _ | _ | n <;>
      simp only [add_zero, zero_add, Nat.reduceAdd, ↓reduceIte, Fin.isValue, one_ne_zero,
        OfNat.ofNat_ne_zero, zero_ne_one, OfNat.ofNat_ne_one, OfNat.zero_ne_ofNat,
        OfNat.one_ne_ofNat, Nat.succ_ne_self, Nat.reduceEqDiff, mk00_add, mk00_eq_zero] <;>
      decide
  have hgf := congrArg (fun q => q.coeff 1) (h f g hfg)
  simp only [f, g, add_mul, mul_add, monomial_mul_monomial, gen_mul_gen, coeff_add,
    coeff_monomial, coeff_zero, Finsupp.single_apply] at hgf
  simp only [add_zero, zero_ne_one, ↓reduceIte, Fin.isValue, zero_add, Nat.reduceAdd,
    OfNat.ofNat_ne_one, mk00_add, mk00_eq_zero] at hgf
  revert hgf
  decide

end R_100215

end DartLean
