module

public import DartLean.Slop.Rings.R_113.Def
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import DartLean.Slop.Framework.ZMod
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

namespace DartLean

/-! # The normal form of `RING_000113`

Nielsen (*Semi-commutativity and the McCoy condition*, J. Algebra **298** (2006) 134–141,
Claim 5) states that every element of `R_113 = F₂⟨a₀,a₁,a₂,a₃,b₀,b₁⟩/I` is uniquely

`γ = f₀ + f₁(a₂)a₁ + f₂(a₂)a₂ + g(a₂)a₀ + h(a₂)a₃ + (r₀ + r₁(a₂)a₁ + r₂(a₂)a₂ + r₃(a₂)a₃)b₀
     + s₀b₁`

with `f₀, r₀, s₀ ∈ F₂` and the rest in `F₂[x]`, and proves it "by a direct use of the diamond
lemma".  We avoid the diamond lemma entirely, in the style recommended for this repo: we build
the *coordinate algebra* `Coord` by hand — a concrete `F₂`-algebra whose underlying module is
`F₂ ⊕ F₂ ⊕ F₂[x]⁷` — and show `R_113 ≃ₐ[F₂] Coord`.

The coordinates are Nielsen's, except that his `r₀` and `r₂` are merged into a single polynomial
`n₀ = r₀ + x·r₂` (the `b₀`-coefficient), and `n₁ = r₁`, `n₃ = r₃`.  Concretely the basis is

`1`, `a₂ᵏa₀`, `a₂ᵏa₁`, `a₂ᵏ⁺¹`, `a₂ᵏa₃`, `a₂ᵏb₀`, `a₂ᵏa₁b₀`, `a₂ᵏa₃b₀` (`k ≥ 0`), and `b₁`,

carrying the coordinates `f₀`, `g`, `f₁`, `f₂`, `h`, `n₀`, `n₁`, `n₃`, `s₀` respectively.

Multiplication is read off from the relations; writing `Q u = f₀ + x(f₁ + f₂)` (which turns out
to be a *ring homomorphism* `R_113 → F₂[x]`), `r₀ u = (n₀ u).coeff 0` and `τ u = r₀ u + s₀ u`:

* `f₀(uv) = f₀u · f₀v`, `s₀(uv) = f₀u·s₀v + f₀v·s₀u`,
* `c(uv) = Q u · c v + f₀v · c u` for `c ∈ {g, f₁, f₂, h}`,
* `n₀(uv) = Q u · n₀v + x·f₁u·τv + f₀v·n₀u`,
* `n₁(uv) = Q u · n₁v + f₁u·r₀v + gu·s₀v + f₀v·n₁u`,
* `n₃(uv) = Q u · n₃v + hu·r₀v + f₂u·s₀v + f₀v·n₃u`.

The two directions are:

* **lower bound** (`toCoord`): all 29 relators die in `Coord`, so there is an algebra map
  `R_113 → Coord`;
* **upper bound** (`ofCoord`): the span of the listed basis elements is closed under right
  multiplication by each generator, hence is all of `R_113`.

Together they give the algebra isomorphism `R_113.coordEquiv`.
-/

namespace R_113

open Polynomial

/-- The coordinate algebra of `RING_000113`. -/
@[ext] structure Coord where
  /-- Coefficient of `1`. -/
  f0 : ZMod 2
  /-- Coefficient of `b₁`. -/
  s0 : ZMod 2
  /-- `∑ gₖ a₂ᵏa₀`. -/
  g : Polynomial (ZMod 2)
  /-- `∑ f₁ₖ a₂ᵏa₁`. -/
  f1 : Polynomial (ZMod 2)
  /-- `∑ f₂ₖ a₂ᵏ⁺¹`. -/
  f2 : Polynomial (ZMod 2)
  /-- `∑ hₖ a₂ᵏa₃`. -/
  h : Polynomial (ZMod 2)
  /-- `∑ n₀ₖ a₂ᵏb₀`. -/
  n0 : Polynomial (ZMod 2)
  /-- `∑ n₁ₖ a₂ᵏa₁b₀`. -/
  n1 : Polynomial (ZMod 2)
  /-- `∑ n₃ₖ a₂ᵏa₃b₀`. -/
  n3 : Polynomial (ZMod 2)

namespace Coord

noncomputable section

/-- `Q u = f₀ + x(f₁ + f₂)`; this is a ring homomorphism `Coord → F₂[x]` (`qq_mul`). -/
def qq (u : Coord) : Polynomial (ZMod 2) := C u.f0 + X * (u.f1 + u.f2)

/-- The `b₀`-coefficient, i.e. Nielsen's `r₀`. -/
def r0 (u : Coord) : ZMod 2 := u.n0.coeff 0

/-- `τ u = r₀ u + s₀ u`. -/
def tau (u : Coord) : ZMod 2 := u.r0 + u.s0

instance : Zero Coord := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One Coord := ⟨⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : Add Coord := ⟨fun u v =>
  ⟨u.f0 + v.f0, u.s0 + v.s0, u.g + v.g, u.f1 + v.f1, u.f2 + v.f2, u.h + v.h,
   u.n0 + v.n0, u.n1 + v.n1, u.n3 + v.n3⟩⟩
instance : Neg Coord := ⟨fun u =>
  ⟨-u.f0, -u.s0, -u.g, -u.f1, -u.f2, -u.h, -u.n0, -u.n1, -u.n3⟩⟩
instance : SMul (ZMod 2) Coord := ⟨fun c u =>
  ⟨c * u.f0, c * u.s0, c • u.g, c • u.f1, c • u.f2, c • u.h, c • u.n0, c • u.n1, c • u.n3⟩⟩
instance : Mul Coord := ⟨fun u v =>
  ⟨u.f0 * v.f0,
   u.f0 * v.s0 + v.f0 * u.s0,
   qq u * v.g + C v.f0 * u.g,
   qq u * v.f1 + C v.f0 * u.f1,
   qq u * v.f2 + C v.f0 * u.f2,
   qq u * v.h + C v.f0 * u.h,
   qq u * v.n0 + X * u.f1 * C (tau v) + C v.f0 * u.n0,
   qq u * v.n1 + u.f1 * C (r0 v) + u.g * C v.s0 + C v.f0 * u.n1,
   qq u * v.n3 + u.h * C (r0 v) + u.f2 * C v.s0 + C v.f0 * u.n3⟩⟩

@[simp] theorem zero_f0 : (0 : Coord).f0 = 0 := rfl
@[simp] theorem zero_s0 : (0 : Coord).s0 = 0 := rfl
@[simp] theorem zero_g : (0 : Coord).g = 0 := rfl
@[simp] theorem zero_f1 : (0 : Coord).f1 = 0 := rfl
@[simp] theorem zero_f2 : (0 : Coord).f2 = 0 := rfl
@[simp] theorem zero_h : (0 : Coord).h = 0 := rfl
@[simp] theorem zero_n0 : (0 : Coord).n0 = 0 := rfl
@[simp] theorem zero_n1 : (0 : Coord).n1 = 0 := rfl
@[simp] theorem zero_n3 : (0 : Coord).n3 = 0 := rfl

@[simp] theorem one_f0 : (1 : Coord).f0 = 1 := rfl
@[simp] theorem one_s0 : (1 : Coord).s0 = 0 := rfl
@[simp] theorem one_g : (1 : Coord).g = 0 := rfl
@[simp] theorem one_f1 : (1 : Coord).f1 = 0 := rfl
@[simp] theorem one_f2 : (1 : Coord).f2 = 0 := rfl
@[simp] theorem one_h : (1 : Coord).h = 0 := rfl
@[simp] theorem one_n0 : (1 : Coord).n0 = 0 := rfl
@[simp] theorem one_n1 : (1 : Coord).n1 = 0 := rfl
@[simp] theorem one_n3 : (1 : Coord).n3 = 0 := rfl

@[simp] theorem add_f0 (u v : Coord) : (u + v).f0 = u.f0 + v.f0 := rfl
@[simp] theorem add_s0 (u v : Coord) : (u + v).s0 = u.s0 + v.s0 := rfl
@[simp] theorem add_g (u v : Coord) : (u + v).g = u.g + v.g := rfl
@[simp] theorem add_f1 (u v : Coord) : (u + v).f1 = u.f1 + v.f1 := rfl
@[simp] theorem add_f2 (u v : Coord) : (u + v).f2 = u.f2 + v.f2 := rfl
@[simp] theorem add_h (u v : Coord) : (u + v).h = u.h + v.h := rfl
@[simp] theorem add_n0 (u v : Coord) : (u + v).n0 = u.n0 + v.n0 := rfl
@[simp] theorem add_n1 (u v : Coord) : (u + v).n1 = u.n1 + v.n1 := rfl
@[simp] theorem add_n3 (u v : Coord) : (u + v).n3 = u.n3 + v.n3 := rfl

@[simp] theorem neg_f0 (u : Coord) : (-u).f0 = -u.f0 := rfl
@[simp] theorem neg_s0 (u : Coord) : (-u).s0 = -u.s0 := rfl
@[simp] theorem neg_g (u : Coord) : (-u).g = -u.g := rfl
@[simp] theorem neg_f1 (u : Coord) : (-u).f1 = -u.f1 := rfl
@[simp] theorem neg_f2 (u : Coord) : (-u).f2 = -u.f2 := rfl
@[simp] theorem neg_h (u : Coord) : (-u).h = -u.h := rfl
@[simp] theorem neg_n0 (u : Coord) : (-u).n0 = -u.n0 := rfl
@[simp] theorem neg_n1 (u : Coord) : (-u).n1 = -u.n1 := rfl
@[simp] theorem neg_n3 (u : Coord) : (-u).n3 = -u.n3 := rfl

@[simp] theorem smul_f0 (c : ZMod 2) (u : Coord) : (c • u).f0 = c * u.f0 := rfl
@[simp] theorem smul_s0 (c : ZMod 2) (u : Coord) : (c • u).s0 = c * u.s0 := rfl
@[simp] theorem smul_g (c : ZMod 2) (u : Coord) : (c • u).g = c • u.g := rfl
@[simp] theorem smul_f1 (c : ZMod 2) (u : Coord) : (c • u).f1 = c • u.f1 := rfl
@[simp] theorem smul_f2 (c : ZMod 2) (u : Coord) : (c • u).f2 = c • u.f2 := rfl
@[simp] theorem smul_h (c : ZMod 2) (u : Coord) : (c • u).h = c • u.h := rfl
@[simp] theorem smul_n0 (c : ZMod 2) (u : Coord) : (c • u).n0 = c • u.n0 := rfl
@[simp] theorem smul_n1 (c : ZMod 2) (u : Coord) : (c • u).n1 = c • u.n1 := rfl
@[simp] theorem smul_n3 (c : ZMod 2) (u : Coord) : (c • u).n3 = c • u.n3 := rfl

@[simp] theorem mul_f0 (u v : Coord) : (u * v).f0 = u.f0 * v.f0 := rfl
@[simp] theorem mul_s0 (u v : Coord) : (u * v).s0 = u.f0 * v.s0 + v.f0 * u.s0 := rfl
@[simp] theorem mul_g (u v : Coord) : (u * v).g = qq u * v.g + C v.f0 * u.g := rfl
@[simp] theorem mul_f1 (u v : Coord) : (u * v).f1 = qq u * v.f1 + C v.f0 * u.f1 := rfl
@[simp] theorem mul_f2 (u v : Coord) : (u * v).f2 = qq u * v.f2 + C v.f0 * u.f2 := rfl
@[simp] theorem mul_h (u v : Coord) : (u * v).h = qq u * v.h + C v.f0 * u.h := rfl
@[simp] theorem mul_n0 (u v : Coord) :
    (u * v).n0 = qq u * v.n0 + X * u.f1 * C (tau v) + C v.f0 * u.n0 := rfl
@[simp] theorem mul_n1 (u v : Coord) :
    (u * v).n1 = qq u * v.n1 + u.f1 * C (r0 v) + u.g * C v.s0 + C v.f0 * u.n1 := rfl
@[simp] theorem mul_n3 (u v : Coord) :
    (u * v).n3 = qq u * v.n3 + u.h * C (r0 v) + u.f2 * C v.s0 + C v.f0 * u.n3 := rfl

@[simp] theorem qq_zero : qq 0 = 0 := by simp [qq]
@[simp] theorem qq_one : qq 1 = 1 := by simp [qq]

theorem qq_coeff_zero (u : Coord) : (qq u).coeff 0 = u.f0 := by
  simp [qq, coeff_X_zero]

theorem qq_add (u v : Coord) : qq (u + v) = qq u + qq v := by
  simp only [qq, add_f0, add_f1, add_f2, C_add]; ring

theorem qq_mul (u v : Coord) : qq (u * v) = qq u * qq v := by
  simp only [qq, mul_f0, mul_f1, mul_f2, C_mul]; ring

theorem r0_mul (u v : Coord) : r0 (u * v) = u.f0 * r0 v + v.f0 * r0 u := by
  simp only [r0, mul_n0, coeff_add, mul_coeff_zero, qq_coeff_zero, coeff_C_zero,
    coeff_X_zero, mul_assoc]
  ring

theorem tau_mul (u v : Coord) : tau (u * v) = u.f0 * tau v + v.f0 * tau u := by
  simp only [tau, r0_mul, mul_s0]; ring

instance : AddCommGroup Coord where
  add_assoc _ _ _ := by ext : 1 <;> simp <;> ring
  zero_add _ := by ext : 1 <;> simp
  add_zero _ := by ext : 1 <;> simp
  add_comm _ _ := by ext : 1 <;> simp <;> ring
  neg_add_cancel _ := by ext : 1 <;> exact neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Ring Coord where
  left_distrib _ _ _ := by ext : 1 <;> simp [tau, r0] <;> ring
  right_distrib _ _ _ := by ext : 1 <;> simp [qq_add, tau, r0] <;> ring
  zero_mul _ := by ext : 1 <;> simp
  mul_zero _ := by ext : 1 <;> simp [tau, r0]
  mul_assoc _ _ _ := by
    ext : 1 <;>
      simp only [mul_f0, mul_s0, mul_g, mul_f1, mul_f2, mul_h, mul_n0, mul_n1, mul_n3,
        qq_mul, r0_mul, tau_mul, C_add, C_mul] <;> ring
  one_mul _ := by ext : 1 <;> simp
  mul_one _ := by ext : 1 <;> simp [tau, r0]

instance : Module (ZMod 2) Coord where
  one_smul _ := by ext : 1 <;> simp
  mul_smul _ _ _ := by ext : 1 <;> simp [mul_smul] <;> ring
  smul_zero _ := by ext : 1 <;> simp
  smul_add _ _ _ := by ext : 1 <;> simp <;> ring
  add_smul _ _ _ := by ext : 1 <;> simp [add_smul] <;> ring
  zero_smul _ := by ext : 1 <;> simp

instance : Algebra (ZMod 2) Coord :=
  Algebra.ofModule
    (fun r x y => by
      ext : 1 <;> simp [qq, smul_eq_C_mul, tau, r0, C_mul] <;> ring)
    (fun r x y => by
      ext : 1 <;> simp [qq, smul_eq_C_mul, tau, r0, C_mul] <;> ring)


/-! ### The generators of `Coord` and the map `R_113 → Coord` -/

/-- The images in `Coord` of the six generators of `R_113`: `a₀, a₁, a₂, a₃` are indices
`0, 1, 2, 3` and `b₀, b₁` are indices `4, 5`. -/
def gen (i : Fin 6) : Coord where
  f0 := 0
  s0 := if i = 5 then 1 else 0
  g := if i = 0 then 1 else 0
  f1 := if i = 1 then 1 else 0
  f2 := if i = 2 then 1 else 0
  h := if i = 3 then 1 else 0
  n0 := if i = 4 then 1 else 0
  n1 := 0
  n3 := 0

/-- The image of `aⱼ`. -/
def genA (j : Fin 4) : Coord := gen (Fin.castLE (by omega) j)

/-- The image of `bᵢ`. -/
def genB (i : Fin 2) : Coord := gen (Fin.natAdd 4 i)

end

end Coord

open Coord

/-- The free algebra map `F₂⟨a, b⟩ → Coord`. -/
noncomputable def toCoordFree : R_113Free →ₐ[ZMod 2] Coord :=
  FreeAlgebra.lift (ZMod 2) gen

@[simp] theorem toCoordFree_A (j : Fin 4) : toCoordFree (R_113.A j) = genA j := by
  simp [toCoordFree, R_113.A, genA, FreeAlgebra.lift_ι_apply]

@[simp] theorem toCoordFree_B (i : Fin 2) : toCoordFree (R_113.B i) = genB i := by
  simp [toCoordFree, R_113.B, genB, FreeAlgebra.lift_ι_apply]

theorem toCoordFree_rel {x y : R_113Free} (hxy : R_113.Rel x y) :
    toCoordFree x = toCoordFree y := by
  cases hxy with
  | a0b0 => simp only [map_mul, map_zero, toCoordFree_A, toCoordFree_B]
            ext : 1 <;> simp [genA, genB, gen, qq, tau, r0, CharTwo.add_self_eq_zero]
  | a1b0_a0b1 => simp only [map_mul, map_add, map_zero, toCoordFree_A, toCoordFree_B]
                 ext : 1 <;> simp [genA, genB, gen, qq, tau, r0, CharTwo.add_self_eq_zero]
  | a1b1_a2b0 => simp only [map_mul, map_add, map_zero, toCoordFree_A, toCoordFree_B]
                 ext : 1 <;> simp [genA, genB, gen, qq, tau, r0, CharTwo.add_self_eq_zero]
  | a2b1_a3b0 => simp only [map_mul, map_add, map_zero, toCoordFree_A, toCoordFree_B]
                 ext : 1 <;> simp [genA, genB, gen, qq, tau, r0, CharTwo.add_self_eq_zero]
  | a3b1 => simp only [map_mul, map_zero, toCoordFree_A, toCoordFree_B]
            ext : 1 <;> simp [genA, genB, gen, qq, tau, r0, CharTwo.add_self_eq_zero]
  | a0a j => simp only [map_mul, map_zero, toCoordFree_A]
             fin_cases j <;> (ext : 1 <;> simp [genA, gen, qq, tau, r0, CharTwo.add_self_eq_zero])
  | a3a j => simp only [map_mul, map_zero, toCoordFree_A]
             fin_cases j <;> (ext : 1 <;> simp [genA, gen, qq, tau, r0, CharTwo.add_self_eq_zero])
  | a1a_a2a j => simp only [map_mul, map_add, map_zero, toCoordFree_A]
                 fin_cases j <;> (ext : 1 <;> simp [genA, gen, qq, tau, r0, CharTwo.add_self_eq_zero])
  | bb i j => simp only [map_mul, map_zero, toCoordFree_B]
              fin_cases i <;> fin_cases j <;> (ext : 1 <;> simp [genB, gen, qq, tau, r0, CharTwo.add_self_eq_zero])
  | ba i j => simp only [map_mul, map_zero, toCoordFree_A, toCoordFree_B]
              fin_cases i <;> fin_cases j <;> (ext : 1 <;> simp [genA, genB, gen, qq, tau, r0, CharTwo.add_self_eq_zero])

/-- The coordinate map `R_113 → Coord`. -/
noncomputable def toCoord : R_113 →ₐ[ZMod 2] Coord :=
  RingQuot.liftAlgHom (ZMod 2) ⟨toCoordFree, fun _ _ h => toCoordFree_rel h⟩

@[simp] theorem toCoord_mk (x : R_113Free) : toCoord (R_113.mk x) = toCoordFree x := by
  rw [toCoord, R_113.mk, RingQuot.liftAlgHom_mkAlgHom_apply]

@[simp] theorem toCoord_a (j : Fin 4) : toCoord (R_113.a j) = genA j := by
  simp [R_113.a]

@[simp] theorem toCoord_b (i : Fin 2) : toCoord (R_113.b i) = genB i := by
  simp [R_113.b]


/-! ### The subalgebra `F₂[a₂]` of `Coord` -/

theorem divX_X_eq : (X : Polynomial (ZMod 2)).divX = 1 := by
  ext n
  rcases n with _ | n <;> simp [coeff_divX, coeff_X, coeff_one]

theorem X_mul_divX_eq (p : Polynomial (ZMod 2)) : X * p.divX = p - C (p.coeff 0) :=
  eq_sub_of_add_eq (X_mul_divX_add p)

theorem divX_mul (p q : Polynomial (ZMod 2)) :
    (p * q).divX = p * q.divX + C (q.coeff 0) * p.divX := by
  have h1 := X_mul_divX_eq p
  have h2 := X_mul_divX_eq q
  have h3 := X_mul_divX_eq (p * q)
  have h4 : ((p * q).coeff 0 : ZMod 2) = p.coeff 0 * q.coeff 0 := mul_coeff_zero p q
  refine mul_left_cancel₀ (X_ne_zero (R := ZMod 2)) ?_
  calc X * ((p * q).divX) = p * q - C (p.coeff 0 * q.coeff 0) := by rw [h3, h4]
    _ = p * (X * q.divX) + (X * p.divX) * C (q.coeff 0) := by rw [h1, h2, C_mul]; ring
    _ = X * (p * q.divX + C (q.coeff 0) * p.divX) := by ring

@[simp] theorem algebraMap_f0 (r : ZMod 2) : (algebraMap (ZMod 2) Coord r).f0 = r := by
  rw [Algebra.algebraMap_eq_smul_one]; simp
@[simp] theorem algebraMap_s0 (r : ZMod 2) : (algebraMap (ZMod 2) Coord r).s0 = 0 := by
  rw [Algebra.algebraMap_eq_smul_one]; simp
@[simp] theorem algebraMap_g (r : ZMod 2) : (algebraMap (ZMod 2) Coord r).g = 0 := by
  rw [Algebra.algebraMap_eq_smul_one]; simp
@[simp] theorem algebraMap_f1 (r : ZMod 2) : (algebraMap (ZMod 2) Coord r).f1 = 0 := by
  rw [Algebra.algebraMap_eq_smul_one]; simp
@[simp] theorem algebraMap_f2 (r : ZMod 2) : (algebraMap (ZMod 2) Coord r).f2 = 0 := by
  rw [Algebra.algebraMap_eq_smul_one]; simp
@[simp] theorem algebraMap_h (r : ZMod 2) : (algebraMap (ZMod 2) Coord r).h = 0 := by
  rw [Algebra.algebraMap_eq_smul_one]; simp
@[simp] theorem algebraMap_n0 (r : ZMod 2) : (algebraMap (ZMod 2) Coord r).n0 = 0 := by
  rw [Algebra.algebraMap_eq_smul_one]; simp
@[simp] theorem algebraMap_n1 (r : ZMod 2) : (algebraMap (ZMod 2) Coord r).n1 = 0 := by
  rw [Algebra.algebraMap_eq_smul_one]; simp
@[simp] theorem algebraMap_n3 (r : ZMod 2) : (algebraMap (ZMod 2) Coord r).n3 = 0 := by
  rw [Algebra.algebraMap_eq_smul_one]; simp

/-- The underlying function of `A2hom`: `p ↦ p(a₂)`, i.e. `f₀ = p(0)` and `f₂ = p.divX`. -/
noncomputable def A2fun (p : Polynomial (ZMod 2)) : Coord :=
  ⟨p.coeff 0, 0, 0, 0, p.divX, 0, 0, 0, 0⟩

@[simp] theorem A2fun_f0 (p : Polynomial (ZMod 2)) : (A2fun p).f0 = p.coeff 0 := rfl
@[simp] theorem A2fun_s0 (p : Polynomial (ZMod 2)) : (A2fun p).s0 = 0 := rfl
@[simp] theorem A2fun_g (p : Polynomial (ZMod 2)) : (A2fun p).g = 0 := rfl
@[simp] theorem A2fun_f1 (p : Polynomial (ZMod 2)) : (A2fun p).f1 = 0 := rfl
@[simp] theorem A2fun_f2 (p : Polynomial (ZMod 2)) : (A2fun p).f2 = p.divX := rfl
@[simp] theorem A2fun_h (p : Polynomial (ZMod 2)) : (A2fun p).h = 0 := rfl
@[simp] theorem A2fun_n0 (p : Polynomial (ZMod 2)) : (A2fun p).n0 = 0 := rfl
@[simp] theorem A2fun_n1 (p : Polynomial (ZMod 2)) : (A2fun p).n1 = 0 := rfl
@[simp] theorem A2fun_n3 (p : Polynomial (ZMod 2)) : (A2fun p).n3 = 0 := rfl

@[simp] theorem qq_A2fun (p : Polynomial (ZMod 2)) : qq (A2fun p) = p := by
  simp only [qq, A2fun_f0, A2fun_f1, A2fun_f2, zero_add, add_comm (C (p.coeff 0))]
  exact X_mul_divX_add p

/-- The `F₂`-algebra map `F₂[x] → Coord`, `x ↦ a₂`. -/
noncomputable def A2hom : Polynomial (ZMod 2) →ₐ[ZMod 2] Coord where
  toFun := A2fun
  map_one' := by ext : 1 <;> simp [divX_one]
  map_mul' p q := by ext : 1 <;> simp [divX_mul, tau, r0]
  map_zero' := by ext : 1 <;> simp [divX_zero]
  map_add' p q := by ext : 1 <;> simp [divX_add]
  commutes' r := by ext : 1 <;> simp [Algebra.algebraMap_eq_smul_one]

@[simp] theorem A2hom_apply (p : Polynomial (ZMod 2)) : A2hom p = A2fun p := rfl

@[simp] theorem genA_two : genA 2 = gen 2 := rfl
@[simp] theorem genA_zero : genA 0 = gen 0 := rfl
@[simp] theorem genA_one : genA 1 = gen 1 := rfl
@[simp] theorem genA_three : genA 3 = gen 3 := rfl
@[simp] theorem genB_zero : genB 0 = gen 4 := rfl
@[simp] theorem genB_one : genB 1 = gen 5 := rfl

theorem aeval_genA2 :
    (Polynomial.aeval (genA 2) : Polynomial (ZMod 2) →ₐ[ZMod 2] Coord) = A2hom := by
  refine Polynomial.algHom_ext ?_
  rw [aeval_X, A2hom_apply]
  ext : 1 <;> simp [genA, gen, A2fun, divX_X_eq]


/-! ### The relations of `R_113`, in the form used below -/

theorem neg_eq (x : R_113) : -x = x := by
  have h : ((-1 : ZMod 2)) = 1 := by decide
  calc -x = (-1 : ZMod 2) • x := by rw [neg_smul, one_smul]
    _ = (1 : ZMod 2) • x := by rw [h]
    _ = x := one_smul _ _

theorem eq_of_add_eq_zero {x y : R_113} (hx : x + y = 0) : x = y := by
  rw [← R_113.neg_eq y]; exact eq_neg_of_add_eq_zero_left hx

theorem rel_a0a (j : Fin 4) : R_113.a 0 * R_113.a j = 0 := by
  rw [R_113.a, R_113.a, ← map_mul]
  exact (RingQuot.mkAlgHom_rel (ZMod 2) (R_113.Rel.a0a j)).trans (map_zero _)

theorem rel_a3a (j : Fin 4) : R_113.a 3 * R_113.a j = 0 := by
  rw [R_113.a, R_113.a, ← map_mul]
  exact (RingQuot.mkAlgHom_rel (ZMod 2) (R_113.Rel.a3a j)).trans (map_zero _)

theorem rel_a1a (j : Fin 4) : R_113.a 1 * R_113.a j = R_113.a 2 * R_113.a j := by
  refine R_113.eq_of_add_eq_zero ?_
  rw [R_113.a, R_113.a, R_113.a, ← map_mul, ← map_mul, ← map_add]
  exact (RingQuot.mkAlgHom_rel (ZMod 2) (R_113.Rel.a1a_a2a j)).trans (map_zero _)

theorem rel_a3b1 : R_113.a 3 * R_113.b 1 = 0 := by
  rw [R_113.a, R_113.b, ← map_mul]
  exact (RingQuot.mkAlgHom_rel (ZMod 2) R_113.Rel.a3b1).trans (map_zero _)

theorem rel_a1b0 : R_113.a 1 * R_113.b 0 = R_113.a 0 * R_113.b 1 := by
  refine R_113.eq_of_add_eq_zero ?_
  rw [R_113.a, R_113.a, R_113.b, R_113.b, ← map_mul, ← map_mul, ← map_add]
  exact (RingQuot.mkAlgHom_rel (ZMod 2) R_113.Rel.a1b0_a0b1).trans (map_zero _)

theorem rel_a2b0 : R_113.a 2 * R_113.b 0 = R_113.a 1 * R_113.b 1 := by
  refine (R_113.eq_of_add_eq_zero (x := R_113.a 1 * R_113.b 1) ?_).symm
  rw [R_113.a, R_113.a, R_113.b, R_113.b, ← map_mul, ← map_mul, ← map_add]
  exact (RingQuot.mkAlgHom_rel (ZMod 2) R_113.Rel.a1b1_a2b0).trans (map_zero _)

theorem rel_a3b0 : R_113.a 3 * R_113.b 0 = R_113.a 2 * R_113.b 1 := by
  refine (R_113.eq_of_add_eq_zero (x := R_113.a 2 * R_113.b 1) ?_).symm
  rw [R_113.a, R_113.a, R_113.b, R_113.b, ← map_mul, ← map_mul, ← map_add]
  exact (RingQuot.mkAlgHom_rel (ZMod 2) R_113.Rel.a2b1_a3b0).trans (map_zero _)

/-! ### The section `ofC : Coord → R_113` -/

/-- `p ↦ p(a₂)`. -/
noncomputable def pw (p : Polynomial (ZMod 2)) : R_113 := Polynomial.aeval (R_113.a 2) p

@[simp] theorem pw_zero : pw 0 = 0 := map_zero _
theorem pw_add (p q : Polynomial (ZMod 2)) : pw (p + q) = pw p + pw q := map_add _ _ _
theorem pw_smul (r : ZMod 2) (p : Polynomial (ZMod 2)) : pw (r • p) = r • pw p := map_smul _ _ _
@[simp] theorem pw_C (r : ZMod 2) : pw (C r) = algebraMap (ZMod 2) R_113 r := by simp [pw]
@[simp] theorem pw_one : pw 1 = 1 := map_one _

theorem pw_mul (p q : Polynomial (ZMod 2)) : pw (p * q) = pw p * pw q := map_mul _ _ _
@[simp] theorem pw_X : pw X = R_113.a 2 := by simp [pw]

theorem pw_mul_a2 (p : Polynomial (ZMod 2)) : pw p * R_113.a 2 = pw (X * p) := by
  rw [mul_comm X p, pw_mul, pw_X]

theorem toCoord_pw (p : Polynomial (ZMod 2)) : toCoord (pw p) = A2fun p := by
  rw [pw, ← Polynomial.aeval_algHom_apply, toCoord_a]
  rw [show (Polynomial.aeval (genA 2) : Polynomial (ZMod 2) →ₐ[ZMod 2] Coord) p = A2hom p by
    rw [aeval_genA2]]
  rfl

/-- The coordinate description of an element of `R_113`. -/
noncomputable def ofCFun (c : Coord) : R_113 :=
  algebraMap (ZMod 2) R_113 c.f0 + pw c.g * R_113.a 0 + pw c.f1 * R_113.a 1
    + pw c.f2 * R_113.a 2 + pw c.h * R_113.a 3 + pw c.n0 * R_113.b 0
    + pw c.n1 * (R_113.a 1 * R_113.b 0) + pw c.n3 * (R_113.a 3 * R_113.b 0)
    + c.s0 • R_113.b 1

/-- `ofCFun` as a linear map. -/
noncomputable def ofC : Coord →ₗ[ZMod 2] R_113 where
  toFun := ofCFun
  map_add' u v := by
    simp only [ofCFun, add_f0, add_s0, add_g, add_f1, add_f2, add_h, add_n0, add_n1, add_n3,
      map_add, pw_add, add_mul, add_smul]
    abel
  map_smul' r u := by
    rcases (show r = 0 ∨ r = 1 by revert r; decide) with rfl | rfl <;> simp [ofCFun]

@[simp] theorem ofC_apply (c : Coord) : ofC c = ofCFun c := rfl


/-! ### `toCoord ∘ ofC = id` -/

theorem A2fun_mul_gen0 (p : Polynomial (ZMod 2)) :
    A2fun p * gen 0 = ⟨0, 0, p, 0, 0, 0, 0, 0, 0⟩ := by
  ext : 1 <;> simp [gen, tau, r0]
theorem A2fun_mul_gen1 (p : Polynomial (ZMod 2)) :
    A2fun p * gen 1 = ⟨0, 0, 0, p, 0, 0, 0, 0, 0⟩ := by
  ext : 1 <;> simp [gen, tau, r0]
theorem A2fun_mul_gen2 (p : Polynomial (ZMod 2)) :
    A2fun p * gen 2 = ⟨0, 0, 0, 0, p, 0, 0, 0, 0⟩ := by
  ext : 1 <;> simp [gen, tau, r0]
theorem A2fun_mul_gen3 (p : Polynomial (ZMod 2)) :
    A2fun p * gen 3 = ⟨0, 0, 0, 0, 0, p, 0, 0, 0⟩ := by
  ext : 1 <;> simp [gen, tau, r0]
theorem A2fun_mul_gen4 (p : Polynomial (ZMod 2)) :
    A2fun p * gen 4 = ⟨0, 0, 0, 0, 0, 0, p, 0, 0⟩ := by
  ext : 1 <;> simp [gen, tau, r0]
theorem gen1_mul_gen4 : gen 1 * gen 4 = ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩ := by
  ext : 1 <;> simp [gen, qq, tau, r0, CharTwo.add_self_eq_zero]
theorem gen3_mul_gen4 : gen 3 * gen 4 = ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩ := by
  ext : 1 <;> simp [gen, qq, tau, r0]
theorem A2fun_mul_e1 (p : Polynomial (ZMod 2)) :
    A2fun p * ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩ = ⟨0, 0, 0, 0, 0, 0, 0, p, 0⟩ := by
  ext : 1 <;> simp [tau, r0]
theorem A2fun_mul_e3 (p : Polynomial (ZMod 2)) :
    A2fun p * ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩ = ⟨0, 0, 0, 0, 0, 0, 0, 0, p⟩ := by
  ext : 1 <;> simp [tau, r0]

theorem toCoord_ofC (c : Coord) : toCoord (ofC c) = c := by
  rw [ofC_apply, ofCFun]
  simp only [map_add, map_mul, AlgHom.commutes, toCoord_pw, toCoord_a, toCoord_b, map_smul,
    genA_zero, genA_one, genA_two, genA_three, genB_zero, genB_one,
    A2fun_mul_gen0, A2fun_mul_gen1, A2fun_mul_gen2, A2fun_mul_gen3, A2fun_mul_gen4,
    gen1_mul_gen4, gen3_mul_gen4, A2fun_mul_e1, A2fun_mul_e3]
  ext : 1 <;> simp [gen]

/-! ### `ofC` is surjective: the listed monomials span `R_113` -/

theorem pw_a2_mul (p : Polynomial (ZMod 2)) (x : R_113) :
    pw p * (R_113.a 2 * x) = pw (X * p) * x := by
  rw [← mul_assoc, pw_mul_a2]

theorem mul_gen0 (c : Coord) : c * gen 0 = ⟨0, 0, qq c, 0, 0, 0, 0, 0, 0⟩ := by
  ext : 1 <;> simp [gen, tau, r0]
theorem mul_gen1 (c : Coord) : c * gen 1 = ⟨0, 0, 0, qq c, 0, 0, 0, 0, 0⟩ := by
  ext : 1 <;> simp [gen, tau, r0]
theorem mul_gen2 (c : Coord) : c * gen 2 = ⟨0, 0, 0, 0, qq c, 0, 0, 0, 0⟩ := by
  ext : 1 <;> simp [gen, tau, r0]
theorem mul_gen3 (c : Coord) : c * gen 3 = ⟨0, 0, 0, 0, 0, qq c, 0, 0, 0⟩ := by
  ext : 1 <;> simp [gen, tau, r0]
theorem mul_gen4 (c : Coord) :
    c * gen 4 = ⟨0, 0, 0, 0, 0, 0, C c.f0 + X * c.f2, c.f1, c.h⟩ := by
  ext : 1 <;> simp [gen, qq, tau, r0] ; ring_nf ; simp [CharTwo.two_eq_zero]
theorem mul_gen5 (c : Coord) :
    c * gen 5 = ⟨0, c.f0, 0, 0, 0, 0, X * c.f1, c.g, c.f2⟩ := by
  ext : 1 <;> simp [gen, tau, r0]

theorem ofC_lit_g (p : Polynomial (ZMod 2)) :
    ofC ⟨0, 0, p, 0, 0, 0, 0, 0, 0⟩ = pw p * R_113.a 0 := by simp [ofC_apply, ofCFun]
theorem ofC_lit_f1 (p : Polynomial (ZMod 2)) :
    ofC ⟨0, 0, 0, p, 0, 0, 0, 0, 0⟩ = pw p * R_113.a 1 := by simp [ofC_apply, ofCFun]
theorem ofC_lit_f2 (p : Polynomial (ZMod 2)) :
    ofC ⟨0, 0, 0, 0, p, 0, 0, 0, 0⟩ = pw p * R_113.a 2 := by simp [ofC_apply, ofCFun]
theorem ofC_lit_h (p : Polynomial (ZMod 2)) :
    ofC ⟨0, 0, 0, 0, 0, p, 0, 0, 0⟩ = pw p * R_113.a 3 := by simp [ofC_apply, ofCFun]
theorem ofC_lit_b0 (p q r : Polynomial (ZMod 2)) :
    ofC ⟨0, 0, 0, 0, 0, 0, p, q, r⟩ =
      pw p * R_113.b 0 + pw q * (R_113.a 1 * R_113.b 0) + pw r * (R_113.a 3 * R_113.b 0) := by
  simp [ofC_apply, ofCFun]
theorem ofC_lit_b1 (t : ZMod 2) (p q r : Polynomial (ZMod 2)) :
    ofC ⟨0, t, 0, 0, 0, 0, p, q, r⟩ =
      pw p * R_113.b 0 + pw q * (R_113.a 1 * R_113.b 0) + pw r * (R_113.a 3 * R_113.b 0)
        + t • R_113.b 1 := by
  simp [ofC_apply, ofCFun]

theorem pw_qq (c : Coord) :
    pw (qq c) = algebraMap (ZMod 2) R_113 c.f0 + pw (X * c.f1) + pw (X * c.f2) := by
  rw [qq, mul_add, pw_add, pw_add, pw_C, ← add_assoc]

theorem ofC_mul_a0 (c : Coord) : ofC c * R_113.a 0 = ofC (c * gen 0) := by
  rw [mul_gen0, ofC_lit_g, pw_qq]
  simp only [ofC_apply, ofCFun, add_mul, smul_mul_assoc, mul_assoc, R_113.rel_a0a,
    R_113.rel_a3a, R_113.rel_a1a, R_113.b_mul_a, mul_zero, smul_zero, pw_a2_mul, add_zero
    ]

theorem ofC_mul_a1 (c : Coord) : ofC c * R_113.a 1 = ofC (c * gen 1) := by
  rw [mul_gen1, ofC_lit_f1, pw_qq]
  simp only [ofC_apply, ofCFun, add_mul, smul_mul_assoc, mul_assoc, R_113.rel_a0a,
    R_113.rel_a3a, R_113.rel_a1a, R_113.b_mul_a, mul_zero, smul_zero, pw_a2_mul, add_zero
    ]

theorem ofC_mul_a2 (c : Coord) : ofC c * R_113.a 2 = ofC (c * gen 2) := by
  rw [mul_gen2, ofC_lit_f2, pw_qq]
  simp only [ofC_apply, ofCFun, add_mul, smul_mul_assoc, mul_assoc, R_113.rel_a0a,
    R_113.rel_a3a, R_113.rel_a1a, R_113.b_mul_a, mul_zero, smul_zero, pw_a2_mul, add_zero
    ]

theorem ofC_mul_a3 (c : Coord) : ofC c * R_113.a 3 = ofC (c * gen 3) := by
  rw [mul_gen3, ofC_lit_h, pw_qq]
  simp only [ofC_apply, ofCFun, add_mul, smul_mul_assoc, mul_assoc, R_113.rel_a0a,
    R_113.rel_a3a, R_113.rel_a1a, R_113.b_mul_a, mul_zero, smul_zero, pw_a2_mul, add_zero
    ]

theorem ofC_mul_b0 (c : Coord) : ofC c * R_113.b 0 = ofC (c * gen 4) := by
  rw [mul_gen4, ofC_lit_b0, pw_add, pw_C]
  simp only [ofC_apply, ofCFun, add_mul, smul_mul_assoc, mul_assoc, R_113.a_mul_b_zero,
    R_113.b_mul_b, mul_zero, smul_zero, pw_a2_mul, add_zero
    ]
  abel

theorem ofC_mul_b1 (c : Coord) : ofC c * R_113.b 1 = ofC (c * gen 5) := by
  rw [mul_gen5, ofC_lit_b1]
  simp only [ofC_apply, ofCFun, add_mul, mul_assoc, R_113.rel_a3b1,
    ← R_113.rel_a1b0, ← R_113.rel_a2b0, ← R_113.rel_a3b0, R_113.b_mul_b, 
    mul_zero, pw_a2_mul, add_zero, Algebra.smul_def, ← pw_C]
  abel


/-! ### `R_113 ≃ₐ[F₂] Coord` -/

theorem ofC_one : ofC ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩ = 1 := by simp [ofC_apply, ofCFun]

theorem ofC_mul_gen (c : Coord) (i : Fin 6) :
    ofC c * R_113.mk (FreeAlgebra.ι (ZMod 2) i) = ofC (c * gen i) := by
  fin_cases i
  · exact ofC_mul_a0 c
  · exact ofC_mul_a1 c
  · exact ofC_mul_a2 c
  · exact ofC_mul_a3 c
  · exact ofC_mul_b0 c
  · exact ofC_mul_b1 c

theorem ofC_mul_mem (x : R_113Free) : ∀ c : Coord, ∃ d : Coord, ofC c * R_113.mk x = ofC d := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
      intro c
      refine ⟨r • c, ?_⟩
      rw [AlgHom.commutes, map_smul, ← Algebra.commutes, ← Algebra.smul_def]
  | grade1 i => exact fun c => ⟨c * gen i, ofC_mul_gen c i⟩
  | mul x y hx hy =>
      intro c
      obtain ⟨d, hd⟩ := hx c
      obtain ⟨e, he⟩ := hy d
      exact ⟨e, by rw [map_mul, ← mul_assoc, hd, he]⟩
  | add x y hx hy =>
      intro c
      obtain ⟨d, hd⟩ := hx c
      obtain ⟨e, he⟩ := hy c
      exact ⟨d + e, by rw [map_add, mul_add, hd, he, map_add]⟩

/-- **The normal form**: every element of `R_113` is an `F₂`-combination of
`1`, `a₂ᵏa₀`, `a₂ᵏa₁`, `a₂ᵏ⁺¹`, `a₂ᵏa₃`, `a₂ᵏb₀`, `a₂ᵏa₁b₀`, `a₂ᵏa₃b₀`, `b₁`. -/
theorem ofC_surjective : Function.Surjective ofC := by
  intro y
  obtain ⟨x, rfl⟩ := R_113.mk_surjective y
  obtain ⟨d, hd⟩ := ofC_mul_mem x ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩
  exact ⟨d, by rw [← hd, ofC_one, one_mul]⟩

theorem toCoord_bijective : Function.Bijective toCoord := by
  refine ⟨fun x y hxy => ?_, fun c => ⟨ofC c, toCoord_ofC c⟩⟩
  obtain ⟨c, rfl⟩ := ofC_surjective x
  obtain ⟨d, rfl⟩ := ofC_surjective y
  rw [toCoord_ofC, toCoord_ofC] at hxy
  rw [hxy]

/-- **`RING_000113` is the coordinate algebra `Coord`** — Nielsen's Claim 5. -/
noncomputable def coordEquiv : R_113 ≃ₐ[ZMod 2] Coord :=
  AlgEquiv.ofBijective toCoord toCoord_bijective


/-! ### Zero divisors in `Coord`

The computations behind Nielsen's Claims 6, 7 and 8.  Everything is commutative algebra in
`F₂[x]`, which is a domain. -/

namespace Coord

variable {u v : Coord}

theorem eq_zero_of_coords (h0 : u.f0 = 0) (hs : u.s0 = 0) (hg : u.g = 0) (h1 : u.f1 = 0)
    (h2 : u.f2 = 0) (hh : u.h = 0) (hn0 : u.n0 = 0) (hn1 : u.n1 = 0) (hn3 : u.n3 = 0) :
    u = 0 := by
  ext : 1 <;> simpa using ‹_›

theorem padd {p q : Polynomial (ZMod 2)} (h : p + q = 0) : p = q := by
  have : p = -q := eq_neg_of_add_eq_zero_left h
  rwa [CharTwo.neg_eq] at this

theorem qq_ne_zero_of_f0 (h : u.f0 = 1) : qq u ≠ 0 := by
  intro hq
  have := qq_coeff_zero u
  rw [hq, h] at this
  simp at this

theorem ez_f0 (h : u * v = 0) : u.f0 * v.f0 = 0 := by
  have := congrArg Coord.f0 h; simpa using this
theorem ez_s0 (h : u * v = 0) : u.f0 * v.s0 + v.f0 * u.s0 = 0 := by
  have := congrArg Coord.s0 h; simpa using this
theorem ez_g (h : u * v = 0) : qq u * v.g + C v.f0 * u.g = 0 := by
  have := congrArg Coord.g h; simpa using this
theorem ez_f1 (h : u * v = 0) : qq u * v.f1 + C v.f0 * u.f1 = 0 := by
  have := congrArg Coord.f1 h; simpa using this
theorem ez_f2 (h : u * v = 0) : qq u * v.f2 + C v.f0 * u.f2 = 0 := by
  have := congrArg Coord.f2 h; simpa using this
theorem ez_h (h : u * v = 0) : qq u * v.h + C v.f0 * u.h = 0 := by
  have := congrArg Coord.h h; simpa using this
theorem ez_n0 (h : u * v = 0) :
    qq u * v.n0 + X * u.f1 * C (tau v) + C v.f0 * u.n0 = 0 := by
  have := congrArg Coord.n0 h; simpa using this
theorem ez_n1 (h : u * v = 0) :
    qq u * v.n1 + u.f1 * C (r0 v) + u.g * C v.s0 + C v.f0 * u.n1 = 0 := by
  have := congrArg Coord.n1 h; simpa using this
theorem ez_n3 (h : u * v = 0) :
    qq u * v.n3 + u.h * C (r0 v) + u.f2 * C v.s0 + C v.f0 * u.n3 = 0 := by
  have := congrArg Coord.n3 h; simpa using this

/-- If the left factor has `f₀ = 1` then the right factor vanishes. -/
theorem right_eq_zero_of_f0_left (h : u * v = 0) (hu : u.f0 = 1) : v = 0 := by
  have hq : qq u ≠ 0 := qq_ne_zero_of_f0 hu
  have cancel : ∀ p : Polynomial (ZMod 2), qq u * p = 0 → p = 0 := by
    intro p hp; rcases mul_eq_zero.1 hp with h' | h'
    · exact absurd h' hq
    · exact h'
  have hv0 : v.f0 = 0 := by have := ez_f0 h; rwa [hu, one_mul] at this
  have hvs : v.s0 = 0 := by
    have := ez_s0 h; rwa [hu, one_mul, hv0, zero_mul, add_zero] at this
  have hg : v.g = 0 := cancel _ (by
    have := ez_g h; rwa [hv0, map_zero, zero_mul, add_zero] at this)
  have h1 : v.f1 = 0 := cancel _ (by
    have := ez_f1 h; rwa [hv0, map_zero, zero_mul, add_zero] at this)
  have h2 : v.f2 = 0 := cancel _ (by
    have := ez_f2 h; rwa [hv0, map_zero, zero_mul, add_zero] at this)
  have hh : v.h = 0 := cancel _ (by
    have := ez_h h; rwa [hv0, map_zero, zero_mul, add_zero] at this)
  have hn0' : qq u * v.n0 + X * u.f1 * C (tau v) = 0 := by
    have := ez_n0 h; rwa [hv0, map_zero, zero_mul, add_zero] at this
  have hr0 : r0 v = 0 := by
    have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) hn0'
    simp only [coeff_add, mul_coeff_zero, qq_coeff_zero, hu, one_mul, coeff_X_zero,
      zero_mul, coeff_zero, add_zero] at hc
    exact hc
  have htau : tau v = 0 := by rw [tau, hr0, hvs, add_zero]
  have hn0 : v.n0 = 0 := cancel _ (by rwa [htau, map_zero, mul_zero, add_zero] at hn0')
  have hn1 : v.n1 = 0 := cancel _ (by
    have := ez_n1 h
    rwa [hv0, map_zero, zero_mul, add_zero, hr0, map_zero, mul_zero, add_zero, hvs, map_zero,
      mul_zero, add_zero] at this)
  have hn3 : v.n3 = 0 := cancel _ (by
    have := ez_n3 h
    rwa [hv0, map_zero, zero_mul, add_zero, hr0, map_zero, mul_zero, add_zero, hvs, map_zero,
      mul_zero, add_zero] at this)
  exact eq_zero_of_coords hv0 hvs hg h1 h2 hh hn0 hn1 hn3

/-- If the right factor has `f₀ = 1` then the left factor vanishes. -/
theorem left_eq_zero_of_f0_right (h : u * v = 0) (hv : v.f0 = 1) : u = 0 := by
  have hu0 : u.f0 = 0 := by have := ez_f0 h; rwa [hv, mul_one] at this
  have hP : qq u = X * (u.f1 + u.f2) := by rw [qq, hu0, map_zero, zero_add]
  have hqv : qq v ≠ 0 := qq_ne_zero_of_f0 hv
  have hg : qq u * v.g + u.g = 0 := by have := ez_g h; rwa [hv, map_one, one_mul] at this
  have h1 : qq u * v.f1 + u.f1 = 0 := by have := ez_f1 h; rwa [hv, map_one, one_mul] at this
  have h2 : qq u * v.f2 + u.f2 = 0 := by have := ez_f2 h; rwa [hv, map_one, one_mul] at this
  have hh : qq u * v.h + u.h = 0 := by have := ez_h h; rwa [hv, map_one, one_mul] at this
  have hqq : (u.f1 + u.f2) * qq v = 0 := by
    rw [qq, hv, map_one]
    rw [hP] at h1 h2
    linear_combination h1 + h2
  have hP0 : u.f1 + u.f2 = 0 := by
    rcases mul_eq_zero.1 hqq with h' | h'
    · exact h'
    · exact absurd h' hqv
  have hq0 : qq u = 0 := by rw [hP, hP0, mul_zero]
  rw [hq0, zero_mul, zero_add] at hg h1 h2 hh
  have hs : u.s0 = 0 := by
    have := ez_s0 h; rwa [hu0, zero_mul, zero_add, hv, one_mul] at this
  have hn0 : u.n0 = 0 := by
    have := ez_n0 h
    rwa [hq0, zero_mul, zero_add, h1, mul_zero, zero_mul, zero_add, hv, map_one, one_mul] at this
  have hn1 : u.n1 = 0 := by
    have := ez_n1 h
    rwa [hq0, zero_mul, zero_add, h1, zero_mul, zero_add, hg, zero_mul, zero_add, hv, map_one,
      one_mul] at this
  have hn3 : u.n3 = 0 := by
    have := ez_n3 h
    rwa [hq0, zero_mul, zero_add, hh, zero_mul, zero_add, h2, zero_mul, zero_add, hv, map_one,
      one_mul] at this
  exact eq_zero_of_coords hu0 hs hg h1 h2 hh hn0 hn1 hn3

/-- Nielsen's Claim 6, the hard step: if both factors are in the augmentation ideal and
`Q u ≠ 0`, the right factor must vanish. -/
theorem right_eq_zero_of_qq_ne (h : u * v = 0) (hu0 : u.f0 = 0) (hv0 : v.f0 = 0)
    (hq : qq u ≠ 0) : v = 0 := by
  set P := u.f1 + u.f2 with hPdef
  have hP : qq u = X * P := by rw [qq, hu0, map_zero, zero_add]
  have hPne : P ≠ 0 := by
    intro h0; exact hq (by rw [hP, h0, mul_zero])
  have cancelP : ∀ p : Polynomial (ZMod 2), P * p = 0 → p = 0 := by
    intro p hp; rcases mul_eq_zero.1 hp with h' | h'
    · exact absurd h' hPne
    · exact h'
  have cancelXP : ∀ p : Polynomial (ZMod 2), X * P * p = 0 → p = 0 := by
    intro p hp
    refine cancelP p ?_
    refine mul_left_cancel₀ (X_ne_zero (R := ZMod 2)) ?_
    rw [mul_zero, ← mul_assoc]; exact hp
  have hg : v.g = 0 := cancelXP _ (by
    have := ez_g h; rwa [hv0, map_zero, zero_mul, add_zero, hP] at this)
  have h1 : v.f1 = 0 := cancelXP _ (by
    have := ez_f1 h; rwa [hv0, map_zero, zero_mul, add_zero, hP] at this)
  have h2 : v.f2 = 0 := cancelXP _ (by
    have := ez_f2 h; rwa [hv0, map_zero, zero_mul, add_zero, hP] at this)
  have hh : v.h = 0 := cancelXP _ (by
    have := ez_h h; rwa [hv0, map_zero, zero_mul, add_zero, hP] at this)
  have E0 : P * v.n0 + u.f1 * C (tau v) = 0 := by
    have hx := ez_n0 h
    rw [hv0, map_zero, zero_mul, add_zero, hP] at hx
    refine mul_left_cancel₀ (X_ne_zero (R := ZMod 2)) ?_
    rw [mul_zero]
    linear_combination hx
  have E1 : X * P * v.n1 + u.f1 * C (r0 v) + u.g * C v.s0 = 0 := by
    have hx := ez_n1 h; rwa [hv0, map_zero, zero_mul, add_zero, hP] at hx
  have E3 : X * P * v.n3 + u.h * C (r0 v) + u.f2 * C v.s0 = 0 := by
    have hx := ez_n3 h; rwa [hv0, map_zero, zero_mul, add_zero, hP] at hx
  rcases DartLean.SemiArtinianCompletion.zmod2_cases (r0 v) with hr | hr <;> rcases DartLean.SemiArtinianCompletion.zmod2_cases v.s0 with hs | hs
  · -- r₀ v = 0, s₀ v = 0
    have htau : tau v = 0 := by rw [tau, hr, hs, add_zero]
    have hn0 : v.n0 = 0 := cancelP _ (by rw [htau, map_zero, mul_zero, add_zero] at E0; exact E0)
    have hn1 : v.n1 = 0 := cancelXP _ (by
      rw [hr, map_zero, mul_zero, add_zero, hs, map_zero, mul_zero, add_zero] at E1; exact E1)
    have hn3 : v.n3 = 0 := cancelXP _ (by
      rw [hr, map_zero, mul_zero, add_zero, hs, map_zero, mul_zero, add_zero] at E3; exact E3)
    exact eq_zero_of_coords hv0 hs hg h1 h2 hh hn0 hn1 hn3
  · -- r₀ v = 0, s₀ v = 1: the `s₀` case
    exfalso
    have htau : tau v = 1 := by rw [tau, hr, hs, zero_add]
    rw [htau, map_one, mul_one] at E0
    rw [hr, map_zero, mul_zero, add_zero, hs, map_one, mul_one] at E3
    have key : P * (1 + v.n0 + X * v.n3) = 0 := by linear_combination E0 + E3
    have : (1 : Polynomial (ZMod 2)) + v.n0 + X * v.n3 = 0 := cancelP _ key
    have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) this
    simp only [coeff_add, AddMonoidAlgebra.coeff_one_zero, mul_coeff_zero, coeff_X_zero, zero_mul, add_zero,
      coeff_zero] at hc
    rw [← r0] at hc
    rw [hr] at hc
    simp at hc
  · -- r₀ v = 1, s₀ v = 0
    exfalso
    have htau : tau v = 1 := by rw [tau, hr, hs, add_zero]
    rw [htau, map_one, mul_one] at E0
    rw [hr, map_one, mul_one, hs, map_zero, mul_zero, add_zero] at E1
    have key : P * (v.n0 + X * v.n1) = 0 := by
      have hA : P * v.n0 = u.f1 := padd E0
      have hB : X * P * v.n1 = u.f1 := padd E1
      calc P * (v.n0 + X * v.n1) = P * v.n0 + X * P * v.n1 := by ring
        _ = u.f1 + u.f1 := by rw [hA, hB]
        _ = 0 := CharTwo.add_self_eq_zero _
    have hz : v.n0 + X * v.n1 = 0 := cancelP _ key
    have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) hz
    simp only [coeff_add, mul_coeff_zero, coeff_X_zero, zero_mul, add_zero, coeff_zero] at hc
    rw [← r0, hr] at hc
    simp at hc
  · -- r₀ v = 1, s₀ v = 1
    exfalso
    have htau : tau v = 0 := by rw [tau, hr, hs]; decide
    rw [htau, map_zero, mul_zero, add_zero] at E0
    have hn0 : v.n0 = 0 := cancelP _ E0
    have : r0 v = 0 := by rw [r0, hn0, coeff_zero]
    rw [hr] at this
    simp at this

end Coord

end R_113

end DartLean
