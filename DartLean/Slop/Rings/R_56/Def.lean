module

public import DartLean.Slop.Rings.R_56.ExistentiallyClosed
public import DartLean.Slop.Rings.R_56.ExistentiallyClosedWitness
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

/-! # DART `RING_000056`: the Faith–Menal counterexample

DaRT: *Let $D$ be a countable, existentially closed division ring over a field $F$. Let
$S=D\otimes_F F(x)$. Let $R$ be the trivial extension $T(S,D)$ of $S$ by the $S$-module $D$.*

Sources:
* C. Faith, P. Menal, *A counter example to a conjecture of Johns*, Proc. Amer. Math. Soc.
  **116** (1992) 21–26, **Corollary 2.3**, pp. 23–24.
* W. K. Nicholson, M. F. Yousif, *Quasi-Frobenius Rings*, Cambridge Tracts in Math. 158, CUP 2003,
  **Example 8.16**, p. 212.
* P. M. Cohn, *Skew Fields: Theory of General Division Rings*, CUP 1995: existentially closed
  skew fields §6.5 (definition p. 309 + Prop. 6.5.1; Cor. 6.5.10 p. 315), and p. 392,
  eqs. (9)–(10), which repeat the Faith–Menal construction.

## The bimodule structure (divergence from DaRT's text)

DaRT does not say how `S` acts on `D`.  Following Faith–Menal Cor. 2.3 (and Cohn p. 392):

* **Right action** (FM Cor. 2.3(i), Cohn p. 392 (9)): fix `a ∈ D` transcendental over `F`;
  `w · (d' ⊗ p(x)) = p(a) w d'`.
* **Left action** (FM Cor. 2.3(ii), Cohn p. 392 (10)): an `F`-algebra embedding
  `α : D ↪ C_D(a)` (it exists for countable e.c. `D` by Cohn Cor. 6.5.10 — FM cite Cohn's
  earlier *Skew field constructions* Thm. 6.2.7), and `β : F(x) → C_D(a)`, `x ↦ a`, give
  `γ = α ⊗ β : S → C_D(a)`; `s · w = γ(s) w`.  `α(D) ⊆ C_D(a)` and `β(F(x)) ⊆ F(a)` commute
  (here: `β` lands in the double centralizer `K = C_D(C_D(a))`, a commutative skew subfield).
* The actions commute since `γ(s) ∈ C_D(a)` commutes with `p(a) ∈ K`.

So `R_56.Param` carries, beyond DaRT's `F`, `D` (countable, e.c. over `F`), the choice of `a`
(transcendental over `F`) and of `α : D →ₐ[F] C_D(a)`.  The properties of `R_56` do not depend
on these choices (FM prove them for any such `a`, `α`).

`Algebra F D` makes `F` central in `D`, as FM ("a field over a central field `k`") and Cohn
require.  The existential-closure predicate is `DartLean.IsExistentiallyClosed` (Cohn p. 309,
finite systems of equations suffice by Prop. 6.5.1; N&Y's "every set of equations" must mean
every *finite* set).

`R_56.Param.nonempty` takes `F = ℚ` and the countable e.c. skew field `D` built in
`DartLean/Slop/Rings/R_56/ExistentiallyClosedWitness.lean`. There a chain of HNN extensions
(`DartLean.exists_hnn`) produces `D` together with `a` and `α : D ↪ C_D(a)`.
-/

namespace DartLean

universe u

open Polynomial TensorProduct MulOpposite

/-- DaRT's parameters for `RING_000056`, plus the choice of `a` and `α` from Faith–Menal
Cor. 2.3 (see the module docstring). -/
structure R_56.Param where
  /-- The base field `F`. -/
  F : Type u
  [field : Field F]
  /-- The countable existentially closed skew field `D` over `F`. -/
  D : Type u
  [divisionRing : DivisionRing D]
  [algebra : Algebra F D]
  [countable : Countable D]
  existentiallyClosed : IsExistentiallyClosed F D
  /-- FM Cor. 2.3(i): an element `a ∈ D` transcendental over `F`. -/
  a : D
  transcendental : Transcendental F a
  /-- FM Cor. 2.3(ii): an `F`-algebra embedding `D ↪ C_D(a)`. -/
  α : D →ₐ[F] Subalgebra.centralizer F ({a} : Set D)

attribute [instance] R_56.Param.field R_56.Param.divisionRing R_56.Param.algebra
  R_56.Param.countable

/-- Vacuity guard: with `F = ℚ`, the countable e.c. skew field of
`DartLean.R_56.exists_ec_centralizer_embedding`. Cohn, *Skew Fields* Cor. 6.5.10 gives `α`
for every countable e.c. `D`. Here `D` is built together with `α`, using only HNN extensions
(Cohn Thm. 5.5.1). -/
instance R_56.Param.nonempty : Nonempty R_56.Param.{u} := by
  obtain ⟨D, _, _, _, a, hec, htr, ⟨α⟩⟩ :=
    R_56.exists_ec_centralizer_embedding (ULift.{u} ℚ)
  exact ⟨R_56.Param.mk (ULift.{u} ℚ) D hec a htr α⟩

namespace R_56

variable (prm : R_56.Param.{u})

/-- `S = D ⊗_F F(x)`. -/
abbrev S : Type u := prm.D ⊗[prm.F] RatFunc prm.F

/-- The centralizer `C_D(a)`. -/
abbrev C : Subalgebra prm.F prm.D := Subalgebra.centralizer prm.F {prm.a}

/-- The double centralizer `K = C_D(C_D(a))`, a commutative skew subfield containing `a`. -/
abbrev K : Subalgebra prm.F prm.D := Subalgebra.centralizer prm.F (C prm : Set prm.D)

theorem a_mem_C : prm.a ∈ C prm := by
  rw [Subalgebra.mem_centralizer_iff]
  intro g hg
  rw [Set.mem_singleton_iff.mp hg]

theorem a_mem_K : prm.a ∈ K prm := by
  rw [Subalgebra.mem_centralizer_iff]
  intro g hg
  have := (Subalgebra.mem_centralizer_iff _).mp hg prm.a rfl
  exact this.symm

theorem K_le_C : K prm ≤ C prm := fun z hz => by
  rw [Subalgebra.mem_centralizer_iff] at hz ⊢
  intro g hg
  rw [Set.mem_singleton_iff.mp hg]
  exact hz _ (a_mem_C prm)

theorem K_comm (x y : K prm) : (x : prm.D) * y = y * x :=
  (Subalgebra.mem_centralizer_iff _).mp y.property x (K_le_C prm x.property)

noncomputable instance instCommRingK : CommRing (K prm) :=
  { (inferInstance : Ring (K prm)) with
    mul_comm := fun x y => Subtype.ext (K_comm prm x y) }

theorem isUnit_K {z : K prm} (hz : (z : prm.D) ≠ 0) : IsUnit z := by
  have hmem : (z : prm.D)⁻¹ ∈ K prm := by
    rw [Subalgebra.mem_centralizer_iff]
    intro g hg
    have hc : Commute g (z : prm.D) := (Subalgebra.mem_centralizer_iff _).mp z.property g hg
    exact hc.inv_right₀
  exact ⟨⟨z, ⟨_, hmem⟩, Subtype.ext (mul_inv_cancel₀ hz), Subtype.ext (inv_mul_cancel₀ hz)⟩, rfl⟩

/-- `F[x] → K`, `x ↦ a`. -/
noncomputable def polyK : prm.F[X] →ₐ[prm.F] K prm := aeval ⟨prm.a, a_mem_K prm⟩

theorem coe_polyK (p : prm.F[X]) : (polyK prm p : prm.D) = aeval prm.a p := by
  change (K prm).val (aeval (⟨prm.a, a_mem_K prm⟩ : K prm) p) = _
  rw [← Polynomial.aeval_algHom_apply]
  rfl

theorem isUnit_polyK (y : nonZeroDivisors prm.F[X]) : IsUnit (polyK prm y) := by
  apply isUnit_K
  rw [coe_polyK]
  intro h
  exact nonZeroDivisors.coe_ne_zero y ((transcendental_iff.mp prm.transcendental) _ h)

/-- `β : F(x) → K ⊆ D`, `x ↦ a` (FM Cor. 2.3(ii)). -/
noncomputable def β : RatFunc prm.F →ₐ[prm.F] K prm :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors prm.F[X]) (f := polyK prm) (isUnit_polyK prm)

theorem β_algebraMap (p : prm.F[X]) :
    (β prm (algebraMap _ (RatFunc prm.F) p) : prm.D) = aeval prm.a p := by
  rw [β, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  exact coe_polyK prm p

theorem β_X : (β prm RatFunc.X : prm.D) = prm.a := by
  rw [← RatFunc.algebraMap_X, β_algebraMap, aeval_X]

/-- `γ = α ⊗ β : S → C_D(a)` (FM Cor. 2.3(ii), Cohn p. 392 (10)). -/
noncomputable def γC : S prm →ₐ[prm.F] C prm :=
  Algebra.TensorProduct.lift prm.α ((Subalgebra.inclusion (K_le_C prm)).comp (β prm))
    fun x y => Subtype.ext ((Subalgebra.mem_centralizer_iff _).mp (β prm y).property _ (prm.α x).property)

/-- `γ : S → D`. -/
noncomputable def γ : S prm →ₐ[prm.F] prm.D := (C prm).val.comp (γC prm)

theorem γ_tmul (d : prm.D) (p : RatFunc prm.F) :
    γ prm (d ⊗ₜ p) = (prm.α d : prm.D) * (β prm p : prm.D) := rfl

theorem γ_comm_β (s : S prm) (p : RatFunc prm.F) :
    γ prm s * (β prm p : prm.D) = (β prm p : prm.D) * γ prm s :=
  (Subalgebra.mem_centralizer_iff _).mp (β prm p).property _ (γC prm s).property

/-- Right multiplication, `d ↦ (w ↦ w d)`, as an algebra hom into `(End_F D)ᵐᵒᵖ`. -/
noncomputable def rightMul : prm.D →ₐ[prm.F] (Module.End prm.F prm.D)ᵐᵒᵖ where
  toFun d := op (LinearMap.mulRight prm.F d)
  map_one' := unop_injective (by ext; simp)
  map_mul' x y := unop_injective (by ext; simp [mul_assoc])
  map_zero' := unop_injective (by ext; simp)
  map_add' x y := unop_injective (by ext; simp [mul_add])
  commutes' r := unop_injective (by ext; simp [Algebra.smul_def, Algebra.commutes])

/-- `p ↦ (w ↦ p(a) w)`, as an algebra hom into `(End_F D)ᵐᵒᵖ`. -/
noncomputable def leftMulβ : RatFunc prm.F →ₐ[prm.F] (Module.End prm.F prm.D)ᵐᵒᵖ :=
  ((Algebra.lmul prm.F prm.D).comp ((K prm).val.comp (β prm))).toOpposite fun x y =>
    (Commute.all x y).map _

/-- The right action `ρ : S → (End_F D)ᵐᵒᵖ`, `d' ⊗ p ↦ (w ↦ p(a) w d')` (FM Cor. 2.3(i),
Cohn p. 392 (9)). -/
noncomputable def ρ : S prm →ₐ[prm.F] (Module.End prm.F prm.D)ᵐᵒᵖ :=
  Algebra.TensorProduct.lift (rightMul prm) (leftMulβ prm) fun x y =>
    unop_injective (by ext w; simp [rightMul, leftMulβ, AlgHom.toOpposite_apply, mul_assoc])

theorem ρ_tmul (d : prm.D) (p : RatFunc prm.F) :
    ρ prm (d ⊗ₜ p) = rightMul prm d * leftMulβ prm p := rfl

/-- The right action as a ring hom `Sᵐᵒᵖ → End_F D`. -/
noncomputable def actOp : (S prm)ᵐᵒᵖ →+* Module.End prm.F prm.D where
  toFun t := unop (ρ prm (unop t))
  map_one' := by simp
  map_mul' x y := by simp
  map_zero' := by simp
  map_add' x y := by simp

/-- Left `S`-module structure on `D`: `s • w = γ(s) w`. -/
noncomputable instance instModuleS : Module (S prm) prm.D :=
  Module.compHom prm.D (γ prm).toRingHom

/-- Right `S`-module structure on `D`: `op (d' ⊗ p) • w = p(a) w d'`. -/
noncomputable instance instModuleSop : Module (S prm)ᵐᵒᵖ prm.D :=
  Module.compHom prm.D (actOp prm)

theorem smul_def (s : S prm) (w : prm.D) : s • w = γ prm s * w := rfl

@[simp]
theorem tmul_smul (d : prm.D) (p : RatFunc prm.F) (w : prm.D) :
    (d ⊗ₜ p : S prm) • w = (prm.α d : prm.D) * (β prm p : prm.D) * w := rfl

theorem op_smul_def (t : (S prm)ᵐᵒᵖ) (w : prm.D) : t • w = unop (ρ prm (unop t)) w := rfl

@[simp]
theorem op_tmul_smul (d : prm.D) (p : RatFunc prm.F) (w : prm.D) :
    op (d ⊗ₜ p : S prm) • w = (β prm p : prm.D) * w * d := by
  rw [op_smul_def, unop_op, ρ_tmul]
  simp [rightMul, leftMulβ, AlgHom.toOpposite_apply, mul_assoc]

instance instSMulCommClass : SMulCommClass (S prm) (S prm)ᵐᵒᵖ prm.D where
  smul_comm s t w := by
    obtain ⟨t, rfl⟩ := MulOpposite.op_surjective t
    induction t using TensorProduct.inductionOn with
    | tmul d p =>
      rw [op_tmul_smul, op_tmul_smul, smul_def, smul_def, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        γ_comm_β]
    | add x y hx hy => rw [op_add, add_smul, add_smul, smul_add, hx, hy]

instance instNontrivialS : Nontrivial (S prm) := (γ prm).toRingHom.domain_nontrivial

end R_56

/-- DART's `RING_000056`: the trivial extension `T(S, D)` with `S = D ⊗_F F(x)`. -/
@[implicit_reducible]
def R_56 (prm : R_56.Param.{u}) : Type u := TrivSqZeroExt (R_56.S prm) prm.D

noncomputable instance (prm : R_56.Param.{u}) : Ring (R_56 prm) :=
  inferInstanceAs (Ring (TrivSqZeroExt (R_56.S prm) prm.D))

instance (prm : R_56.Param.{u}) : Nontrivial (R_56 prm) :=
  inferInstanceAs (Nontrivial (TrivSqZeroExt (R_56.S prm) prm.D))

attribute [dart_ring] R_56

end DartLean
