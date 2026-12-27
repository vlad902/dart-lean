module

public import DartLean.Slop.RingProperties.P_19.Def
public import TauCeti.Algebra.Algebra.Frobenius.Basic

@[expose] public section

namespace DartLean

universe u v

/-! # Frobenius algebras are quasi-Frobenius rings

A **Frobenius form** on a finite-dimensional algebra `A` over a field `k` is a `k`-linear
functional `λ : A → k` whose associated bilinear form `(a, b) ↦ λ (a * b)` is nondegenerate.

The point of this file is that self-injectivity of such an `A` — the hard half of DART's
`PROP_000019` (quasi-Frobenius) — has a short proof from Baer's criterion, with **no**
homological algebra, no `Hom_k(A, k)`-is-injective argument and no representation theory (here it
is `LinearMap.IsFrobeniusFunctional.moduleInjective_self`; the argument is:

> Let `I` be a left ideal and `f : I →ₗ[A] A`.  Then `λ ∘ f : I → k` is a `k`-linear
> functional on a subspace of the finite-dimensional `k`-space `A`, so it extends to some
> `g : A →ₗ[k] k`; nondegeneracy makes `a ↦ λ (· * a)` a linear injection `A → A*` between
> spaces of equal dimension, hence a bijection, so `g = λ (· * a)` for some `a ∈ A`.  For
> `x ∈ I` and *any* `b ∈ A` one has `b * x ∈ I`, so
> `λ (b * f x) = λ (f (b * x)) = g (b * x) = λ ((b * x) * a) = λ (b * (x * a))`,
> and nondegeneracy gives `f x = x * a`.  So `f` is right multiplication by `a`, which extends
> to all of `A`.)

`IsNoetherianRing A` is free (a finite module over a field), so `P_19` follows outright
(`P_19_of_frobeniusForm`).

The two families of examples used in this repository:

* **group algebras** `k[G]` of a finite group over a field, with `λ x = x.coeff 1` the
  coefficient of the identity (`MonoidAlgebra.frobeniusForm`, `P_19_monoidAlgebra`) — this is
  the classical "every group ring of a finite group over a field is a Frobenius algebra";
* any concrete finite-dimensional algebra for which a nondegenerate form is exhibited by hand
  (`RING_000050`, `RING_000170`).

The remaining conjunct of DART's `PROP_000018` — `soc(R) ≅ R ⧸ J(R)` — is *not* supplied here;
it is handled per-ring (commutative: `P18.P_18_of_P_19_of_commRing`; local: `P_18_of_isLocalRing`
below; explicit socle generator otherwise).
-/

namespace FrobeniusAlgebra

variable {k : Type v} {A : Type u} [Field k] [Ring A] [Algebra k A]

/-- The map `a ↦ λ (· * a)` from `A` to its `k`-linear dual. -/
noncomputable def toDual (lam : A →ₗ[k] k) : A →ₗ[k] Module.Dual k A :=
  (LinearMap.llcomp k A A k lam).comp (LinearMap.mul k A).flip

@[simp] theorem toDual_apply (lam : A →ₗ[k] k) (a b : A) : toDual lam a b = lam (b * a) := rfl

/-- Nondegeneracy of `(a, b) ↦ λ (a * b)` says exactly that `toDual λ` is injective. -/
theorem injective_toDual (lam : A →ₗ[k] k)
    (hnd : ∀ c : A, (∀ b : A, lam (b * c) = 0) → c = 0) :
    Function.Injective (toDual lam) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  exact hnd c fun b => by simpa using congrArg (fun g : Module.Dual k A => g b) hc

/-- In finite dimension, `toDual λ` is onto: every `k`-functional on `A` is `λ (· * a)`. -/
theorem surjective_toDual [Module.Finite k A] (lam : A →ₗ[k] k)
    (hnd : ∀ c : A, (∀ b : A, lam (b * c) = 0) → c = 0) :
    Function.Surjective (toDual lam) := by
  have : FiniteDimensional k A := ‹Module.Finite k A›
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
    (injective_toDual lam hnd)
  exact (Subspace.dual_finrank_eq (K := k) (V := A)).symm

/-- **A Frobenius algebra satisfies Baer's criterion**: a `k`-linear functional `λ` on a
finite-dimensional `k`-algebra `A` whose form `(a, b) ↦ λ (a * b)` is nondegenerate makes
every `A`-linear map out of a left ideal into `A` a right multiplication. -/
theorem baer_of_form [Module.Finite k A] (lam : A →ₗ[k] k)
    (hnd : ∀ c : A, (∀ b : A, lam (b * c) = 0) → c = 0) :
    Module.Baer A A := by
  have : FiniteDimensional k A := ‹Module.Finite k A›
  exact Module.Baer.of_injective (LinearMap.IsFrobeniusFunctional.of_right (φ := lam) fun b hb =>
    hnd b hb).moduleInjective_self

/-- A finite-dimensional algebra over a field is a Noetherian ring. -/
theorem isNoetherianRing_of_moduleFinite [Module.Finite k A] : IsNoetherianRing A :=
  IsNoetherianRing.of_finite k A

/-- **A Frobenius algebra is quasi-Frobenius** (`PROP_000019`). -/
theorem P_19_of_form [Module.Finite k A] (lam : A →ₗ[k] k)
    (hnd : ∀ c : A, (∀ b : A, lam (b * c) = 0) → c = 0) :
    P_19 A :=
  ⟨isNoetherianRing_of_moduleFinite (k := k), (baer_of_form lam hnd).injective⟩

end FrobeniusAlgebra

/-! ### Group algebras -/

namespace GroupAlgebraFrobenius

variable (k : Type v) (G : Type u) [Field k] [Group G]

/-- The Frobenius form of a group algebra: the coefficient of the identity element. -/
noncomputable def frobeniusForm : MonoidAlgebra k G →ₗ[k] k :=
  (FunLike.evalLinearMap k (G →₀ k) (1 : G)).comp (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

@[simp] theorem frobeniusForm_apply (x : MonoidAlgebra k G) :
    frobeniusForm k G x = x.coeff 1 := rfl

/-- **The group-algebra form is nondegenerate**: `λ (g⁻¹ · x) = x_g` reads off each coefficient
of `x` on the group basis, so `λ (A · x) = 0` forces `x = 0`. -/
theorem frobeniusForm_nondegenerate (c : MonoidAlgebra k G)
    (h : ∀ b : MonoidAlgebra k G, frobeniusForm k G (b * c) = 0) : c = 0 := by
  have hc : ∀ g : G, c.coeff g = 0 := by
    intro g
    have := h (MonoidAlgebra.single g⁻¹ 1)
    rw [frobeniusForm_apply, MonoidAlgebra.coeff_single_mul_apply] at this
    simpa using this
  exact MonoidAlgebra.coeffAddEquiv.injective (by ext g; simpa using hc g)

instance moduleFinite_of_finite [Finite G] : Module.Finite k (MonoidAlgebra k G) := by
  have : Finite G := ‹_›
  exact Module.Finite.of_basis (MonoidAlgebra.basis G k)

/-- **Every group algebra of a finite group over a field is quasi-Frobenius**, the ring-theoretic
half of DART's reason *"every group ring using a field and a finite group is Frobenius"*. -/
theorem P_19_monoidAlgebra [Finite G] : P_19 (MonoidAlgebra k G) :=
  FrobeniusAlgebra.P_19_of_form (k := k) (frobeniusForm k G) (frobeniusForm_nondegenerate k G)

end GroupAlgebraFrobenius

end DartLean
