module

public import DartLean.Slop.OreExtension.DifferentialPolynomial
public import DartLean.Slop.CommutativeAlgebra.DifferentiallyClosed
public import Mathlib.Algebra.MvPolynomial.Eval
public import DartLean.Attributes

@[expose] public section

/-! # DART `RING_000108`: Kolchin's simple V-domain

DaRT: *Let `k` be a universal differential field with derivation `D`, and let `R = k[y, D]` be the
differential polynomial ring.  (Underlying set and addition operation is the same as `k[y]`, and
`y·a = a·y + D(a)`.)*  DaRT's note: *has a unique simple right `R`-module (up to isomorphism)*.

DaRT's citation is `CITE_000236` = **J. H. Cozzens, *Homological properties of the ring of
differential polynomials*, Bull. Amer. Math. Soc. **76** (1970), no. 1, 75–79, Section 1**.  This is the
first of Cozzens' two examples of a principal right and left ideal domain, not a field, that is a
right V-ring — a ring conjectured to exist by Carl Faith.  (`RING_000109` is the other one, the
localized twisted polynomial ring `F̄₂[t; x ↦ x²]`, already formalized in
`DartLean/Slop/Rings/R_109/`.)

## The ring: no new machinery

`y·a = a·y + D(a)` is an Ore extension with **no twist** (`σ = id`), which is exactly
`DartLean.DiffPoly` from `DartLean/Slop/OreExtension/DifferentialPolynomial.lean` (written for `RING_000028`,
whose DaRT description imposes the same relation over a simple ring).  That file is reused
verbatim here.  Its twisted generalization `DartLean/Slop/OreExtension/OrePolynomial.lean`
(`OrePoly k σ δ`, written for `RING_000118`) would also specialize, but carrying a
`σ = RingHom.id` around buys nothing for this ring, so the `σ = id` construction is the one used.
Mathlib's `SkewPolynomial` is the opposite degenerate case `δ = 0` and cannot be used.

## The parameter: "universal differential field"

The *ring* is easy; the content of `RING_000108` is entirely in the hypothesis on `k`.  Cozzens
states the definition he uses in the same Section 1 that DaRT cites, verbatim:

> Let `k` be a field of characteristic `0` and `D` be a derivation of `k`.  A result due to Kolchin
> asserts the existence of a field `U ⊇ k` and a derivation `D` of `U` extending `D` such that the
> equation
>
>   `p(x, D(x), …, D⁽ⁿ⁾(x)) = 0`,  `n` arbitrary,
>
> has a solution `ξ ∈ U` for all `p(x̄) ∈ U[x₁, …, x_{n+1}] − U`.  Furthermore, every homogeneous
> linear differential equation in `D` over `U` has a nontrivial solution in `U`.  Such a field `U`
> is called a *universal extension* of `k` or a **universal differential field** (Kolchin).

`R_108.Param` below is that sentence and nothing more: a field of characteristic `0` with a
derivation, satisfying

* `Param.exists_root` — the first condition (every *nonconstant* differential polynomial equation
  of any order over `k` has a solution in `k`), and
* `Param.exists_ne_zero_linear_root` — the second condition (every homogeneous linear differential
  equation of order `≥ 1` over `k` has a **nonzero** solution in `k`).

The second is not a consequence of the first as stated — `ξ = 0` solves every homogeneous linear
equation — which is why Cozzens states both, and why both are fields of `Param`.

**Relation to Kolchin's own definition, and the one divergence.**  Kolchin (*Differential Algebra
and Algebraic Groups*, Academic Press, 1973, Ch. III) defines a *universal extension* of a
differential field `ℱ` model-theoretically: a differential extension `𝒰 ⊇ ℱ` such that for every
differential subfield `𝒢` with `ℱ ⊆ 𝒢 ⊆ 𝒰` finitely generated over `ℱ`, every differential field
extension of `𝒢` that is finitely generated over `𝒢` is `𝒢`-isomorphic to a differential subfield
of `𝒰`; "a universal differential field" is a universal extension of the prime differential field
`ℚ`.  That condition is *strictly stronger* than the two displayed above (it is differential
closedness **plus** a saturation requirement over finitely generated subfields), and it is what
Kolchin's existence theorem produces.  This file formalizes the two displayed conditions, i.e.
**Cozzens' Section 1 characterization — the exact wording DaRT cites — and not Kolchin's
model-theoretic definition**, because (a) it is what the cited source says, and (b) it is what the
V-domain argument in that paper actually consumes (Lemma 1.2 factors every `f ∈ k[y; D]` into
linear factors using precisely these two facts).  Anything proved from `R_108.Param` therefore
holds for *every* Kolchin-universal `k`, since Kolchin universality implies both conditions; the
converse implication is not claimed and is false in general.

**`Param.nonempty` is proved** (`DartLean/Slop/CommutativeAlgebra/DifferentiallyClosed.lean`): no Ritt–Raudenbush
theory is needed for Cozzens' two conditions.  A tower `ℚ = K₀ ⊆ K₁ ⊆ ⋯` in which `K_{i+1}` solves
every equation over `K_i` (generic variables, then an algebraic closure, with the derivation
extended along the formally smooth extension) has a union satisfying both.  `R_108` is still an
explicit function of an arbitrary `prm : R_108.Param`, so every fact proved about `R_108 prm` is a
fact about *every* ring meeting DaRT's description.

**Scope.**  This part is the definition only: the ring structure, the constants `R_108.C`, the
variable `R_108.X`, and the defining relation `R_108.X_mul_C`.  That `R_108` is a simple principal
left and right ideal domain and a (left and right) PCI ring — Cozzens' Theorem 1.4 — is proved in
`Properties.lean` (`P_65_left_R_108`, `P_65_right_R_108`, `P_147_left_R_108`, `P_147_right_R_108`).
-/

namespace DartLean

universe u

/-- DaRT's free parameter for `RING_000108`: a **universal differential field** `(k, D)`, in the
sense spelled out in Section 1 of DaRT's own citation (Cozzens, Bull. AMS **76** (1970), 75–79). -/
structure R_108.Param where
  /-- DaRT: *let `k` be a universal differential field…* -/
  k : Type u
  [field : Field k]
  /-- Cozzens: *let `k` be a field of characteristic `0`…* -/
  [charZero : CharZero k]
  /-- DaRT: *…with derivation `D`*.  `RingDerivation` is this repo's unbundled notion of a
  derivation of a ring into itself (`DartLean/Slop/OreExtension/DifferentialPolynomial.lean`); it is what
  `DiffPoly` consumes. -/
  D : RingDerivation k
  /-- Universality, part 1 (Cozzens §1): *the equation `p(x, D(x), …, D⁽ⁿ⁾(x)) = 0`, `n` arbitrary,
  has a solution `ξ ∈ k` for all `p ∈ k[x₁, …, x_{n+1}] − k`*, i.e. for every `p` in `n + 1`
  commuting indeterminates over `k` that is not a constant.  The variable `xᵢ₊₁` is evaluated at
  `D⁽ⁱ⁾(ξ)`. -/
  exists_root : ∀ (n : ℕ) (p : MvPolynomial (Fin (n + 1)) k), (∀ c : k, p ≠ MvPolynomial.C c) →
    ∃ ξ : k, MvPolynomial.eval (fun i : Fin (n + 1) => (⇑D)^[(i : ℕ)] ξ) p = 0
  /-- Universality, part 2 (Cozzens §1): *every homogeneous linear differential equation in `D`
  over `k` has a nontrivial solution in `k`*.  An equation `∑_{i ≤ n} aᵢ·D⁽ⁱ⁾(x) = 0` is of order
  `n` when `aₙ ≠ 0`, and "nontrivial solution" means a solution `ξ ≠ 0`; the hypothesis `0 < n` is
  forced, since for `n = 0` the equation `a₀·x = 0` with `a₀ ≠ 0` has only `x = 0`. -/
  exists_ne_zero_linear_root : ∀ (n : ℕ) (a : ℕ → k), 0 < n → a n ≠ 0 →
    ∃ ξ : k, ξ ≠ 0 ∧ ∑ i ∈ Finset.range (n + 1), a i * (⇑D)^[i] ξ = 0

attribute [instance] R_108.Param.field R_108.Param.charZero

/-- **A universal differential field exists** (Kolchin's theorem, in Cozzens' formulation).

The witness is `DartLean.DiffClosed.Lim` (`DartLean/Slop/CommutativeAlgebra/DifferentiallyClosed.lean`): the union of
a tower `ℚ = K₀ ⊆ K₁ ⊆ ⋯` of differential fields, where `K_{i+1}` solves every differential
polynomial equation over `K_i` at once.  `K_{i+1}` is the algebraic closure of
`K_i(generic variables)`: for each equation `p(x₀, …, xₘ)` of positive degree in `xₘ`, adjoin
independent indeterminates for `x₀, …, x_{m-1}`, take a root `θ` of `p` in `xₘ`, and extend the
derivation (`x_i ↦ x_{i+1}`, `x_{m-1} ↦ θ`) along the formally smooth extension
`K_i[vars] → Frac(K_i[vars])^alg`.  A nonconstant equation over the union has its coefficients
in some `K_i`, so it is solved in `K_{i+1}`; the generic solution of a linear equation of positive
order is an indeterminate, hence nonzero. -/
instance R_108.Param.nonempty : Nonempty R_108.Param.{u} :=
  ⟨{ k := DiffClosed.Lim.{u}
     D := ⟨DiffClosed.limD, fun a b ↦ map_add _ a b, fun a b ↦ by
       rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring⟩
     exists_root := DiffClosed.lim_exists_root
     exists_ne_zero_linear_root := DiffClosed.lim_exists_ne_zero_linear_root }⟩

/-- **DaRT's `RING_000108`**, Kolchin's simple V-domain: the differential polynomial ring
`k[y, D]` of a universal differential field `k` with derivation `D`. -/
@[implicit_reducible]
noncomputable def R_108 (prm : R_108.Param.{u}) : Type u := DiffPoly prm.D

noncomputable instance (prm : R_108.Param.{u}) : Ring (R_108 prm) :=
  inferInstanceAs (Ring (DiffPoly prm.D))

instance (prm : R_108.Param.{u}) : Nontrivial (R_108 prm) :=
  inferInstanceAs (Nontrivial (DiffPoly prm.D))

namespace R_108

/-- The coefficient field `k` inside `R = k[y, D]`. -/
noncomputable abbrev C (prm : Param.{u}) : prm.k →+* R_108 prm := DiffPoly.C prm.D

/-- The variable `y` of `R = k[y, D]`. -/
noncomputable abbrev X (prm : Param.{u}) : R_108 prm := DiffPoly.X prm.D

/-- **DaRT's defining relation**: `y·a = a·y + D(a)`. -/
theorem X_mul_C (prm : Param.{u}) (a : prm.k) :
    X prm * C prm a = C prm a * X prm + C prm (prm.D a) :=
  DiffPoly.X_mul_C prm.D a

/-- `k` embeds in `k[y, D]`. -/
theorem C_injective (prm : Param.{u}) : Function.Injective (C prm) := DiffPoly.C_injective prm.D

/-- DaRT: *the underlying set and addition operation is the same as `k[y]`* — `R` is the free left
`k`-module on the powers of `y`. -/
theorem monomial_eq (prm : Param.{u}) (n : ℕ) (a : prm.k) :
    DiffPoly.monomial prm.D n a = C prm a * X prm ^ n :=
  DiffPoly.monomial_eq prm.D n a

end R_108

attribute [dart_ring] R_108

/-! ## The derivation of a `RING_000108` parameter is nonzero

The second universality axiom (`Param.exists_ne_zero_linear_root`) applied to the order-one
homogeneous linear equation `D(x) + x = 0` has a solution `ξ ≠ 0`, and then `D(ξ) = -ξ ≠ 0`. -/

namespace R_108

/-- The derivation of a universal differential field is nonzero somewhere. -/
theorem Param.exists_D_ne_zero (prm : Param.{u}) : ∃ ξ : prm.k, prm.D ξ ≠ 0 := by
  obtain ⟨ξ, hξ, hsum⟩ := prm.exists_ne_zero_linear_root 1 (fun _ => 1) one_pos one_ne_zero
  refine ⟨ξ, fun h => hξ ?_⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_mul,
    Function.iterate_zero_apply, Function.iterate_one, h, add_zero] at hsum
  exact hsum

end R_108

end DartLean
