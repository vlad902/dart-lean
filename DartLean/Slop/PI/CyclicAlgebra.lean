module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Cyclic algebras of degree 3

This file builds the **degree-3 cyclic algebra** `(K/F, σ, u)` as a concrete ring and proves the
one criterion that decides whether it is a division ring:

> `(K/F, σ, u)` is a division ring as soon as `u` is not of the form `μ · σ μ · σ² μ`
> (i.e. `u ∉ N_{K/F}(Kˣ)` when `σ` generates `Gal(K/F)`).

## The construction

`Cyclic3 K σ u` is `K ⊕ K x ⊕ K x²` (carrier `Fin 3 → K`) with the relations `x · c = σ c · x`
and `x³ = u`.  Concretely, writing `a = a₀ + a₁ x + a₂ x²`,

```
(a * b)₀ = a₀ b₀ + u a₁ σ(b₂) + u a₂ σ²(b₁)
(a * b)₁ = a₀ b₁ +   a₁ σ(b₀) + u a₂ σ²(b₂)
(a * b)₂ = a₀ b₂ +   a₁ σ(b₁) +   a₂ σ²(b₀)
```

The only hypotheses used are `σ³ = id` and `σ u = u` (class `IsCyclic3`).  In particular the
construction never mentions the base field `F = K^σ`, and it does not need `σ` to be a *generator*
of anything — that only matters for interpreting `μ · σ μ · σ² μ` as the field norm.

## The division-ring criterion

The proof of `Cyclic3.isUnit_of_ne_zero` is elementary and avoids Brauer groups, local
invariants, Wedderburn's theorem and even simplicity of the algebra:

* `Cyclic3 K σ u` is a **left** `K`-vector space of dimension `3` with the *untwisted* coordinate
  action `c • a = (c a₀, c a₁, c a₂)`, and `(c • y) * a = c • (y * a)`.
* Hence `R_a : y ↦ y * a` is `K`-linear, and `finrank (ker R_a) + finrank (range R_a) = 3`.
* If `a ≠ 0` is not a unit then `ker R_a ≠ ⊥` (else `R_a` is injective hence surjective, and a
  left inverse in a finite-dimensional algebra is a two-sided inverse) and `range R_a ≠ ⊥`
  (it contains `a`).  Two positive numbers summing to `3`: **one of them is `1`**.  This is the
  step that is special to degree `3` (a general prime degree `p` would need Wedderburn here).
* Both `ker R_a` and `range R_a` are left ideals, so we obtain a **one-dimensional left ideal**
  `K ∙ z`.  Then `x * z = μ • z` for some `μ ∈ K`, and iterating,
  `u • z = x³ * z = (σ²μ · σμ · μ) • z`, so `u = μ · σμ · σ²μ`.

## What is *not* here (for a follow-up, e.g. `RING_000140`)

Proved here: the ring structure; the coordinate lemmas for the left `K`-basis `1, x, x²`
(`coeff_mul_*`) and `finrank K (Cyclic3 K σ u) = 3`; the embedding `ι : K →+* (K/F,σ,u)` and the
relations `ι c * a = c • a`, `x * ι c = ι (σ c) * x`, `x³ = ι u`, `IsUnit x` (so DART's form
`x c x⁻¹ = σ c` holds literally); the centre (`mem_center_iff`, `mem_center_iff'`); and the
division criterion above (one direction only).  `finrank F = 9` over the fixed field is *not*
proved here in general — see `DartLean/Slop/Rings/R_156/Def.lean` (`finrank_R_156`) for the
instance-level version, which is three lines once `finrank F K = 3` is known.

Not proved here, and needed for the `PROP_000162`/`PROP_000163` (anti-automorphism / involution)
questions of `RING_000140` and `RING_000156`:

* the converse `u ∈ N ⟹ (K/F,σ,u) ≅ M₃(F)` (splitting),
* the opposite-algebra rule `(K/F,σ,u)ᵒᵖ ≅ (K/F,σ⁻¹,u)` and the relabelling
  `(K/F,σ,u) ≅ (K/F,σ²,u²)`,
* the tensor rule `(K/F,σ,u) ⊗_F (K/F,σ,v) ~ (K/F,σ,uv)`,
* Skolem–Noether, and hence the isomorphism criterion
  `(K/F,σ,u) ≅ (K/F,σ,v) ↔ u/v ∈ N`.
-/

namespace DartLean

variable {K : Type*} [Field K]

/-- `σ ∘ σ ∘ σ = id`.  Kept separate from `IsCyclic3` so that `σ_cube` is usable as a `simp`
lemma: its statement mentions only `σ`, so `simp` can determine every implicit argument by
matching. -/
class IsCubeId (σ : K →+* K) : Prop where
  /-- `σ` has order dividing `3`. -/
  σ_cube : ∀ a : K, σ (σ (σ a)) = a

/-- The structural hypotheses making `Cyclic3 K σ u` an associative ring: `σ` has order dividing
`3` and fixes `u`.  (For a genuine cyclic algebra `σ` generates `Gal(K/F)`, of order `3`, and
`u ∈ Fˣ`; both are then automatic.) -/
class IsCyclic3 (K : Type*) [Field K] (σ : K →+* K) (u : K) : Prop extends IsCubeId σ where
  /-- `u` lies in the fixed field of `σ`. -/
  σ_u : σ u = u

/-- The cyclic algebra `(K/F, σ, u) = K ⊕ K x ⊕ K x²` of degree `3`, with `x c = σ(c) x` and
`x³ = u`.  Carried by `Fin 3 → K`; see `Cyclic3.coeff`. -/
def Cyclic3 (K : Type*) [Field K] (_σ : K →+* K) (_u : K) : Type _ := Fin 3 → K

namespace Cyclic3

variable {σ : K →+* K} {u : K}

/-- The coordinates of an element of `Cyclic3 K σ u` in the left `K`-basis `1, x, x²`. -/
def coeff (a : Cyclic3 K σ u) : Fin 3 → K := a

/-- Build an element of `Cyclic3 K σ u` from its coordinates in the basis `1, x, x²`. -/
def mk (f : Fin 3 → K) : Cyclic3 K σ u := f

@[simp] theorem coeff_mk (f : Fin 3 → K) : (mk f : Cyclic3 K σ u).coeff = f := rfl

@[simp] theorem mk_coeff (a : Cyclic3 K σ u) : mk a.coeff = a := rfl

@[ext] theorem ext {a b : Cyclic3 K σ u} (h : ∀ i, a.coeff i = b.coeff i) : a = b := funext h

instance instAddCommGroup : AddCommGroup (Cyclic3 K σ u) :=
  inferInstanceAs (AddCommGroup (Fin 3 → K))
instance : Module K (Cyclic3 K σ u) := inferInstanceAs (Module K (Fin 3 → K))
instance : Nontrivial (Cyclic3 K σ u) := inferInstanceAs (Nontrivial (Fin 3 → K))
instance : Module.Finite K (Cyclic3 K σ u) := inferInstanceAs (Module.Finite K (Fin 3 → K))
instance : Module.Free K (Cyclic3 K σ u) := inferInstanceAs (Module.Free K (Fin 3 → K))
instance : NoZeroSMulDivisors K (Cyclic3 K σ u) :=
  inferInstanceAs (NoZeroSMulDivisors K (Fin 3 → K))

@[simp] theorem coeff_add (a b : Cyclic3 K σ u) (i) :
    (a + b).coeff i = a.coeff i + b.coeff i := rfl

@[simp] theorem coeff_zero (i) : (0 : Cyclic3 K σ u).coeff i = 0 := rfl

@[simp] theorem coeff_neg (a : Cyclic3 K σ u) (i) : (-a).coeff i = -a.coeff i := rfl

@[simp] theorem coeff_smul (c : K) (a : Cyclic3 K σ u) (i) :
    (c • a).coeff i = c * a.coeff i := rfl

instance : Mul (Cyclic3 K σ u) where
  mul a b := mk ![
    a.coeff 0 * b.coeff 0 + u * (a.coeff 1 * σ (b.coeff 2))
      + u * (a.coeff 2 * σ (σ (b.coeff 1))),
    a.coeff 0 * b.coeff 1 + a.coeff 1 * σ (b.coeff 0)
      + u * (a.coeff 2 * σ (σ (b.coeff 2))),
    a.coeff 0 * b.coeff 2 + a.coeff 1 * σ (b.coeff 1)
      + a.coeff 2 * σ (σ (b.coeff 0))]

@[simp] theorem coeff_mul_zero (a b : Cyclic3 K σ u) :
    (a * b).coeff 0 = a.coeff 0 * b.coeff 0 + u * (a.coeff 1 * σ (b.coeff 2))
      + u * (a.coeff 2 * σ (σ (b.coeff 1))) := rfl

@[simp] theorem coeff_mul_one (a b : Cyclic3 K σ u) :
    (a * b).coeff 1 = a.coeff 0 * b.coeff 1 + a.coeff 1 * σ (b.coeff 0)
      + u * (a.coeff 2 * σ (σ (b.coeff 2))) := rfl

@[simp] theorem coeff_mul_two (a b : Cyclic3 K σ u) :
    (a * b).coeff 2 = a.coeff 0 * b.coeff 2 + a.coeff 1 * σ (b.coeff 1)
      + a.coeff 2 * σ (σ (b.coeff 0)) := rfl

instance : One (Cyclic3 K σ u) where
  one := mk ![1, 0, 0]

@[simp] theorem coeff_one_zero : (1 : Cyclic3 K σ u).coeff 0 = 1 := rfl
@[simp] theorem coeff_one_one : (1 : Cyclic3 K σ u).coeff 1 = 0 := rfl
@[simp] theorem coeff_one_two : (1 : Cyclic3 K σ u).coeff 2 = 0 := rfl

variable [IsCyclic3 K σ u]

attribute [local simp] IsCubeId.σ_cube IsCyclic3.σ_u

instance : Ring (Cyclic3 K σ u) :=
  { instAddCommGroup with
    mul_assoc := fun a b c => by ext i; fin_cases i <;> simp <;> ring
    one_mul := fun a => by ext i; fin_cases i <;> simp
    mul_one := fun a => by ext i; fin_cases i <;> simp
    left_distrib := fun a b c => by ext i; fin_cases i <;> simp <;> ring
    right_distrib := fun a b c => by ext i; fin_cases i <;> simp <;> ring
    zero_mul := fun a => by ext i; fin_cases i <;> simp
    mul_zero := fun a => by ext i; fin_cases i <;> simp }

/-- The underlying function of the embedding `K ↪ (K/F, σ, u)`. -/
def ιFun (c : K) : Cyclic3 K σ u := mk ![c, 0, 0]

omit [IsCyclic3 K σ u] in
omit [IsCyclic3 K σ u] in
@[simp] theorem coeff_ιFun_zero (c : K) : (ιFun c : Cyclic3 K σ u).coeff 0 = c := rfl
omit [IsCyclic3 K σ u] in
@[simp] theorem coeff_ιFun_one (c : K) : (ιFun c : Cyclic3 K σ u).coeff 1 = 0 := rfl
omit [IsCyclic3 K σ u] in
@[simp] theorem coeff_ιFun_two (c : K) : (ιFun c : Cyclic3 K σ u).coeff 2 = 0 := rfl

/-- The copy of `K` inside `(K/F, σ, u)`. -/
def ι : K →+* Cyclic3 K σ u where
  toFun := ιFun
  map_one' := by ext i; fin_cases i <;> simp [ιFun]
  map_mul' a b := by ext i; fin_cases i <;> simp
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' a b := by ext i; fin_cases i <;> simp

@[simp] theorem ι_apply (c : K) : (ι c : Cyclic3 K σ u) = ιFun c := rfl

theorem coeff_ι_zero (c : K) : (ι c : Cyclic3 K σ u).coeff 0 = c := rfl
theorem coeff_ι_one (c : K) : (ι c : Cyclic3 K σ u).coeff 1 = 0 := rfl
theorem coeff_ι_two (c : K) : (ι c : Cyclic3 K σ u).coeff 2 = 0 := rfl

theorem ι_injective : Function.Injective (ι : K → Cyclic3 K σ u) := fun a b h => by
  simpa using congrArg (fun z : Cyclic3 K σ u => z.coeff 0) h

/-- The distinguished element `x` with `x c = σ(c) x` and `x³ = u`. -/
def x : Cyclic3 K σ u := mk ![0, 1, 0]

omit [IsCyclic3 K σ u] in
omit [IsCyclic3 K σ u] in
@[simp] theorem coeff_x_zero : (x : Cyclic3 K σ u).coeff 0 = 0 := rfl
omit [IsCyclic3 K σ u] in
@[simp] theorem coeff_x_one : (x : Cyclic3 K σ u).coeff 1 = 1 := rfl
omit [IsCyclic3 K σ u] in
@[simp] theorem coeff_x_two : (x : Cyclic3 K σ u).coeff 2 = 0 := rfl

/-- Left multiplication by `ι c` is the `K`-scalar action: this is what makes the coordinates the
*left* `K`-vector space structure. -/
@[simp] theorem ι_mul (c : K) (a : Cyclic3 K σ u) : ι c * a = c • a := by
  ext i; fin_cases i <;> simp

theorem smul_mul_assoc' (c : K) (a b : Cyclic3 K σ u) : (c • a) * b = c • (a * b) := by
  rw [← ι_mul, ← ι_mul, mul_assoc]

instance : IsScalarTower K (Cyclic3 K σ u) (Cyclic3 K σ u) where
  smul_assoc c a b := smul_mul_assoc' c a b

/-- The twisting relation `x · c = σ(c) · x`. -/
theorem x_mul_ι (c : K) : (x : Cyclic3 K σ u) * ι c = ι (σ c) * x := by
  ext i; fin_cases i <;> simp

theorem x_mul_smul (c : K) (a : Cyclic3 K σ u) : x * (c • a) = σ c • (x * a) := by
  rw [← ι_mul, ← ι_mul, ← mul_assoc, x_mul_ι, mul_assoc]

/-- `x³ = u`. -/
theorem x_cube : (x : Cyclic3 K σ u) * x * x = ι u := by
  ext i; fin_cases i <;> simp

@[simp] theorem smul_ι (c d : K) : c • (ι d : Cyclic3 K σ u) = ι (c * d) := by
  ext i; fin_cases i <;> simp

/-- `x` is a unit, with `x⁻¹ = u⁻¹ x²`.  Together with `x_mul_ι` this gives DART's own form of the
defining relation, `x c x⁻¹ = σ c`. -/
theorem isUnit_x (hu : u ≠ 0) : IsUnit (x : Cyclic3 K σ u) := by
  have hσu : σ u⁻¹ = u⁻¹ := by rw [map_inv₀, IsCyclic3.σ_u]
  refine ⟨⟨x, (u⁻¹ : K) • (x * x), ?_, ?_⟩, rfl⟩
  · rw [x_mul_smul, hσu, ← mul_assoc, x_cube, smul_ι, inv_mul_cancel₀ hu, map_one]
  · rw [smul_mul_assoc', x_cube, smul_ι, inv_mul_cancel₀ hu, map_one]

@[simp] theorem finrank_eq_three : Module.finrank K (Cyclic3 K σ u) = 3 := by
  change Module.finrank K (Fin 3 → K) = 3
  simp

/-! ### The centre, and non-commutativity -/

/-- `x` and `ι c` commute iff `σ c = c`. -/
theorem x_mul_ι_comm_iff (c : K) :
    (x : Cyclic3 K σ u) * ι c = ι c * x ↔ σ c = c := by
  constructor
  · intro h
    simpa using congrArg (fun z : Cyclic3 K σ u => z.coeff 1) h
  · intro h; rw [x_mul_ι, h]

/-- If `σ ≠ id` then `(K/F, σ, u)` is not commutative. -/
theorem not_commutative (h : ∃ c : K, σ c ≠ c) :
    ¬ ∀ a b : Cyclic3 K σ u, a * b = b * a := by
  obtain ⟨c, hc⟩ := h
  intro hcomm
  exact hc ((x_mul_ι_comm_iff (σ := σ) (u := u) c).mp (hcomm x (ι c)))

/-- **The centre.**  If `σ` and `σ²` both move some element of `K` (which holds as soon as `σ`
has order exactly `3`), the centre of `(K/F, σ, u)` is the fixed field `K^σ ⊆ K`. -/
theorem mem_center_iff (hσ : ∃ c : K, σ c ≠ c) (hσ2 : ∃ c : K, σ (σ c) ≠ c)
    (a : Cyclic3 K σ u) :
    a ∈ Set.center (Cyclic3 K σ u) ↔
      a.coeff 1 = 0 ∧ a.coeff 2 = 0 ∧ σ (a.coeff 0) = a.coeff 0 := by
  rw [Semigroup.mem_center_iff]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := hσ
    obtain ⟨d, hd⟩ := hσ2
    have h1 : a.coeff 1 = 0 := by
      have := congrArg (fun z : Cyclic3 K σ u => z.coeff 1) (h (ι c))
      simp only [coeff_mul_one, coeff_ι_zero, coeff_ι_one, coeff_ι_two, map_zero,
        mul_zero, zero_mul, add_zero, zero_add] at this
      have hfac : a.coeff 1 * (c - σ c) = 0 := by linear_combination this
      rcases mul_eq_zero.mp hfac with h' | h'
      · exact h'
      · exact absurd (sub_eq_zero.mp h').symm hc
    have h2 : a.coeff 2 = 0 := by
      have := congrArg (fun z : Cyclic3 K σ u => z.coeff 2) (h (ι d))
      simp only [coeff_mul_two, coeff_ι_zero, coeff_ι_one, coeff_ι_two, map_zero,
        mul_zero, zero_mul, add_zero, zero_add] at this
      have hfac : a.coeff 2 * (d - σ (σ d)) = 0 := by linear_combination this
      rcases mul_eq_zero.mp hfac with h' | h'
      · exact h'
      · exact absurd (sub_eq_zero.mp h').symm hd
    refine ⟨h1, h2, ?_⟩
    have := congrArg (fun z : Cyclic3 K σ u => z.coeff 1) (h x)
    simp only [coeff_mul_one, coeff_x_zero, coeff_x_one, coeff_x_two, h1, h2, map_zero,
      mul_zero, mul_one, one_mul, add_zero, zero_add] at this
    exact this
  · rintro ⟨h1, h2, h0⟩ g
    ext i; fin_cases i <;> simp [h1, h2, h0] <;> ring

/-- **The centraliser of `K` is `K`.**  A single `c ∈ K` moved by both `σ` and `σ²` already
pins an element down: anything commuting with `ι c` lies in `ι K`.  (For `σ` of order exactly
`3` every `c ∉ K^σ` qualifies.)  This is the double-centraliser theorem for the maximal subfield
`K ⊆ (K/F, σ, u)`, but proved by hand from the coordinates rather than from any general
central-simple-algebra theory. -/
theorem eq_ι_of_commute {c : K} (hc : σ c ≠ c) (hc2 : σ (σ c) ≠ c) {a : Cyclic3 K σ u}
    (h : a * ι c = ι c * a) : a = ι (a.coeff 0) := by
  have h1 : a.coeff 1 = 0 := by
    have := congrArg (fun z : Cyclic3 K σ u => z.coeff 1) h
    simp only [coeff_mul_one, coeff_ι_zero, coeff_ι_one, coeff_ι_two, map_zero,
      mul_zero, zero_mul, add_zero, zero_add] at this
    have hfac : a.coeff 1 * (σ c - c) = 0 := by linear_combination this
    rcases mul_eq_zero.mp hfac with h' | h'
    · exact h'
    · exact absurd (sub_eq_zero.mp h') hc
  have h2 : a.coeff 2 = 0 := by
    have := congrArg (fun z : Cyclic3 K σ u => z.coeff 2) h
    simp only [coeff_mul_two, coeff_ι_zero, coeff_ι_one, coeff_ι_two, map_zero,
      mul_zero, zero_mul, add_zero, zero_add] at this
    have hfac : a.coeff 2 * (σ (σ c) - c) = 0 := by linear_combination this
    rcases mul_eq_zero.mp hfac with h' | h'
    · exact h'
    · exact absurd (sub_eq_zero.mp h') hc2
  ext i; fin_cases i <;> simp [h1, h2]

/-- Under the same hypotheses, an element of the centre is `ι c` for a `σ`-fixed `c`. -/
theorem mem_center_iff' (hσ : ∃ c : K, σ c ≠ c) (hσ2 : ∃ c : K, σ (σ c) ≠ c)
    (a : Cyclic3 K σ u) :
    a ∈ Set.center (Cyclic3 K σ u) ↔ ∃ c : K, σ c = c ∧ a = ι c := by
  rw [mem_center_iff hσ hσ2]
  constructor
  · rintro ⟨h1, h2, h0⟩
    exact ⟨a.coeff 0, h0, by ext i; fin_cases i <;> simp [h1, h2]⟩
  · rintro ⟨c, hc, rfl⟩
    simp [hc]

/-! ### The division-ring criterion -/

/-- Right multiplication by `a`, as a `K`-linear endomorphism. -/
def rmul (a : Cyclic3 K σ u) : Cyclic3 K σ u →ₗ[K] Cyclic3 K σ u where
  toFun y := y * a
  map_add' y z := add_mul y z a
  map_smul' c y := smul_mul_assoc' c y a

@[simp] theorem rmul_apply (a y : Cyclic3 K σ u) : rmul a y = y * a := rfl

/-- In a finite-dimensional algebra a left inverse is a two-sided inverse: if `y ↦ y * a` is
surjective then `a` is a unit. -/
theorem isUnit_of_rmul_surjective {a : Cyclic3 K σ u} (h : Function.Surjective (rmul a)) :
    IsUnit a := by
  obtain ⟨b, hb⟩ := h 1
  simp only [rmul_apply] at hb
  -- `rmul a ∘ rmul b = id`, so `rmul b` is injective, hence bijective.
  have hcomp : ∀ y : Cyclic3 K σ u, rmul a (rmul b y) = y := by
    intro y; simp only [rmul_apply]; rw [mul_assoc, hb, mul_one]
  have hbinj : Function.Injective (rmul b) := fun y z hyz => by
    have := congrArg (rmul a) hyz
    rwa [hcomp, hcomp] at this
  have hbsurj : Function.Surjective (rmul b) :=
    LinearMap.surjective_of_injective hbinj
  obtain ⟨c, hc⟩ := hbsurj 1
  simp only [rmul_apply] at hc
  -- `c * b = 1` and `b * a = 1` force `c = a`.
  have hca : c = a := by
    calc c = c * (b * a) := by rw [hb, mul_one]
    _ = (c * b) * a := (mul_assoc _ _ _).symm
    _ = a := by rw [hc, one_mul]
  exact ⟨⟨a, b, by rw [← hca]; exact hc, hb⟩, rfl⟩

/-- **The key step.**  A one-dimensional left ideal of `(K/F, σ, u)` exhibits `u` as a norm. -/
theorem exists_norm_eq_of_finrank_eq_one {L : Submodule K (Cyclic3 K σ u)}
    (hL : Module.finrank K L = 1) (hLx : ∀ y ∈ L, (x : Cyclic3 K σ u) * y ∈ L) :
    ∃ μ : K, μ * σ μ * σ (σ μ) = u := by
  obtain ⟨z, hz0, hz⟩ := _root_.finrank_eq_one_iff'.mp hL
  obtain ⟨μ, hμ⟩ := hz ⟨x * (z : Cyclic3 K σ u), hLx z z.property⟩
  have hzne : (z : Cyclic3 K σ u) ≠ 0 := fun h => hz0 (Subtype.ext h)
  have hxz : x * (z : Cyclic3 K σ u) = μ • (z : Cyclic3 K σ u) := by
    exact congrArg Subtype.val hμ.symm
  have h2 : x * (x * (z : Cyclic3 K σ u)) = (σ μ * μ) • (z : Cyclic3 K σ u) := by
    rw [hxz, x_mul_smul, hxz, smul_smul]
  have h3 : x * (x * (x * (z : Cyclic3 K σ u)))
      = (σ (σ μ) * (σ μ * μ)) • (z : Cyclic3 K σ u) := by
    rw [h2, x_mul_smul, hxz, smul_smul, map_mul, mul_assoc]
  have hu : x * (x * (x * (z : Cyclic3 K σ u))) = u • (z : Cyclic3 K σ u) := by
    rw [← mul_assoc, ← mul_assoc, x_cube, ι_mul]
  refine ⟨μ, ?_⟩
  have : (σ (σ μ) * (σ μ * μ)) • (z : Cyclic3 K σ u) = u • (z : Cyclic3 K σ u) := by
    rw [← h3, hu]
  have := sub_eq_zero.mpr this
  rw [← sub_smul] at this
  rcases smul_eq_zero.mp this with h | h
  · have := sub_eq_zero.mp h; rw [← this]; ring
  · exact absurd h hzne

/-- **The division-ring criterion for degree-3 cyclic algebras.**  If `u` is not a norm from `K`
then every nonzero element of `(K/F, σ, u)` is a unit. -/
theorem isUnit_of_ne_zero (hnorm : ∀ μ : K, μ * σ μ * σ (σ μ) ≠ u)
    (a : Cyclic3 K σ u) (ha : a ≠ 0) : IsUnit a := by
  by_contra hunit
  -- `ker (rmul a) ≠ ⊥`
  have hker : LinearMap.ker (rmul a) ≠ ⊥ := by
    intro h
    exact hunit (isUnit_of_rmul_surjective
      (LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp h)))
  have hrange : LinearMap.range (rmul a) ≠ ⊥ := by
    intro h
    refine ha ?_
    have : a ∈ LinearMap.range (rmul a) := ⟨1, by simp⟩
    rw [h] at this
    simpa using this
  have hsum : Module.finrank K (LinearMap.range (rmul a))
      + Module.finrank K (LinearMap.ker (rmul a)) = 3 := by
    rw [LinearMap.finrank_range_add_finrank_ker]
    exact finrank_eq_three
  have hkpos : 0 < Module.finrank K (LinearMap.ker (rmul a)) :=
    Nat.pos_of_ne_zero fun h => hker (Submodule.finrank_eq_zero.mp h)
  have hrpos : 0 < Module.finrank K (LinearMap.range (rmul a)) :=
    Nat.pos_of_ne_zero fun h => hrange (Submodule.finrank_eq_zero.mp h)
  -- one of the two is `1`
  have hone : Module.finrank K (LinearMap.ker (rmul a)) = 1 ∨
      Module.finrank K (LinearMap.range (rmul a)) = 1 := by omega
  have hkerId : ∀ y ∈ LinearMap.ker (rmul a),
      (x : Cyclic3 K σ u) * y ∈ LinearMap.ker (rmul a) := by
    intro y hy
    simp only [LinearMap.mem_ker, rmul_apply] at hy ⊢
    rw [mul_assoc, hy, mul_zero]
  have hrangeId : ∀ y ∈ LinearMap.range (rmul a),
      (x : Cyclic3 K σ u) * y ∈ LinearMap.range (rmul a) := by
    rintro y ⟨w, rfl⟩
    exact ⟨x * w, by simp [rmul_apply, mul_assoc]⟩
  rcases hone with h | h
  · obtain ⟨μ, hμ⟩ := exists_norm_eq_of_finrank_eq_one h hkerId
    exact hnorm μ hμ
  · obtain ⟨μ, hμ⟩ := exists_norm_eq_of_finrank_eq_one h hrangeId
    exact hnorm μ hμ

/-! ### Spanning over a central base ring

For the PI property (`PROP_000051`) what matters is that `(K/F, σ, u)` is spanned, as a module over
the *commutative* ring `F` sitting **centrally** inside it, by finitely many elements — `3·[K : F]`
of them.  The lemmas here package the two ingredients: `ι c` is central as soon as `σ` fixes `c`
(`ι_comm`, `smul_mul_comm'`), and every element is an `F`-combination of the products `vᵢ xʲ`
(`exists_repr_of_span`).
-/

theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Cyclic3 K σ u) (k : Fin 3) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

/-- `ι c` is **central** in `(K/F, σ, u)` as soon as `c` is fixed by `σ` (i.e. `c` lies in the base
field `F = K^σ`). -/
theorem ι_comm {c : K} (hc : σ c = c) (a : Cyclic3 K σ u) : ι c * a = a * ι c := by
  ext i; fin_cases i <;> simp [hc, mul_comm]

/-- Scalars from the base field `F = K^σ` may be pulled out of the *right* factor as well. -/
theorem smul_mul_comm' {c : K} (hc : σ c = c) (a b : Cyclic3 K σ u) :
    a * (c • b) = c • (a * b) := by
  rw [← ι_mul, ← ι_mul, ← mul_assoc, ← ι_comm hc a, mul_assoc]

/-- `1, x, x²`, indexed by `Fin 3`. -/
def xPow : Fin 3 → Cyclic3 K σ u := ![1, x, x * x]

omit [IsCyclic3 K σ u] in
@[simp] theorem coeff_xPow (j k : Fin 3) :
    (xPow j : Cyclic3 K σ u).coeff k = if j = k then 1 else 0 := by
  fin_cases j <;> fin_cases k <;> simp [xPow]

/-- If `K` is spanned over a commutative ring `F` (mapping into `K`) by a finite family `v`, then
`(K/F, σ, u)` is spanned over `F` by the `3n` products `v i · xʲ`. -/
theorem exists_repr_of_span {F : Type*} [CommRing F] [Algebra F K] {n : ℕ} (v : Fin n → K)
    (hv : ∀ c : K, ∃ d : Fin n → F, c = ∑ i, algebraMap F K (d i) * v i)
    (a : Cyclic3 K σ u) :
    ∃ d : Fin n × Fin 3 → F,
      a = ∑ e : Fin n × Fin 3, algebraMap F K (d e) • (v e.1 • xPow e.2) := by
  choose d hd using fun j : Fin 3 => hv (a.coeff j)
  refine ⟨fun e => d e.2 e.1, ?_⟩
  ext k
  rw [coeff_sum, Fintype.sum_prod_type]
  simp only [smul_smul, coeff_smul, coeff_xPow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact hd k

end Cyclic3

end DartLean
