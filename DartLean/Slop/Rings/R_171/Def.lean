module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.Finsupp.SumProd
public import Mathlib.LinearAlgebra.Matrix.Notation
public import DartLean.Attributes

@[expose] public section

namespace DartLean

universe u

/-! # DART `RING_000171`: Bergman's ring without IBN

DaRT's `description`, verbatim:

> *"(to be added)  The ring `R` has the property that there exists a f.g. projective `R` module
> `M` and a module `N` such that in the monoid of isomorphism classes of `R` modules,
> `[M]+[N]=[R]=[R]+[R]`."*

Citations recorded by DaRT:

* `CITE_000589` = G. M. Bergman, *Coproducts and some universal ring constructions*, Trans. Amer.
  Math. Soc. **200** (1974), 33–88 (DaRT records the location as `(Fixme)`).
* `CITE_000591` = T. Y. Lam, *Exercises in Modules and Rings*, Springer (2007), **Ex. 18.11,
  pp. 362–363**.

DaRT's single `input` cell is `PROP_000044` (IBN) **False**, with reason *"By construction
`R ≅ R × R` as right `R` modules"*.

## Where the construction comes from

DaRT's description says `(to be added)` and then only records a *property* of the ring, so the
cited source is the description.  Bergman's **Theorem 6.2, pp. 49–51** of [Berg74] is a *recipe*,
not an existence claim: given a conical monoid presented as `⟨generators | relations⟩` satisfying
his condition (ii), it builds a `k`-algebra whose monoid of f.g. projectives realizes it.  For the
monoid wanted here,

  `A = ⟨I, p, q ∣ p + q = I, I = I + I⟩`

Bergman's hypotheses hold: `A` is a finitely generated abelian semigroup with `I ≠ 0`, it is
conical (his (i), `x + y = 0 ⟹ x = y = 0`) and every element `x` has `y`, `n > 0` with
`x + y = nI` (his (ii): `p + q = I`, `q + p = I`, `I + I = I`).  Read literally, the recipe
has `r = 1`, `n₁ = 1`, `s = 2`: besides `I = I + I` it also adjoins a universal isomorphism
`P ⊕ Q ≅ k¹` for the relation `p + q = I`.  That isomorphism is redundant (step 1 already gives
`P ⊕ Q = R`) and does not change the projective monoid, so `R_171` is the **minimal**
realization, with exactly two steps:

1. adjoin to `k` a universal idempotent endomorphism of `k¹` (**Theorem 5.1**) — that ring is
   `k[e]/(e² − e) ≅ k × k`, and by **Theorem 6.1** (with `n = 1`) it splits `[R] = [P] + [Q]`
   with `P = eR`, `Q = (1 − e)R`;
2. adjoin a universal isomorphism `R ≅ R²` (**Theorem 5.2**), which imposes `I = I + I`.

Performing both steps at once gives the five-generator presentation formalized below:

  `R = k⟨e, x₀, x₁, y₀, y₁ ∣ e² = e, yᵢxⱼ = δᵢⱼ, x₀y₀ + x₁y₁ = 1⟩`,
  `M = eR`,  `N = (1 − e)R`.

The four relations `yᵢxⱼ = δᵢⱼ` together with `x₀y₀ + x₁y₁ = 1` say precisely that the row
`A = (x₀ x₁)` and the column `B = (y₀ y₁)ᵀ` are mutually inverse rectangular matrices
(`R_171.A_mul_B`, `R_171.B_mul_A`), which is the side-free form of `R ≅ R²`; the corresponding
module isomorphism is `R_171.linearEquivSquare`.  Because the statement is a pair of matrix
identities it gives the isomorphism on *both* sides at once, as it must: IBN is side-symmetric.

## The free parameter

The coefficient field `k` is free (neither Bergman nor DaRT pins it, and nothing DaRT records
about `RING_000171` mentions it): `R_171.Param` carries exactly the hypothesis "`k` is a field",
so `R_171` is an explicit function of `R_171.Param`.  `R_171.Param.nonempty` exhibits the only
concrete witness in this file (`ULift ℚ`); nothing below unfolds to it.

## Divergence from DaRT's literal sentence

DaRT states only that `[M] + [N] = [R] = [R] + [R]` *holds* in the monoid of isomorphism classes.
Read literally that is satisfied vacuously in *any* ring with `R ≅ R ⊕ R` by taking `M = R`,
`N = 0`; and in fact in Lam's Ex. 18.11 these are the **defining** relations of the monoid of
f.g. projectives.  The presentation above realizes the stronger (correct) reading.  Only the
presentation and the resulting `R ≅ R²` are formalized here; that the projective monoid is
*exactly* `⟨I, p, q ∣ p + q = I, I = I + I⟩` — Bergman's hard half, which `RING_000172` needs —
is not.

DaRT's single `input` cell, `PROP_000044` (IBN) false, is proved next door in
`DartLean/Slop/Rings/R_171/Properties.lean` (`not_P_44_R_171`), directly off `A_mul_B`/`B_mul_A`.
-/

/-- DaRT's free parameter for `RING_000171`: a field `k`.  (Bergman's Theorems 5.1/5.2/6.2 need
nothing more; he works over an arbitrary field `k`.) -/
structure R_171.Param where
  /-- The coefficient field. -/
  k : Type u
  [field : Field k]

attribute [instance] R_171.Param.field

/-- Vacuity guard: an empty `Param` would make every cell about `R_171` vacuously true.  The
witness is `ℚ`, lifted into `Type u`.  This is the only concrete field in this file. -/
instance R_171.Param.nonempty : Nonempty R_171.Param.{u} := ⟨{ k := ULift.{u} ℚ }⟩

namespace R_171

/-- The coefficient field. -/
abbrev K (prm : R_171.Param.{u}) : Type u := prm.k

/-- The five generators of Bergman's presentation: the idempotent `e`, and the entries `x₀, x₁`
of the row and `y₀, y₁` of the column implementing `R ≅ R²`. -/
inductive Gen
  /-- The universal idempotent of Bergman's Theorem 5.1. -/
  | e : Gen
  /-- `xᵢ`: the `i`-th entry of the row `A`. -/
  | x : Fin 2 → Gen
  /-- `yᵢ`: the `i`-th entry of the column `B`. -/
  | y : Fin 2 → Gen

/-- The free `k`-algebra on `e, x₀, x₁, y₀, y₁`. -/
abbrev Free (prm : R_171.Param.{u}) : Type u := FreeAlgebra (K prm) Gen

/-- A generator, viewed inside the free algebra. -/
noncomputable abbrev g (prm : R_171.Param.{u}) (t : Gen) : Free prm := FreeAlgebra.ι (K prm) t

/-- Bergman's six defining relations: `e² = e`, the four `yᵢxⱼ = δᵢⱼ`, and `x₀y₀ + x₁y₁ = 1`.
The Kronecker delta is split into a same/different pair of constructors so that no decidability
assumption is needed. -/
inductive Rel (prm : R_171.Param.{u}) : Free prm → Free prm → Prop
  /-- `e² = e`. -/
  | e_sq : Rel prm (g prm .e * g prm .e) (g prm .e)
  /-- `yᵢxᵢ = 1`. -/
  | y_x_same (i : Fin 2) : Rel prm (g prm (.y i) * g prm (.x i)) 1
  /-- `yᵢxⱼ = 0` for `i ≠ j`. -/
  | y_x_diff (i j : Fin 2) (h : i ≠ j) : Rel prm (g prm (.y i) * g prm (.x j)) 0
  /-- `x₀y₀ + x₁y₁ = 1`. -/
  | x_y_sum : Rel prm (g prm (.x 0) * g prm (.y 0) + g prm (.x 1) * g prm (.y 1)) 1

end R_171

/-- DART `RING_000171`: Bergman's ring without IBN,
`k⟨e, x₀, x₁, y₀, y₁ ∣ e² = e, yᵢxⱼ = δᵢⱼ, x₀y₀ + x₁y₁ = 1⟩`. -/
@[implicit_reducible]
def R_171 (prm : R_171.Param.{u}) : Type u := RingQuot (R_171.Rel prm)

noncomputable instance (prm : R_171.Param.{u}) : Ring (R_171 prm) :=
  inferInstanceAs (Ring (RingQuot (R_171.Rel prm)))

noncomputable instance (prm : R_171.Param.{u}) : Algebra (R_171.K prm) (R_171 prm) :=
  inferInstanceAs (Algebra (R_171.K prm) (RingQuot (R_171.Rel prm)))

namespace R_171

/-- The quotient map `k⟨e, x₀, x₁, y₀, y₁⟩ → R_171`. -/
noncomputable def mk (prm : R_171.Param.{u}) : R_171.Free prm →ₐ[R_171.K prm] R_171 prm :=
  RingQuot.mkAlgHom (R_171.K prm) (R_171.Rel prm)

theorem mk_surjective (prm : R_171.Param.{u}) : Function.Surjective (mk prm) :=
  RingQuot.mkAlgHom_surjective (R_171.K prm) (R_171.Rel prm)

/-- The idempotent `e` of Bergman's Theorem 5.1; `M = eR` and `N = (1 - e)R`. -/
noncomputable def e (prm : R_171.Param.{u}) : R_171 prm := mk prm (R_171.g prm .e)

/-- `xᵢ`: the `i`-th entry of the row `A = (x₀ x₁)`. -/
noncomputable def x (prm : R_171.Param.{u}) (i : Fin 2) : R_171 prm := mk prm (R_171.g prm (.x i))

/-- `yᵢ`: the `i`-th entry of the column `B = (y₀ y₁)ᵀ`. -/
noncomputable def y (prm : R_171.Param.{u}) (i : Fin 2) : R_171 prm := mk prm (R_171.g prm (.y i))

/-! ### The defining relations -/

/-- `e² = e`. -/
theorem e_mul_e (prm : R_171.Param.{u}) : e prm * e prm = e prm := by
  rw [e, ← map_mul]; exact RingQuot.mkAlgHom_rel (R_171.K prm) (R_171.Rel.e_sq (prm := prm))

theorem e_isIdempotentElem (prm : R_171.Param.{u}) : IsIdempotentElem (e prm) := e_mul_e prm

/-- `yᵢxⱼ = δᵢⱼ`. -/
theorem y_mul_x (prm : R_171.Param.{u}) (i j : Fin 2) :
    y prm i * x prm j = if i = j then 1 else 0 := by
  rcases eq_or_ne i j with rfl | h
  · have h0 : (if i = i then (1 : R_171 prm) else 0) = 1 := by simp
    rw [h0, y, x, ← map_mul]
    exact (RingQuot.mkAlgHom_rel (R_171.K prm) (R_171.Rel.y_x_same (prm := prm) i)).trans (map_one _)
  · have h0 : (if i = j then (1 : R_171 prm) else 0) = 0 := by simp [h]
    rw [h0, y, x, ← map_mul]
    exact (RingQuot.mkAlgHom_rel (R_171.K prm) (R_171.Rel.y_x_diff (prm := prm) i j h)).trans (map_zero _)

/-- `x₀y₀ + x₁y₁ = 1`. -/
theorem x_mul_y_add (prm : R_171.Param.{u}) : x prm 0 * y prm 0 + x prm 1 * y prm 1 = 1 := by
  rw [x, x, y, y, ← map_mul, ← map_mul, ← map_add]
  exact (RingQuot.mkAlgHom_rel (R_171.K prm) (R_171.Rel.x_y_sum (prm := prm))).trans (map_one _)

end R_171

/-! ### The representation on `k^{(ℕ)}`

Nontriviality is the one real proof obligation.  Take `V = ℕ →₀ k` and a `k`-linear isomorphism
`V ≃ₗ[k] V × V` (transport along `ℕ ≃ ℕ ⊕ ℕ`, then split the `Finsupp`).  Sending `xᵢ` to the
`i`-th inclusion and `yᵢ` to the `i`-th projection satisfies `πᵢ ∘ ιⱼ = δᵢⱼ` and
`ι₀ ∘ π₀ + ι₁ ∘ π₁ = id` — exactly the relation set, since multiplication in `Module.End` is
composition — and `e` goes to the idempotent `f ↦ single 0 (f 0)`, which is neither `0` nor `1`.
-/

namespace R_171

/-- The representation space `V = k^{(ℕ)}`. -/
abbrev V (prm : R_171.Param.{u}) : Type u := ℕ →₀ K prm

/-- `V ≃ₗ[k] V × V`, from `ℕ ≃ ℕ ⊕ ℕ`. -/
noncomputable def vsplit (prm : R_171.Param.{u}) : V prm ≃ₗ[K prm] V prm × V prm :=
  (Finsupp.domLCongr Equiv.natSumNatEquivNat.symm).trans
    (Finsupp.sumFinsuppLEquivProdFinsupp (R := K prm) (M := K prm))

/-- The two inclusions `V → V × V`. -/
noncomputable def inc (prm : R_171.Param.{u}) (i : Fin 2) : V prm →ₗ[K prm] V prm × V prm :=
  ![LinearMap.inl (K prm) (V prm) (V prm), LinearMap.inr (K prm) (V prm) (V prm)] i

/-- The two projections `V × V → V`. -/
noncomputable def prj (prm : R_171.Param.{u}) (i : Fin 2) : V prm × V prm →ₗ[K prm] V prm :=
  ![LinearMap.fst (K prm) (V prm) (V prm), LinearMap.snd (K prm) (V prm) (V prm)] i

theorem prj_comp_inc (prm : R_171.Param.{u}) (i j : Fin 2) :
    prj prm i ∘ₗ inc prm j = if i = j then LinearMap.id else 0 := by
  fin_cases i <;> fin_cases j <;> ext v <;> simp [prj, inc]

theorem inc_comp_prj_add (prm : R_171.Param.{u}) :
    inc prm 0 ∘ₗ prj prm 0 + inc prm 1 ∘ₗ prj prm 1 = LinearMap.id := by
  ext v <;> simp [inc, prj]

/-- The image of `xᵢ`: the `i`-th inclusion, read back into `V`. -/
noncomputable def rx (prm : R_171.Param.{u}) (i : Fin 2) : Module.End (K prm) (V prm) :=
  (vsplit prm).symm.toLinearMap ∘ₗ inc prm i

/-- The image of `yᵢ`: the `i`-th projection, read off `V`. -/
noncomputable def ry (prm : R_171.Param.{u}) (i : Fin 2) : Module.End (K prm) (V prm) :=
  prj prm i ∘ₗ (vsplit prm).toLinearMap

/-- The image of `e`: the idempotent `f ↦ single 0 (f 0)`. -/
noncomputable def re (prm : R_171.Param.{u}) : Module.End (K prm) (V prm) :=
  Finsupp.lsingle 0 ∘ₗ FunLike.evalLinearMap (K prm) (V prm) 0

theorem re_mul_re (prm : R_171.Param.{u}) : re prm * re prm = re prm := by
  ext v; simp [re]

theorem ry_mul_rx (prm : R_171.Param.{u}) (i j : Fin 2) :
    ry prm i * rx prm j = if i = j then 1 else 0 := by
  have h : ry prm i * rx prm j = prj prm i ∘ₗ inc prm j := by
    ext v
    simp [ry, rx]
  rw [h, prj_comp_inc]
  split <;> rfl

theorem rx_mul_ry_add (prm : R_171.Param.{u}) : rx prm 0 * ry prm 0 + rx prm 1 * ry prm 1 = 1 := by
  have h : rx prm 0 * ry prm 0 + rx prm 1 * ry prm 1
      = (vsplit prm).symm.toLinearMap ∘ₗ (inc prm 0 ∘ₗ prj prm 0 + inc prm 1 ∘ₗ prj prm 1) ∘ₗ
        (vsplit prm).toLinearMap := by
    ext v
    simp [rx, ry]
  rw [h, inc_comp_prj_add]
  ext v
  simp

/-- The generators' images. -/
noncomputable def repGen (prm : R_171.Param.{u}) : Gen → Module.End (K prm) (V prm)
  | .e => re prm
  | .x i => rx prm i
  | .y i => ry prm i

/-- The representation of the free algebra. -/
noncomputable def repFree (prm : R_171.Param.{u}) :
    Free prm →ₐ[K prm] Module.End (K prm) (V prm) :=
  FreeAlgebra.lift (K prm) (repGen prm)

@[simp] theorem repFree_g (prm : R_171.Param.{u}) (t : Gen) :
    repFree prm (g prm t) = repGen prm t := by
  simp [repFree, g, FreeAlgebra.lift_ι_apply]

theorem repFree_rel (prm : R_171.Param.{u}) :
    ∀ ⦃a b : Free prm⦄, Rel prm a b → repFree prm a = repFree prm b := by
  rintro _ _ h
  cases h with
  | e_sq => simp only [map_mul, repFree_g, repGen]; exact re_mul_re prm
  | y_x_same i =>
      simp only [map_mul, map_one, repFree_g, repGen]
      simpa using ry_mul_rx prm i i
  | y_x_diff i j hij =>
      simp only [map_mul, map_zero, repFree_g, repGen]
      simpa [hij] using ry_mul_rx prm i j
  | x_y_sum =>
      simp only [map_add, map_mul, map_one, repFree_g, repGen]
      exact rx_mul_ry_add prm

end R_171

namespace R_171

/-- The representation `R_171 →ₐ[k] End_k(k^{(ℕ)})`. -/
noncomputable def rep (prm : R_171.Param.{u}) :
    R_171 prm →ₐ[R_171.K prm] Module.End (R_171.K prm) (R_171.V prm) :=
  RingQuot.liftAlgHom (R_171.K prm) ⟨R_171.repFree prm, R_171.repFree_rel prm⟩

@[simp] theorem rep_mk (prm : R_171.Param.{u}) (a : R_171.Free prm) :
    rep prm (mk prm a) = R_171.repFree prm a := by
  rw [rep, mk, RingQuot.liftAlgHom_mkAlgHom_apply]

@[simp] theorem rep_e (prm : R_171.Param.{u}) : rep prm (e prm) = R_171.re prm := by
  rw [e, rep_mk, R_171.repFree_g]; rfl

@[simp] theorem rep_x (prm : R_171.Param.{u}) (i : Fin 2) :
    rep prm (x prm i) = R_171.rx prm i := by
  rw [x, rep_mk, R_171.repFree_g]; rfl

@[simp] theorem rep_y (prm : R_171.Param.{u}) (i : Fin 2) :
    rep prm (y prm i) = R_171.ry prm i := by
  rw [y, rep_mk, R_171.repFree_g]; rfl

end R_171

noncomputable instance (prm : R_171.Param.{u}) : Nontrivial (R_171 prm) := by
  refine ⟨1, 0, fun h => ?_⟩
  have h1 : (1 : Module.End (R_171.K prm) (R_171.V prm)) = 0 := by
    simpa using congrArg (R_171.rep prm) h
  have := congrArg (fun f => f (Finsupp.single 0 (1 : R_171.K prm))) h1
  simp at this

namespace R_171

/-! ### `e` is a nontrivial idempotent

So `M = eR` and `N = (1 - e)R` are both nonzero, as DaRT's description requires. -/

/-- `e ≠ 0`, so `M = eR ≠ 0`. -/
theorem e_ne_zero (prm : R_171.Param.{u}) : e prm ≠ 0 := by
  intro h
  have h1 : R_171.re prm = 0 := by rw [← rep_e, h, map_zero]
  have := congrArg (fun f => f (Finsupp.single 0 (1 : R_171.K prm))) h1
  simp [R_171.re] at this

/-- `e ≠ 1`, so `N = (1 - e)R ≠ 0`. -/
theorem e_ne_one (prm : R_171.Param.{u}) : e prm ≠ 1 := by
  intro h
  have h1 : R_171.re prm = 1 := by rw [← rep_e, h, map_one]
  have h2 := congrArg (fun f => (f (Finsupp.single 1 (1 : R_171.K prm))) 1) h1
  simp [R_171.re] at h2

/-! ### `R ≅ R²`

Stated twice: as a pair of mutually inverse rectangular matrices (side-free — this is what makes
IBN fail on both sides at once), and as a left-module isomorphism. -/

/-- The row `A = (x₀ x₁)`. -/
noncomputable def A (prm : R_171.Param.{u}) : Matrix (Fin 1) (Fin 2) (R_171 prm) :=
  !![x prm 0, x prm 1]

/-- The column `B = (y₀ y₁)ᵀ`. -/
noncomputable def B (prm : R_171.Param.{u}) : Matrix (Fin 2) (Fin 1) (R_171 prm) :=
  !![y prm 0; y prm 1]

theorem A_mul_B (prm : R_171.Param.{u}) : A prm * B prm = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two, x_mul_y_add]

theorem B_mul_A (prm : R_171.Param.{u}) : B prm * A prm = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B, A, Matrix.mul_apply, y_mul_x]

/-- `(Fin 2 → R) → R`, `a ↦ a₀y₀ + a₁y₁`. -/
noncomputable def toSelf (prm : R_171.Param.{u}) :
    (Fin 2 → R_171 prm) →ₗ[R_171 prm] R_171 prm where
  toFun a := a 0 * y prm 0 + a 1 * y prm 1
  map_add' a b := by
    simp only [Pi.add_apply, add_mul]
    abel
  map_smul' r a := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_assoc]

@[simp] theorem toSelf_apply (prm : R_171.Param.{u}) (a : Fin 2 → R_171 prm) :
    toSelf prm a = a 0 * y prm 0 + a 1 * y prm 1 := rfl

/-- `R → (Fin 2 → R)`, `b ↦ (bx₀, bx₁)`. -/
noncomputable def ofSelf (prm : R_171.Param.{u}) :
    R_171 prm →ₗ[R_171 prm] (Fin 2 → R_171 prm) where
  toFun b := ![b * x prm 0, b * x prm 1]
  map_add' a b := by ext i; fin_cases i <;> simp [add_mul]
  map_smul' r a := by ext i; fin_cases i <;> simp [mul_assoc]

@[simp] theorem ofSelf_apply (prm : R_171.Param.{u}) (b : R_171 prm) :
    ofSelf prm b = ![b * x prm 0, b * x prm 1] := rfl

/-- DaRT's `R ≅ R × R`: `R_171` is isomorphic to `R_171²` as a left module over itself.
Together with `A_mul_B`/`B_mul_A` (which give the same statement on the right) this is the whole
content of `PROP_000044` (IBN) failing for `RING_000171`. -/
noncomputable def linearEquivSquare (prm : R_171.Param.{u}) :
    (Fin 2 → R_171 prm) ≃ₗ[R_171 prm] R_171 prm :=
  LinearEquiv.ofLinearMap (toSelf prm) (ofSelf prm)
    (by
      refine LinearMap.ext fun b => ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
        toSelf_apply, ofSelf_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_assoc, mul_assoc, ← mul_add, x_mul_y_add, mul_one])
    (by
      refine LinearMap.ext fun a => funext fun i => ?_
      fin_cases i <;>
        simp [add_mul, mul_assoc, y_mul_x])

end R_171

attribute [dart_ring] R_171

end DartLean
