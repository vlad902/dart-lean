module

public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.CharP.Algebra
public import DartLean.Slop.Rings.R_15.Split
public import DartLean.Slop.FreeAlgebra.CohnUniversalRing
public import DartLean.Attributes
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

namespace DartLean

/-! # `RING_000079` — Cohn's non-IBN domain

DART: *`R` is the free `ℤ`-algebra with generators `{a_{ij}, b_{kl} | 1 ≤ i, l ≤ 2,
1 ≤ j, k ≤ 3}`, satisfying the relations `(a_{ij})(b_{kl}) = I₂` and `(b_{kl})(a_{ij}) = I₃`*
(P. M. Cohn, *Some remarks on the invariant basis property*, Topology **5** (1966) 215–228 =
`CITE_000103`).  So `A = (a_{ij})` is `2 × 3`,
`B = (b_{kl})` is `3 × 2`, and `R = ℤ⟨A, B⟩/(AB - I₂, BA - I₃)`.

Formalized as `RingQuot` of the free `ℤ`-algebra on the `6 + 6` generators by the entrywise
relations.  What is proved here is the point of the example:

`R² ≅ R³` as `R`-modules, so `R` **fails IBN** (`R_79_not_invariantBasisNumber`) —
the two matrices are mutually inverse, so `Matrix.toLinearEquivRight'OfInv` applies directly.

Also proved here, and *not* needing Cohn's theorem: `R ≠ 0` (`R_79_nontrivial`, by exhibiting a
model of the presentation in the full linear ring `End_ℚ(ℕ →₀ ℚ)` — see below), hence
`Infinite R_79` and DART's cardinality `ℵ₀`.

Cohn's theorem that `R` is a **domain** (and with it DART's recorded subsets
`nilpotents`/`idempotents`/`zeroDivisors`) is `R_79_isDomain` at the bottom of this file; it is
obtained by exhibiting `R_79` as a `CohnPres 2 3` (`DartLean/Slop/FreeAlgebra/CohnUniversalRing.lean`),
which carries Cohn's normal form and his length filtration.
-/

/-- The generators: the `2 × 3` entries `a_{ij}` and the `3 × 2` entries `b_{kl}`. -/
abbrev Gen_79 : Type := (Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2)

/-- The free `ℤ`-algebra on the twelve generators. -/
abbrev F_79 : Type := FreeAlgebra ℤ Gen_79

/-- `A = (a_{ij})`, a `2 × 3` matrix of free generators. -/
def A_free : Matrix (Fin 2) (Fin 3) F_79 := fun i j => FreeAlgebra.ι ℤ (Sum.inl (i, j))

/-- `B = (b_{kl})`, a `3 × 2` matrix of free generators. -/
def B_free : Matrix (Fin 3) (Fin 2) F_79 := fun i j => FreeAlgebra.ι ℤ (Sum.inr (i, j))

/-- The defining relations `AB = I₂` and `BA = I₃`, read entrywise. -/
inductive Rel_79 : F_79 → F_79 → Prop
  | AB (i j : Fin 2) :
      Rel_79 ((A_free * B_free) i j) ((1 : Matrix (Fin 2) (Fin 2) F_79) i j)
  | BA (i j : Fin 3) :
      Rel_79 ((B_free * A_free) i j) ((1 : Matrix (Fin 3) (Fin 3) F_79) i j)

/-- **DART's `RING_000079`**: `ℤ⟨A, B⟩ / (AB - I₂, BA - I₃)`. -/
@[implicit_reducible]
def R_79 := RingQuot Rel_79

instance : Ring R_79 := inferInstanceAs (Ring (RingQuot Rel_79))

/-- The quotient map `ℤ⟨A, B⟩ → R`. -/
def π_79 : F_79 →+* R_79 := RingQuot.mkRingHom Rel_79

theorem π_79_surjective : Function.Surjective π_79 := RingQuot.mkRingHom_surjective _

/-- `A` over `R`. -/
def A_79 : Matrix (Fin 2) (Fin 3) R_79 := A_free.map π_79

/-- `B` over `R`. -/
def B_79 : Matrix (Fin 3) (Fin 2) R_79 := B_free.map π_79

theorem A_mul_B_79 : A_79 * B_79 = 1 := by
  have hmap : A_79 * B_79 = (A_free * B_free).map π_79 := (Matrix.map_mul (f := π_79)).symm
  rw [hmap]
  ext i j
  have hrel : π_79 ((A_free * B_free) i j) = π_79 ((1 : Matrix (Fin 2) (Fin 2) F_79) i j) :=
    RingQuot.mkRingHom_rel (Rel_79.AB i j)
  rw [Matrix.map_apply, hrel]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem B_mul_A_79 : B_79 * A_79 = 1 := by
  have hmap : B_79 * A_79 = (B_free * A_free).map π_79 := (Matrix.map_mul (f := π_79)).symm
  rw [hmap]
  ext i j
  have hrel : π_79 ((B_free * A_free) i j) = π_79 ((1 : Matrix (Fin 3) (Fin 3) F_79) i j) :=
    RingQuot.mkRingHom_rel (Rel_79.BA i j)
  rw [Matrix.map_apply, hrel]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- `R³ ≅ R²` as `R`-modules: `A` and `B` are mutually inverse rectangular matrices. -/
def R_79_linearEquiv : (Fin 3 → R_79) ≃ₗ[R_79] (Fin 2 → R_79) :=
  Matrix.toLinearEquivRight'OfInv A_mul_B_79 B_mul_A_79

/-- **`R_79` fails IBN** (DART's `PROP_000044 = false`): `R² ≅ R³`. -/
theorem R_79_not_invariantBasisNumber : ¬ InvariantBasisNumber R_79 := by
  intro h
  have := h.eq_of_fin_equiv R_79_linearEquiv
  omega

/-! ### Countability -/

instance F_79_countable : Countable F_79 := by
  have : Countable (FreeMonoid Gen_79) := Function.Injective.countable (f := FreeMonoid.toList) (fun _ _ => FreeMonoid.ext)
  have : Countable (MonoidAlgebra ℤ (FreeMonoid Gen_79)) :=
    Countable.of_equiv _ (MonoidAlgebra.coeffEquiv (R := ℤ) (M := FreeMonoid Gen_79)).symm
  exact Countable.of_equiv (MonoidAlgebra ℤ (FreeMonoid Gen_79))
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := Gen_79)).toEquiv.symm

instance R_79_countable : Countable R_79 := π_79_surjective.countable

/-! ### `R_79 ≠ 0`, via the full linear ring

Adding the relations `AB = I₂`, `BA = I₃` to a free algebra *can* collapse it — over a nonzero
**commutative** ring it forces `2 = 3`, i.e. the ring is zero — so `Nontrivial R_79` needs an
argument.  It does **not** need Cohn's theorem, though: it is enough to exhibit *one* nonzero ring
carrying a mutually inverse `2 × 3` / `3 × 2` pair, and Cohn does exactly that in his §2 "simple
counter-example" (Cohn 1966 p. 216) with the full linear ring
`S = End_ℚ(V)`, `V = ℕ →₀ ℚ`, which is already formalized here as `RING_000015`.

The splitting `V ≅ V ⊕ V` (`DartLean/Slop/Rings/R_15/Split.lean`) gives `ι₁, ι₂, π₁, π₂ ∈ S` with
`πᵢ ιⱼ = δᵢⱼ` and `ι₁π₁ + ι₂π₂ = 1`, and then the block matrices

  `A = [[1, 0, 0], [0, ι₁, ι₂]]`,   `B = [[1, 0], [0, π₁], [0, π₂]]`

satisfy `AB = I₂` and `BA = I₃` on the nose.  So the presentation has a model in a nonzero ring,
hence `R_79 ≠ 0`; and `S` is a `ℚ`-algebra, so `ℤ ↪ R_79` and `R_79` is infinite — which, with
`R_79_countable`, settles DART's cardinality `ℵ₀`. -/

namespace R_79.Model

open R_15.Split

/-- The model ring: the full linear ring of `RING_000015`. -/
abbrev S : Type := Module.End ℚ R_15.Split.V

/-- `A = [[1, 0, 0], [0, ι₁, ι₂]]`, a `2 × 3` matrix over `S`. -/
noncomputable def Amat : Matrix (Fin 2) (Fin 3) S := !![1, 0, 0; 0, ι₁, ι₂]

/-- `B = [[1, 0], [0, π₁], [0, π₂]]`, a `3 × 2` matrix over `S`. -/
noncomputable def Bmat : Matrix (Fin 3) (Fin 2) S := !![1, 0; 0, π₁; 0, π₂]

theorem Amat_mul_Bmat : Amat * Bmat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Amat, Bmat, Matrix.mul_apply, Fin.sum_univ_three, ι₁_mul_π₁_add_ι₂_mul_π₂]

theorem Bmat_mul_Amat : Bmat * Amat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Amat, Bmat, Matrix.mul_apply, Fin.sum_univ_two,
      π₁_mul_ι₁, π₁_mul_ι₂, π₂_mul_ι₁, π₂_mul_ι₂]

/-- The generators of `F_79`, interpreted in `S`. -/
noncomputable def gen : Gen_79 → S
  | .inl (i, j) => Amat i j
  | .inr (k, l) => Bmat k l

/-- The induced map on the free algebra. -/
noncomputable def φ : F_79 →ₐ[ℤ] S := FreeAlgebra.lift ℤ gen

theorem map_A_free : A_free.map (φ : F_79 →+* S) = Amat := by
  ext i j
  simp [A_free, φ, gen, Matrix.map_apply]

theorem map_B_free : B_free.map (φ : F_79 →+* S) = Bmat := by
  ext i j
  simp [B_free, φ, gen, Matrix.map_apply]

theorem rel_map : ∀ ⦃x y : F_79⦄, Rel_79 x y → (φ : F_79 →+* S) x = (φ : F_79 →+* S) y := by
  rintro _ _ (⟨i, j⟩ | ⟨i, j⟩)
  · have h : ((A_free * B_free).map (φ : F_79 →+* S)) i j = (1 : Matrix (Fin 2) (Fin 2) S) i j := by
      rw [Matrix.map_mul, map_A_free, map_B_free, Amat_mul_Bmat]
    rw [Matrix.map_apply] at h
    rw [h]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · have h : ((B_free * A_free).map (φ : F_79 →+* S)) i j = (1 : Matrix (Fin 3) (Fin 3) S) i j := by
      rw [Matrix.map_mul, map_A_free, map_B_free, Bmat_mul_Amat]
    rw [Matrix.map_apply] at h
    rw [h]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- **The model homomorphism** `R_79 → End_ℚ(ℕ →₀ ℚ)`.  It is very far from injective (the target
is not a domain), but it is all that `Nontrivial`/`Infinite` need. -/
noncomputable def ψ : R_79 →+* S := RingQuot.lift ⟨(φ : F_79 →+* S), rel_map⟩

instance : CharZero S :=
  charZero_of_injective_algebraMap (R := ℚ) (algebraMap ℚ S).injective

end R_79.Model

/-- **`R_79` is nonzero.** -/
instance R_79_nontrivial : Nontrivial R_79 := R_79.Model.ψ.domain_nontrivial

/-- **`R_79` is infinite**: `ℤ` embeds in it, because it maps to the `ℚ`-algebra
`End_ℚ(ℕ →₀ ℚ)`. -/
instance R_79_infinite : Infinite R_79 := by
  refine Infinite.of_injective (fun n : ℤ => (n : R_79)) fun a b hab => ?_
  have h : ((a : ℤ) : R_79.Model.S) = ((b : ℤ) : R_79.Model.S) := by
    simpa using congrArg R_79.Model.ψ hab
  exact Int.cast_injective h

/-! ### Cohn's theorem: `R_79` is a domain

DART records `R_79` as a **domain** (`PROP_000008`, directly input, citing Cohn), with
nilpotents `{0}`, idempotents `{0, 1}` and zero divisors `{0}`.  (DART's cardinality `ℵ₀` does
*not* need this: it follows from `R_79_countable` and `R_79_infinite` above.)

`R_79` is `V_{2,3}` and `2 ≤ 2 ≤ 3`, so this is Cohn's Theorem 5.2 together with the corollary
to his Proposition 4.1.  The general machinery lives in `DartLean/Slop/FreeAlgebra/CohnUniversalRing.lean`
(Cohn's length filtration of a ring presented by `α_{m,n}`, and the deduction
`valuation ⟹ one-term weak algorithm ⟹ domain`); all that is needed here is to exhibit `R_79`
as such a presentation. -/

/-- `R_79` as a presentation of Cohn's `V_{2,3}`.  The generator type `CohnGen 2 3` is
definitionally `Gen_79`, so `π_79` is literally the presenting map. -/
noncomputable def cohnPres_79 : CohnPres 2 3 R_79 where
  φ := π_79
  surj := π_79_surjective
  rel_AB i k := by
    have h := congrFun (congrFun A_mul_B_79 i) k
    rw [Matrix.mul_apply] at h
    simpa [A_79, B_79, A_free, B_free, cohnA, cohnB, Matrix.map_apply, Matrix.one_apply] using h
  rel_BA v w := by
    have h := congrFun (congrFun B_mul_A_79 v) w
    rw [Matrix.mul_apply] at h
    simpa [A_79, B_79, A_free, B_free, cohnA, cohnB, Matrix.map_apply, Matrix.one_apply] using h
  rep := RingQuot.lift ⟨((CohnNF.rho 2 3 : F_79 →ₐ[ℤ] _) : F_79 →+* _), by
    rintro _ _ (⟨i, j⟩ | ⟨i, j⟩)
    · have h := CohnNF.rho_AB (m := 2) (n := 3) (by norm_num) i j
      simp only [cohnA, cohnB] at h
      rw [Matrix.mul_apply, map_sum, Matrix.one_apply]
      simp_rw [map_mul]
      simp only [A_free, B_free, AlgHom.coe_toRingHom]
      rw [h]
      split_ifs <;> simp
    · have h := CohnNF.rho_BA (m := 2) (n := 3) (by norm_num) i j
      simp only [cohnA, cohnB] at h
      rw [Matrix.mul_apply, map_sum, Matrix.one_apply]
      simp_rw [map_mul]
      simp only [A_free, B_free, AlgHom.coe_toRingHom]
      rw [h]
      split_ifs <;> simp⟩
  rep_φ f := RingQuot.lift_mkRingHom_apply _ _ f

/-- **Cohn's theorem** (Cohn 1966 Theorem 5.2 and its corollary, p. 224; Theorem 6.1,
p. 225): `V_{2,3}` is an integral domain. -/
theorem R_79_isDomain : IsDomain R_79 := cohnPres_79.isDomain (by norm_num) (by norm_num)

attribute [dart_ring] R_79

end DartLean
