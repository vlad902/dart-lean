module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import DartLean.Attributes
public import DartLean.Slop.Annihilators.Singular
public import Mathlib.RingTheory.HopkinsLevitzki

@[expose] public section

namespace DartLean

/-! # `RING_000152` — `Cℓ_{2,1}(ℝ)`, the geometric algebra of Minkowski 3-space

DART: *the Clifford algebra of a `3`-dimensional `ℝ` vector space with bilinear form having
signature `(+1, +1, -1)`.  This algebra is isomorphic to `M_2(ℝ) × M_2(ℝ)`.*

Both presentations appear here:

* `R_152Q` is the quadratic form `x₀² + x₁² - x₂²` on `Fin 3 → ℝ` and `R_152Clifford` is
  `CliffordAlgebra R_152Q` — DART's construction, literally.
* `R_152` itself is `M_2(ℝ) × M_2(ℝ)`, DART's own alternate presentation of the same ring.

`R_152` is defined as the matrix-pair form because that is the presentation every recorded fact
about this ring is actually *about*: the ring is semisimple, its Jacobson radical is `0`, its two
socles are everything and its two singular ideals are `0` — all of which fall out of Mathlib's
`IsSemisimpleRing (Matrix n n K)` instance.  The isomorphism `R_152Clifford ≃ₐ[ℝ] R_152` — the
splitting `Cℓ_{2,1} ≅ M_2(ℝ) ⊕ M_2(ℝ)`, a case of the general `p - q ≡ 1 mod 4` splitting — is
`R_152_cliffordEquiv`, proved below.

DART records `is_commutative = false` (`R_152_not_forall_mul_comm`), Krull dimension `0` (not
statable: `ringKrullDim` needs a `CommSemiring`), composition length `4`, global and weak global
dimension `0`, uniform dimension `4` (no Mathlib API for any of these), and five subsets — the
Jacobson radical `{0}` (`R_152_jacobson_eq`), both singular ideals `{0}`
(`R_152_singularIdeal_eq`, `R_152_singularIdeal_op_eq`) and both socles `R`
(`R_152_socle_eq`, `R_152_socle_op_eq`).
-/

/-- The quadratic form `x₀² + x₁² - x₂²` of signature `(+1, +1, -1)` on `ℝ³`. -/
noncomputable def R_152Q : QuadraticForm ℝ (Fin 3 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ), 1, -1]

/-- DART's construction: the Clifford algebra `Cℓ_{2,1}(ℝ)`. -/
def R_152Clifford : Type := CliffordAlgebra R_152Q

noncomputable instance : Ring R_152Clifford := inferInstanceAs (Ring (CliffordAlgebra R_152Q))
noncomputable instance : Algebra ℝ R_152Clifford :=
  inferInstanceAs (Algebra ℝ (CliffordAlgebra R_152Q))

/-- `RING_000152`: `Cℓ_{2,1}(ℝ)`, presented as `M_2(ℝ) × M_2(ℝ)`. -/
@[implicit_reducible]
def R_152 := Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ

noncomputable instance : Ring R_152 :=
  inferInstanceAs (Ring (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ))
instance : Nontrivial R_152 :=
  inferInstanceAs (Nontrivial (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ))
noncomputable instance : Algebra ℝ R_152 :=
  inferInstanceAs (Algebra ℝ (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ))

/-! ### DART's identification `Cℓ_{2,1}(ℝ) ≅ M_2(ℝ) × M_2(ℝ)`

The proof is the "explicit witness + dimension count" one.  Write
`a = !![1, 0; 0, -1]`, `b = !![0, 1; 1, 0]`, `c = !![0, 1; -1, 0]` in `M_2(ℝ)`, so that
`a² = b² = 1`, `c² = -1` and `a, b, c` pairwise anticommute with `ab = c`, `ac = b`, `bc = -a`.
Then

```
e₀ ↦ (a, a),   e₁ ↦ (b, b),   e₂ ↦ (c, -c)
```

satisfies the Clifford relations for `Q = x₀² + x₁² - x₂²`, so it lifts to an `ℝ`-algebra map
`R_152cliffordLift : Cℓ_{2,1}(ℝ) →ₐ[ℝ] M_2(ℝ) × M_2(ℝ)`.  The volume element `e₀e₁e₂` goes to
`(-1, 1)`, so the two central idempotents `(1 ∓ e₀e₁e₂)/2` hit `(1, 0)` and `(0, 1)`; combining
them with `e₀, e₁e₂` (for `a`), `e₁, e₀e₂` (for `b`) and `e₀e₁, e₂` (for `c`) exhibits an explicit
preimage of every pair of matrices, i.e. surjectivity (`R_152cliffordLift_surjective`).  Finally
`Module.finrank ℝ (Cℓ_{2,1}(ℝ)) = 8 = Module.finrank ℝ (M_2(ℝ) × M_2(ℝ))`
(`R_152_finrank_clifford`), the left-hand side because `CliffordAlgebra.equivExterior` identifies
`Cℓ_{2,1}(ℝ)` linearly with `⋀(ℝ³)`, which has the basis indexed by `Finset (Fin 3)` coming from
`Module.Basis.ExteriorAlgebra`.  A surjection between spaces of equal finite dimension is
injective, so the lift is bijective.
-/

/-- The linear map `ℝ³ →ₗ[ℝ] M_2(ℝ) × M_2(ℝ)` sending `e₀ ↦ (a, a)`, `e₁ ↦ (b, b)`,
`e₂ ↦ (c, -c)`, written out in closed form. -/
noncomputable def R_152φ :
    (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ where
  toFun v := (!![v 0, v 1 + v 2; v 1 - v 2, -v 0], !![v 0, v 1 - v 2; v 1 + v 2, -v 0])
  map_add' u v := by
    refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' r v := by
    refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> ring

theorem R_152Q_apply (v : Fin 3 → ℝ) : R_152Q v = v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 := by
  simp [R_152Q, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]
  ring

/-- `R_152φ` satisfies the Clifford relation for `R_152Q`. -/
theorem R_152φ_sq (v : Fin 3 → ℝ) :
    R_152φ v * R_152φ v =
      algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) (R_152Q v) := by
  rw [R_152Q_apply]
  refine Prod.ext ?_ ?_ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [R_152φ, Algebra.algebraMap_eq_smul_one] <;> ring

/-- The `ℝ`-algebra map `Cℓ_{2,1}(ℝ) →ₐ[ℝ] M_2(ℝ) × M_2(ℝ)` extending `R_152φ`. -/
noncomputable def R_152cliffordLift :
    CliffordAlgebra R_152Q →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ :=
  CliffordAlgebra.lift R_152Q ⟨R_152φ, R_152φ_sq⟩

/-- The `i`-th Clifford generator `eᵢ`. -/
noncomputable def R_152e (i : Fin 3) : CliffordAlgebra R_152Q :=
  CliffordAlgebra.ι R_152Q (Pi.single i 1)

theorem R_152cliffordLift_e (i : Fin 3) :
    R_152cliffordLift (R_152e i) = R_152φ (Pi.single i 1) := by
  rw [R_152cliffordLift, R_152e, CliffordAlgebra.lift_ι_apply]

theorem R_152cliffordLift_e0 :
    R_152cliffordLift (R_152e 0) = (!![1, 0; 0, -1], !![1, 0; 0, -1]) := by
  rw [R_152cliffordLift_e]
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [R_152φ]

theorem R_152cliffordLift_e1 :
    R_152cliffordLift (R_152e 1) = (!![0, 1; 1, 0], !![0, 1; 1, 0]) := by
  rw [R_152cliffordLift_e]
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [R_152φ]

theorem R_152cliffordLift_e2 :
    R_152cliffordLift (R_152e 2) = (!![0, 1; -1, 0], !![0, -1; 1, 0]) := by
  rw [R_152cliffordLift_e]
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [R_152φ]

/-- The eight Clifford monomials `e_S`, `S ⊆ {0, 1, 2}`, already span `M_2(ℝ) × M_2(ℝ)`: an
explicit preimage of `(M, N)` is written out here. -/
theorem R_152cliffordLift_surjective : Function.Surjective R_152cliffordLift := by
  rintro ⟨M, N⟩
  refine ⟨((M 0 0 + M 1 1 + N 0 0 + N 1 1) / 4) • 1
        + ((N 0 0 + N 1 1 - M 0 0 - M 1 1) / 4) • (R_152e 0 * R_152e 1 * R_152e 2)
        + ((M 0 0 - M 1 1 + N 0 0 - N 1 1) / 4) • R_152e 0
        + ((N 0 0 - N 1 1 - M 0 0 + M 1 1) / 4) • (R_152e 1 * R_152e 2)
        + ((M 0 1 + M 1 0 + N 0 1 + N 1 0) / 4) • R_152e 1
        + ((M 0 1 + M 1 0 - N 0 1 - N 1 0) / 4) • (R_152e 0 * R_152e 2)
        + ((M 0 1 - M 1 0 + N 0 1 - N 1 0) / 4) • (R_152e 0 * R_152e 1)
        + ((M 0 1 - M 1 0 - N 0 1 + N 1 0) / 4) • R_152e 2, ?_⟩
  simp only [map_add, map_smul, map_one, map_mul, R_152cliffordLift_e0, R_152cliffordLift_e1,
    R_152cliffordLift_e2]
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The basis of `⋀(ℝ³)` indexed by subsets of `{0, 1, 2}`. -/
noncomputable def R_152exteriorBasis :
    Module.Basis (Finset (Fin 3)) ℝ (ExteriorAlgebra ℝ (Fin 3 → ℝ)) :=
  (Pi.basisFun ℝ (Fin 3)).ExteriorAlgebra

/-- `dim_ℝ Cℓ_{2,1}(ℝ) = 2³ = 8`, via the characteristic-`≠ 2` linear identification of a Clifford
algebra with the exterior algebra. -/
theorem R_152_finrank_clifford : Module.finrank ℝ (CliffordAlgebra R_152Q) = 8 := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  rw [(CliffordAlgebra.equivExterior R_152Q).finrank_eq,
    Module.finrank_eq_card_basis R_152exteriorBasis]
  simp

theorem R_152_finiteDimensional_clifford : FiniteDimensional ℝ (CliffordAlgebra R_152Q) := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have : FiniteDimensional ℝ (ExteriorAlgebra ℝ (Fin 3 → ℝ)) :=
    Module.Finite.of_basis R_152exteriorBasis
  exact Module.Finite.equiv (CliffordAlgebra.equivExterior R_152Q).symm

theorem R_152_finrank_eq :
    Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) = 8 := by
  simp [Module.finrank_matrix]

theorem R_152cliffordLift_bijective : Function.Bijective R_152cliffordLift := by
  have := R_152_finiteDimensional_clifford
  refine ⟨?_, R_152cliffordLift_surjective⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := R_152cliffordLift.toLinearMap)
    (R_152_finrank_clifford.trans R_152_finrank_eq.symm)).2 R_152cliffordLift_surjective

/-- **DART's own identification** `Cℓ_{2,1}(ℝ) ≅ M_2(ℝ) × M_2(ℝ)`. -/
noncomputable def R_152_cliffordEquiv : R_152Clifford ≃ₐ[ℝ] R_152 :=
  AlgEquiv.ofBijective R_152cliffordLift R_152cliffordLift_bijective

/-! ### Semisimplicity, and the four subsets it determines -/

instance : IsSemisimpleRing R_152 :=
  inferInstanceAs (IsSemisimpleRing (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ))

/-- `R_152` is not commutative: `E₀₁` and `E₁₀` do not commute in the first factor. -/
theorem R_152_not_forall_mul_comm : ¬ ∀ p q : R_152, p * q = q * p := by
  intro h
  have h1 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 0; 1, 0]
      = !![0, 0; 1, 0] * !![0, 1; 0, 0] :=
    congrArg Prod.fst (h (!![0, 1; 0, 0], 0) (!![0, 0; 1, 0], 0))
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two] at h1
  have := congrFun (congrFun h1 0) 0
  norm_num at this

/-- `R_152` is left nonsingular. -/
theorem R_152_isLeftNonsingular : IsLeftNonsingular R_152 :=
  isLeftNonsingular_of_isSemisimpleRing

/-- `R_152` is right nonsingular. -/
theorem R_152_isLeftNonsingular_mop : IsLeftNonsingular R_152ᵐᵒᵖ :=
  isLeftNonsingular_of_isSemisimpleRing

/-! ### Two elementary facts used by the property files -/

/-- `R_152` is uncountable: the constant matrices already give a copy of `ℝ`. -/
theorem R_152_uncountable : Uncountable R_152 := by
  have hinj : Function.Injective
      (fun r : ℝ => ((Matrix.of fun _ _ => r : Matrix (Fin 2) (Fin 2) ℝ),
        (0 : Matrix (Fin 2) (Fin 2) ℝ))) := by
    intro a b hab
    exact congrFun (congrFun (congrArg Prod.fst hab) 0) 0
  exact hinj.uncountable

/-- `R_152` is not reduced: `E₀₁` in the first factor squares to zero. -/
theorem R_152_not_isReduced : ¬ IsReduced R_152 := by
  intro h
  have hn : IsNilpotent ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ),
      (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Prod.ext_iff]
    refine ⟨?_, by simp⟩
    simp only [Prod.fst_mul, Prod.fst_zero]
    rw [Matrix.mul_fin_two]
    norm_num
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h2 := congrArg Prod.fst (h.eq_zero _ hn)
  have := congrFun (congrFun h2 0) 1
  norm_num at this

/-- `(1, 0)` is a central idempotent of `R_152` other than `0` and `1`, so `R_152` is *not*
directly irreducible — it visibly splits as a product. -/
theorem prod_exists_central_isIdempotentElem {A B : Type*} [Ring A] [Ring B] [Nontrivial A]
    [Nontrivial B] :
    ∃ e : A × B, IsIdempotentElem e ∧ (∀ x : A × B, e * x = x * e) ∧ e ≠ 0 ∧ e ≠ 1 := by
  refine ⟨(1, 0), ?_, ?_, ?_, ?_⟩
  · rw [IsIdempotentElem, Prod.mk_mul_mk, one_mul, mul_zero]
  · intro x
    refine Prod.ext_iff.mpr ⟨?_, ?_⟩ <;> simp
  · intro hcon
    exact one_ne_zero (congrArg Prod.fst hcon)
  · intro hcon
    exact zero_ne_one (congrArg Prod.snd hcon)

theorem R_152_exists_central_isIdempotentElem :
    ∃ e : R_152, IsIdempotentElem e ∧ (∀ x : R_152, e * x = x * e) ∧ e ≠ 0 ∧ e ≠ 1 :=
  prod_exists_central_isIdempotentElem

attribute [dart_ring] R_152

end DartLean
