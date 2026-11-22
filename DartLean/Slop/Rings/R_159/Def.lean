module

public import DartLean.Ring
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

@[expose] public section

namespace DartLean

/-! # DART `RING_000159`: the Grassmann algebra `⋀(V)` with `dim V = ℵ₀`

DART's description: *"Let `V` be a `ℚ` vector space of countably infinite dimension.  The
required ring `R` is the Grassmann algebra `⋀(V)`.  This can be described also as a quotient
`ℚ⟨{eᵢ | i ∈ ℕ}⟩/({eᵢeⱼ + eⱼeᵢ})`."*  `is_commutative: false`, `krull_dim: null`.

We take the first description: `V = ℕ →₀ ℚ` (the standard countably-infinite-dimensional
`ℚ`-vector space) and `R_159 = ExteriorAlgebra ℚ V`, Mathlib's bundled `⋀(V)`
(`ExteriorAlgebra R M := CliffordAlgebra (0 : QuadraticForm R M)`).

### DART's recorded data

* `is_commutative: false` — `R_159_not_isCommutative`.  Certified by an explicit `ℚ`-algebra map
  `ExteriorAlgebra ℚ V →ₐ[ℚ] M₄(ℚ)` (the left regular representation of the *two*-generator
  Grassmann algebra), under which `e₀ ∧ e₁ ↦ E₃₀` and `e₁ ∧ e₀ ↦ -E₃₀`.
* Idempotents `{0,1}` (`SUBSET_000004`, the ring's only recorded subset) —
  `R_159_idempotents_eq`.  The engine is the general graded fact
  `eq_zero_of_isIdempotentElem_of_projZero` below: in an `ℕ`-graded ring an idempotent with
  vanishing degree-`0` part is `0` (look at the lowest nonvanishing degree `d` of `e`: every
  term of `(e·e)_d = ∑_{i+j=d} eᵢeⱼ` has `i < d` or `j = 0`, so `e_d = (e·e)_d = 0`).  Since
  `⋀⁰(V) = ℚ·1` and `ℚ` has only the idempotents `0, 1`, this settles both cases.
-/

/-! ### An `ℕ`-graded generality

Nothing here is specific to exterior algebras; this is the "lowest-degree" argument, which does
not appear to be in Mathlib. -/

/-- **In an `ℕ`-graded ring, an idempotent whose degree-`0` component vanishes is `0`.**

Let `d` be the least degree with `e_d ≠ 0`.  Every `(i, j)` with `i + j = d` has either `i < d`
(so `eᵢ = 0`, by minimality) or `i = d` and `j = 0` (so `eⱼ = 0`, by hypothesis).  Hence
`e_d = (e · e)_d = ∑_{i+j=d} eᵢ eⱼ = 0`, a contradiction. -/
theorem eq_zero_of_isIdempotentElem_of_projZero {A σ : Type*} [Ring A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {e : A} (he : IsIdempotentElem e)
    (h0 : GradedRing.projZeroRingHom 𝒜 e = 0) : e = 0 := by
  classical
  by_contra hne
  have hrne : DirectSum.decompose 𝒜 e ≠ 0 := fun h =>
    hne (by simpa using congrArg (DirectSum.decompose 𝒜).symm h)
  set r := DirectSum.decompose 𝒜 e with hrdef
  have hsup : r.support.Nonempty :=
    Finset.nonempty_of_ne_empty fun h => hrne (DFinsupp.support_eq_empty.mp h)
  set d := r.support.min' hsup with hddef
  have hdmem : d ∈ r.support := Finset.min'_mem _ _
  have hr0 : (r 0 : A) = 0 := by simpa [hrdef] using h0
  have hrr : r * r = r := by rw [hrdef, ← DirectSum.decompose_mul, he]
  have hcalc : ((r * r) d : A) = ∑ ij ∈ Finset.antidiagonal d, (r ij.1 : A) * (r ij.2 : A) :=
    DirectSum.coe_mul_apply_eq_sum_antidiagonal 𝒜 r r d
  have hsum : ∑ ij ∈ Finset.antidiagonal d, (r ij.1 : A) * (r ij.2 : A) = 0 := by
    refine Finset.sum_eq_zero ?_
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_antidiagonal] at hij
    rcases eq_or_lt_of_le (show i ≤ d by omega) with heq | hlt
    · have hj : j = 0 := by omega
      subst hj
      rw [hr0, mul_zero]
    · have hri : r i = 0 := by
        by_contra hc
        have := Finset.min'_le r.support i (DFinsupp.mem_support_iff.mpr hc)
        omega
      simp [hri]
  have hzero : (r d : A) = 0 := by rw [← hrr, hcalc, hsum]
  exact (DFinsupp.mem_support_iff.mp hdmem) (ZeroMemClass.coe_eq_zero.mp hzero)

/-! ### The ring -/

/-- A countably-infinite-dimensional `ℚ`-vector space. -/
abbrev V_159 : Type := ℕ →₀ ℚ

/-- DART `RING_000159`: the Grassmann algebra `⋀(V)`, `dim V = ℵ₀`. -/
@[implicit_reducible]
noncomputable def R_159 := ExteriorAlgebra ℚ V_159

noncomputable instance : Ring R_159 := inferInstanceAs (Ring (ExteriorAlgebra ℚ V_159))

noncomputable instance : Algebra ℚ R_159 :=
  inferInstanceAs (Algebra ℚ (ExteriorAlgebra ℚ V_159))

instance : Nontrivial R_159 := inferInstanceAs (Nontrivial (ExteriorAlgebra ℚ V_159))

/-! ### Noncommutativity (`is_commutative: false`)

The left regular representation of the two-generator Grassmann algebra `⋀(ℚ²)` on itself, in the
basis `(1, x, y, x∧y)`: `x ↦ X = E₁₀ + E₃₂`, `y ↦ Y = E₂₀ - E₃₁`.  Every element of
`span{X, Y}` squares to `0`, so this extends to `⋀(V) →ₐ[ℚ] M₄(ℚ)`; and `XY = E₃₀ = -YX ≠ YX`. -/

/-- Left multiplication by `x` on `⋀(ℚ²)` in the basis `(1, x, y, x∧y)`. -/
def X159 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 0, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 1, 0]

/-- Left multiplication by `y` on `⋀(ℚ²)` in the basis `(1, x, y, x∧y)`. -/
def Y159 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![ 0, 0, 0, 0;
      0, 0, 0, 0;
      1, 0, 0, 0;
      0, -1, 0, 0]

/-- The linear map `V → M₄(ℚ)` reading off the first two coordinates. -/
noncomputable def φ159 : V_159 →ₗ[ℚ] Matrix (Fin 4) (Fin 4) ℚ where
  toFun v := v 0 • X159 + v 1 • Y159
  map_add' v w := by simp [add_smul]; abel
  map_smul' c v := by simp [smul_smul, smul_add]

theorem φ159_apply (v : V_159) : φ159 v = v 0 • X159 + v 1 • Y159 := rfl

theorem φ159_sq (v : V_159) : φ159 v * φ159 v = 0 := by
  rw [φ159_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X159, Y159, Matrix.mul_apply, Fin.sum_univ_four] ; ring

/-- The `ℚ`-algebra map `⋀(V) →ₐ[ℚ] M₄(ℚ)` extending `φ159`. -/
noncomputable def ρ159 : ExteriorAlgebra ℚ V_159 →ₐ[ℚ] Matrix (Fin 4) (Fin 4) ℚ :=
  ExteriorAlgebra.lift ℚ ⟨φ159, φ159_sq⟩

theorem ρ159_ι (v : V_159) : ρ159 (ExteriorAlgebra.ι ℚ v) = φ159 v := by
  simp [ρ159]

/-- The first basis vector `e₀` of `V`. -/
noncomputable def e159 (i : ℕ) : V_159 := Finsupp.single i 1

theorem φ159_e0 : φ159 (e159 0) = X159 := by
  simp [φ159_apply, e159]

theorem φ159_e1 : φ159 (e159 1) = Y159 := by
  simp [φ159_apply, e159]

/-- `e₀ ∧ e₁ ≠ e₁ ∧ e₀`, hence `R_159` is not commutative. -/
theorem R_159_not_isCommutative : ¬ ∀ x y : R_159, x * y = y * x := by
  intro hcomm
  have h := hcomm (ExteriorAlgebra.ι ℚ (e159 0)) (ExteriorAlgebra.ι ℚ (e159 1))
  have h2 := congrArg ρ159 h
  rw [map_mul, map_mul, ρ159_ι, ρ159_ι, φ159_e0, φ159_e1] at h2
  have h3 := congrFun (congrFun h2 3) 0
  simp [X159, Y159, Matrix.mul_apply, Fin.sum_univ_four] at h3
  norm_num at h3

/-! ### The idempotents (`SUBSET_000004`) -/

/-- The `ℕ`-grading of `⋀(V)` by the exterior powers. -/
noncomputable abbrev grading159 : ℕ → Submodule ℚ (ExteriorAlgebra ℚ V_159) :=
  fun i => ⋀[ℚ]^i V_159

noncomputable instance : GradedAlgebra grading159 := ExteriorAlgebra.gradedAlgebra ℚ V_159

/-- The degree-`0` part of `⋀(V)` is `ℚ·1`. -/
theorem mem_grading159_zero {x : ExteriorAlgebra ℚ V_159} (hx : x ∈ grading159 0) :
    ∃ c : ℚ, algebraMap ℚ (ExteriorAlgebra ℚ V_159) c = x := by
  rw [show grading159 0 = (1 : Submodule ℚ (ExteriorAlgebra ℚ V_159)) from pow_zero _] at hx
  exact Submodule.mem_one.mp hx

theorem exteriorAlgebra_idempotents_eq : idempotents (ExteriorAlgebra ℚ V_159) = {0, 1} := by
  ext e
  simp only [idempotents, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro he
    have hp : IsIdempotentElem (GradedRing.projZeroRingHom grading159 e) := by
      have := congrArg (GradedRing.projZeroRingHom grading159) he
      rwa [map_mul] at this
    obtain ⟨c, hc⟩ := mem_grading159_zero
      (SetLike.coe_mem (DirectSum.decompose grading159 e 0))
    have hcp : algebraMap ℚ (ExteriorAlgebra ℚ V_159) c
        = GradedRing.projZeroRingHom grading159 e := hc
    have hcc : c * c = c := by
      have : algebraMap ℚ (ExteriorAlgebra ℚ V_159) (c * c)
          = algebraMap ℚ (ExteriorAlgebra ℚ V_159) c := by
        rw [map_mul, hcp]; exact hp
      exact (ExteriorAlgebra.algebraMap_inj _ _ _).mp this
    have hdicho : c = 0 ∨ c = 1 := by
      rcases mul_eq_zero.mp (show c * (c - 1) = 0 by nlinarith) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by linarith [sub_eq_zero.mp h'])
    rcases hdicho with h0 | h1
    · left
      exact eq_zero_of_isIdempotentElem_of_projZero grading159 he (by rw [← hcp, h0, map_zero])
    · right
      have h1e : (1 : ExteriorAlgebra ℚ V_159) - e = 0 := by
        refine eq_zero_of_isIdempotentElem_of_projZero grading159 he.one_sub ?_
        rw [map_sub, map_one, ← hcp, h1, map_one, sub_self]
      have : e = (1 : ExteriorAlgebra ℚ V_159) := by
        have := sub_eq_zero.mp h1e
        exact this.symm
      exact this
  · rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

attribute [dart_ring] R_159

end DartLean
