module

public import DartLean.Slop.Injectivity.UtumiSelfInjective
public import DartLean.Slop.Regular.CleanContinuous

@[expose] public section

/-! # Utumi 1965, Corollary 8.4: self-injectivity descends from `M₂(R)`

Y. Utumi, *On continuous rings and self injective rings*, Trans. Amer. Math. Soc. **118**
(1965), 158–173, **Corollary 8.4**: if `R` and a matrix ring over `R` are both (left) continuous
then `R` is (left) self-injective.  For regular rings continuity is the CS condition
(`C2` and nonsingularity being automatic), so the statement proved here is

* `UtumiMatrix.injective_of_isCSRing_matrix` — if `M₂(R)` is von Neumann regular and left CS,
  then `R` is left self-injective.

(Regularity and CS of `R` itself are not needed.)  Proof: in `S = M₂(R)` the matrix units give
`e₁₂ e₂₁ = e₁₁`, `e₁₂ e₁₁ = 0`, so Utumi's Theorem 7.1 (`hasBaerAt_of_embedding`) gives
Property 7.3 for `S e₁₁`.  A map `w : I → R` on a left ideal of `R` becomes the `S`-map
`[[a, 0], [b, 0]] ↦ [[w a, 0], [w b, 0]]` on the left ideal of first-column matrices with
entries in `I`, which lies in `S e₁₁`; the element of `S` realising it has `(0,0)` entry
realising `w`, which is Baer's criterion for `R`. -/

namespace DartLean

universe u

namespace UtumiMatrix

open Matrix

variable {R : Type u} [Ring R]

local notation "S" => Matrix (Fin 2) (Fin 2) R

/-- The left ideal of first-column matrices with entries in `I`. -/
def colIdeal (I : Ideal R) : Ideal S where
  carrier := {X | X 0 1 = 0 ∧ X 1 1 = 0 ∧ X 0 0 ∈ I ∧ X 1 0 ∈ I}
  zero_mem' := by simp
  add_mem' := fun {X Y} hX hY => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.add_apply]
    · rw [hX.1, hY.1, add_zero]
    · rw [hX.2.1, hY.2.1, add_zero]
    · exact I.add_mem hX.2.2.1 hY.2.2.1
    · exact I.add_mem hX.2.2.2 hY.2.2.2
  smul_mem' := fun Y X hX => by
    obtain ⟨h1, h2, h3, h4⟩ := hX
    have e : ∀ i j, (Y • X) i j = Y i 0 * X 0 j + Y i 1 * X 1 j := fun i j => by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e, h1, h2]; simp
    · rw [e, h1, h2]; simp
    · rw [e]; exact I.add_mem (I.mul_mem_left _ h3) (I.mul_mem_left _ h4)
    · rw [e]; exact I.add_mem (I.mul_mem_left _ h3) (I.mul_mem_left _ h4)

/-- The `(i, 0)` entry of a matrix in `colIdeal I`, as an element of `I`. -/
def colEnt (I : Ideal R) (X : colIdeal I) (i : Fin 2) : I :=
  ⟨X.val i 0, by fin_cases i; exacts [X.property.2.2.1, X.property.2.2.2]⟩

theorem colEnt_smul (I : Ideal R) (Y : S) (X : colIdeal I) (i : Fin 2) :
    colEnt I (Y • X) i = Y i 0 • colEnt I X 0 + Y i 1 • colEnt I X 1 := by
  apply Subtype.ext
  simp [colEnt, Matrix.mul_apply, Fin.sum_univ_two]

/-- The `S`-linear map `[[a, 0], [b, 0]] ↦ [[w a, 0], [w b, 0]]`. -/
def colMap (I : Ideal R) (w : I →ₗ[R] R) : colIdeal I →ₗ[S] S where
  toFun X := Matrix.of fun i j => if j = 0 then w (colEnt I X i) else 0
  map_add' X Y := by
    ext i j
    have : colEnt I (X + Y) i = colEnt I X i + colEnt I Y i := Subtype.ext (by simp [colEnt])
    by_cases hj : j = 0 <;> simp [hj, this]
  map_smul' Y X := by
    ext i j
    by_cases hj : j = 0
    · subst hj
      simp [colEnt_smul, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [hj, Matrix.mul_apply]

/-- **Utumi 1965, Corollary 8.4** (regular form): if `M₂(R)` is von Neumann regular and left CS,
then `R` is left self-injective. -/
theorem injective_of_isCSRing_matrix (hreg : IsVonNeumannRegular S) (hcs : IsCSRing S) :
    Module.Injective R R := by
  classical
  have hns : IsLeftNonsingular S := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  set u : S := Matrix.single 0 0 1 with hu_def
  have hu : IsIdempotentElem u := by
    change u * u = u; simp [hu_def]
  have hb : HasBaerAt u :=
    hasBaerAt_of_embedding hreg hcs hns (p₀ := Matrix.single 0 1 1) (q₀ := Matrix.single 1 0 1)
      hu (by simp [hu_def]) (by simp [hu_def])
  refine Module.Baer.injective fun I w => ?_
  have hA : colIdeal I ≤ Ideal.span {u} := by
    intro X hX
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self hu]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hu_def, Matrix.mul_apply, Fin.sum_univ_two, hX.1, hX.2.1]
  obtain ⟨T, hT⟩ := hb (colIdeal I) hA (colMap I w)
  refine ⟨LinearMap.mulRight R (T 0 0), fun a ha => ?_⟩
  have hX : (Matrix.single 0 0 a : S) ∈ colIdeal I := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ha]
  have h := congrFun (congrFun (hT ⟨_, hX⟩) 0) 0
  simp [colMap, colEnt, Matrix.mul_apply, Fin.sum_univ_two] at h
  exact h.symm

end UtumiMatrix

end DartLean
