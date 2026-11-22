module

public import DartLean.Slop.FreeField.Cramer
public import DartLean.Slop.FreeField.UniversalField

@[expose] public section

/-! # `R_196`: the embedding `W = V ⊔ V ↪ 𝔉` — interface and the reduction to factor-inversion

DART's `W = V ⊔ V` is, *by its own presentation* (16 generators, `XY = YX = X'Y' = Y'X' = I₂`),
the universal localization `A_Σ` of the free algebra `A = ℚ⟨x_ij, x'_ij⟩` at `Σ = {X, X'}`
(`UnivLoc.Loc`).  The free field `𝔉 = FullLoc A` inverts `X, X'` (they are full), so there is a
canonical `ι : W →+* 𝔉`, and Menal's `Param` only needs `ι` injective.

This file proves the **reduction** (Cohn, *FIR* Prop 7.5.9(ii) p. 447, specialised): if every
element of `W` is the value of a display whose denominator `M` is *factor-inverting* for
`A → W` (every square factorization `M = PQ` over `A` has `P, Q` invertible in `W`), then
`ι` is injective.  Everything else is the existing `Cramer.lean` machinery.

What is **not** here (proved in the stream files, assembled in `Interface.lean`): the Cramer hypothesis for
`W`, which needs (i) `X`, `X'` factor-inverting — the generic `2×2` matrix is a matrix atom over
the free algebra (Cohn *FIR* Cor 5.8.10 p. 318) — and (ii) closure of factor-inversion under
`⊕` and block-upper-triangular products (the partition lemma, *FIR* Lemma 2.3.15 p. 119).
-/

open Matrix

namespace DartLean.FreeField

universe u

/-! ## Generic part: displays pushed along a ring homomorphism -/

section Generic

variable {R : Type u} [Ring R] {S : Type*} [Ring S]

/-- `M` is **factor-inverting** for `f : R → S`: every square factorization of `M` over `R` has
both factors invertible over `S` (Cohn *FIR* §7.5 p. 447, for the set of denominators). -/
def FactorInverting {ι : Type*} [Fintype ι] [DecidableEq ι] (f : R →+* S) (M : Matrix ι ι R) :
    Prop :=
  ∀ P Q : Matrix ι ι R, P * Q = M → IsUnit (P.map f) ∧ IsUnit (Q.map f)

theorem FactorInverting.isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] {f : R →+* S}
    {M : Matrix ι ι R}
    (h : FactorInverting f M) : IsUnit (M.map f) :=
  (h M 1 (mul_one M)).1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The value `f a − f x · (f M)⁻¹ · f u ∈ S` of a display `[[M, u], [x, a]]` over `R`. -/
noncomputable def dvalMap (f : R →+* S) (M : Matrix ι ι R) (u x : ι → R) (a : R) : S :=
  dval (M.map f) (f ∘ u) (f ∘ x) (f a)

/-- A display whose matrix `[[M, u], [x, a]]` is not full over `R` and whose denominator is
factor-inverting for `f` has value `0` in `S` (Cohn *FIR* Prop 7.5.9(ii), the kernel half). -/
theorem dvalMap_eq_zero_of_not_isFullG (f : R →+* S) {M : Matrix ι ι R} {u x : ι → R} {a : R}
    (hM : FactorInverting f M)
    (h : ¬ IsFullG (fromBlocks M (replicateCol Unit u) (replicateRow Unit x) (of fun _ _ => a))) :
    dvalMap f M u x a = 0 := by
  rw [not_isFullG_iff _ (by simp)] at h
  obtain ⟨P, Q, hPQ⟩ := (factorsThrough_iff_exists (k := ι) (by simp)).1 h
  set P₁ : Matrix ι ι R := P.submatrix Sum.inl id
  set Q₁ : Matrix ι ι R := Q.submatrix id Sum.inl
  set p : ι → R := P (Sum.inr ())
  set q : ι → R := fun k => Q k (Sum.inr ())
  have e := fun i j => congrFun (congrFun hPQ i) j
  have hM' : M = P₁ * Q₁ := by
    ext i j; simpa [Matrix.mul_apply, P₁, Q₁] using (e (Sum.inl i) (Sum.inl j)).symm
  have hu : u = P₁ *ᵥ q := by
    ext i; simpa [Matrix.mul_apply, mulVec, dotProduct, P₁, q] using (e (Sum.inl i) (Sum.inr ())).symm
  have hx : x = p ᵥ* Q₁ := by
    ext j; simpa [Matrix.mul_apply, vecMul, dotProduct, Q₁, p] using (e (Sum.inr ()) (Sum.inl j)).symm
  have ha : a = p ⬝ᵥ q := by
    simpa [Matrix.mul_apply, dotProduct, p, q] using (e (Sum.inr ()) (Sum.inr ())).symm
  obtain ⟨hP, hQ⟩ := hM P₁ Q₁ hM'.symm
  have := dval_factor hP hQ (f ∘ p) (f ∘ q)
  unfold dvalMap
  rw [hM', hu, hx, ha, Matrix.map_mul, RingHom.map_dotProduct]
  convert this using 2
  · funext i; exact RingHom.map_mulVec _ _ _ i
  · funext j; exact RingHom.map_vecMul _ _ _ j

/-- A full-inverting homomorphism inverts every `IsFullG` matrix, over any finite index type. -/
theorem isUnit_map_of_isFullG {K : Type*} [Ring K] {h : R →+* K} (hK : IsFullInverting h)
    {A : Matrix ι ι R} (hA : IsFullG A) : IsUnit (A.map h) := by
  let e := Fintype.equivFin ι
  have hA' : IsFull (reindex e e A) := (isFullG_iff_isFull _).1 ((isFullG_reindex_iff e A).2 hA)
  have h' := (hK _ _ hA').map (reindexRingEquiv K e.symm)
  convert h' using 1
  ext i j
  simp [reindexRingEquiv, reindex_apply]

/-- **The reduction** (Cohn *FIR* Prop 7.5.9(ii)).  Let `f : R → S` and `g : S → K` with `K` a
division ring and `g ∘ f` full-inverting.  If every element of `S` is the value of a display
over `R` whose denominator is factor-inverting for `f`, then `g` is injective. -/
theorem injective_of_forall_dvalMap {K : Type*} [DivisionRing K] (f : R →+* S) (g : S →+* K)
    (hgf : IsFullInverting (g.comp f))
    (hCramer : ∀ p : S, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (M : Matrix ι ι R)
      (u x : ι → R) (a : R), FactorInverting f M ∧ p = dvalMap f M u x a) :
    Function.Injective g := by
  refine (injective_iff_map_eq_zero g).2 fun p hp => ?_
  obtain ⟨ι, _, _, M, u, x, a, hM, rfl⟩ := hCramer p
  by_cases hfull : IsFullG (fromBlocks M (replicateCol Unit u) (replicateRow Unit x)
    (of fun _ _ => a))
  · -- over `K` the value is a unit, so it cannot be `0`
    exfalso
    -- the denominator is a unit in `S` (factor-inverting), hence in `K`
    have hMK : IsUnit ((M.map f).map g) := hM.isUnit.map g.mapMatrix
    rw [dvalMap, map_dval g hM.isUnit] at hp
    -- the full display matrix is inverted by `g ∘ f`
    have hN := isUnit_map_of_isFullG hgf hfull
    rw [fromBlocks_map] at hN
    have hunit : IsUnit (dval ((M.map f).map g) (g ∘ (f ∘ u)) (g ∘ (f ∘ x)) (g (f a))) := by
      refine isUnit_dval hMK ?_
      convert hN using 2 <;> (ext i j; simp)
    rw [hp] at hunit
    exact not_isUnit_zero hunit
  · exact dvalMap_eq_zero_of_not_isFullG f hM hfull

end Generic

/-! ## The concrete instance: `A = ℚ⟨x_ij, x'_ij⟩`, `Σ = {X, X'}`, `W = A_Σ`, `𝔉 = FullLoc A` -/

namespace R196

/-- The free `ℚ`-algebra on the eight generators `x_ij, x'_ij` (DART's `F`). -/
abbrev A8 : Type := FreeAlgebra ℚ (Fin 8)

/-- `X = (x_ij)`: generators `0, 1, 2, 3`. -/
noncomputable def Xmat : Matrix (Fin 2) (Fin 2) A8 :=
  of fun i j => FreeAlgebra.ι ℚ ⟨2 * i + j, by have := i.isLt; have := j.isLt; omega⟩

/-- `X' = (x'_ij)`: generators `4, 5, 6, 7`. -/
noncomputable def Xmat' : Matrix (Fin 2) (Fin 2) A8 :=
  of fun i j => FreeAlgebra.ι ℚ ⟨4 + 2 * i + j, by have := i.isLt; have := j.isLt; omega⟩

/-- `Σ = {X, X'}`, as a predicate on square matrices of every size. -/
def SigW : ∀ n : ℕ, Matrix (Fin n) (Fin n) A8 → Prop := fun n M =>
  ∃ h : n = 2, reindex (finCongr h) (finCongr h) M = Xmat ∨ reindex (finCongr h) (finCongr h) M = Xmat'

/-- **`W = V ⊔ V`**, as the universal `Σ`-inverting ring `A_Σ`.  This *is* DART's presentation:
16 generators (`x_ij, x'_ij` and the entries `y_ij, y'_ij` of the two inverses) and the relations
`XY = YX = X'Y' = Y'X' = I₂`. -/
abbrev W : Type := UnivLoc.Loc SigW

/-- The canonical map `A → W` (DART's `F ⊆ V ⊔ V`). -/
noncomputable abbrev toW : A8 →+* W := UnivLoc.toLoc SigW

theorem isUnit_map_toFullLoc_of_SigW (hX : IsFull Xmat) (hX' : IsFull Xmat') :
    ∀ n (M : Matrix (Fin n) (Fin n) A8), SigW n M → IsUnit (M.map (toFullLoc A8)) := by
  rintro n M ⟨rfl, hM⟩
  rw [finCongr_refl, reindex_refl_refl] at hM
  rcases hM with rfl | rfl
  · exact UnivLoc.isUnit_map_toLoc hX
  · exact UnivLoc.isUnit_map_toLoc hX'

/-- The canonical map `ι : W → 𝔉 = FullLoc A` (exists because `X, X'` are full). -/
noncomputable def ιW (hX : IsFull Xmat) (hX' : IsFull Xmat') : W →+* FullLoc A8 :=
  UnivLoc.lift (toFullLoc A8) (isUnit_map_toFullLoc_of_SigW hX hX')

theorem ιW_comp_toW (hX : IsFull Xmat) (hX' : IsFull Xmat') :
    (ιW hX hX').comp toW = toFullLoc A8 :=
  UnivLoc.lift_comp_toLoc (Sig := SigW) (toFullLoc A8) (isUnit_map_toFullLoc_of_SigW hX hX')

/-- **The target, reduced.**  `ι : W → 𝔉` is injective as soon as every element of `W` is a
display value with a denominator that is factor-inverting for `A → W`.  This hypothesis is the
whole of the remaining work for `RING_000196`: Cramer's rule for `A_Σ` with
denominators in the closure of `{X, X'}` under `⊕` and block-triangular products, the partition
lemma over the free algebra, and Cohn *FIR* Cor 5.8.10 (the generic matrix is a matrix atom). -/
theorem ιW_injective_of_cramer (hX : IsFull Xmat) (hX' : IsFull Xmat')
    (hCramer : ∀ p : W, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (M : Matrix ι ι A8)
      (u x : ι → A8) (a : A8), FactorInverting toW M ∧ p = dvalMap toW M u x a) :
    Function.Injective (ιW hX hX') := by
  -- `𝔉` is a division ring (`Cramer.lean` + `DisplayModel.lean`, via `FullClosed A8`)
  let _ := fullLocDivisionRing (R := A8)
  have h : IsFullInverting ((ιW hX hX').comp toW) := by
    rw [ιW_comp_toW hX hX']; exact isFullInverting_toFullLoc
  exact injective_of_forall_dvalMap toW (ιW hX hX') h hCramer

/-- `F = A` embeds in `𝔉` (this needs nothing about `W`): `FreeField.IsUniversalFieldOfFractions.injective`
via `fullClosed_freeAlgebra`. -/
theorem toFullLoc_injective : Function.Injective (toFullLoc A8) := by
  let _ := fullLocDivisionRing (R := A8)
  exact (isUniversalFieldOfFractions_fullLoc (R := A8)).injective

end R196

end DartLean.FreeField
