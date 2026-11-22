module

public import DartLean.Slop.Rings.R_161.RankCompletionRegular
public import DartLean.Slop.Regular.RankFunctionSimple

@[expose] public section

/-!
# The rank-metric completion `RC k E` is simple

K. R. Goodearl, *Von Neumann Regular Rings*, Pitman 1979, Theorem 19.14 (p. 290) via the
criterion of 19.16 (c) ⟹ (a) (p. 291, with `α = 1`): the normalized rank `N` on
`lim→ M_{n_v}(E)` satisfies

  `sup_r N (e r (1 - e)) ≥ min (N e) (N (1 - e))` for every idempotent `e`,

so the completion `RC k E` has no central idempotents but `0`, `1`
(`PseudoRankFunction.completion_central_idempotent`) and is simple
(`PseudoRankFunction.isSimpleRing_completion`, through Goodearl 9.25).

The input is linear algebra in `M_n(E)` (`exists_rk_corner`): with `V`, `W` the row spaces of
`e`, `1 - e` (`E^n = V ⊕ W`), a linear map `V → W` of rank `min (dim V) (dim W)`, precomposed
with `x ↦ x e`, is right multiplication by a matrix `r`, and `x ↦ x e r (1 - e)` has that rank.
-/

namespace DartLean
namespace RankCompletion

open Matrix

universe u

section LinearAlgebra

variable {E : Type u} [DivisionRing E] {m : Type*} [Fintype m]

/-- A left `E`-linear endomorphism of row vectors is right multiplication by a matrix. -/
theorem exists_matrix_vecMul (φ : (m → E) →ₗ[E] (m → E)) :
    ∃ M : Matrix m m E, ∀ x, x ᵥ* M = φ x := by
  classical
  refine ⟨Matrix.of fun i j ↦ φ (Pi.single i 1) j, fun x ↦ ?_⟩
  have hx : x = ∑ i, x i • (Pi.single i 1 : m → E) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx]
  rw [map_sum]
  ext j
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

/-- **Comparability in `M_n(E)`**, in rank form: for an idempotent matrix `e` there is `r` with
`rk (e r (1 - e)) ≥ min (rk e) (rk (1 - e))`. -/
theorem exists_rk_corner [DecidableEq m] (e : Matrix m m E) (he : IsIdempotentElem e) :
    ∃ r : Matrix m m E, min (rk e) (rk (1 - e)) ≤ rk (e * r * (1 - e)) := by
  classical
  set V := LinearMap.range e.vecMulLinear with hV
  set W := LinearMap.range (1 - e).vecMulLinear with hW
  set p := Module.finrank E V with hp
  set q := Module.finrank E W with hq
  let bV : Module.Basis (Fin p) E V := Module.finBasisOfFinrankEq E V rfl
  let bW : Module.Basis (Fin q) E W := Module.finBasisOfFinrankEq E W rfl
  let ψ : V →ₗ[E] W := bV.constr ℕ (fun i ↦ if h : (i : ℕ) < q then bW ⟨i, h⟩ else 0)
  let proj : (m → E) →ₗ[E] V := e.vecMulLinear.rangeRestrict
  obtain ⟨M, hM⟩ := exists_matrix_vecMul (W.subtype ∘ₗ ψ ∘ₗ proj)
  refine ⟨M, ?_⟩
  -- the vectors `bW j`, `j < min p q`, lie in the row space of `e M (1 - e)`
  have hmem : ∀ j : Fin (min p q), ((bW ⟨j, lt_of_lt_of_le j.isLt (min_le_right _ _)⟩ : W) :
      m → E) ∈ LinearMap.range (e * M * (1 - e)).vecMulLinear := by
    intro j
    set i : Fin p := ⟨j, lt_of_lt_of_le j.isLt (min_le_left _ _)⟩
    set v : m → E := (bV i).val
    have hvV : v ∈ V := (bV i).property
    obtain ⟨y, hy⟩ := hvV
    have hve : v ᵥ* e = v := by
      rw [← hy]
      simp only [vecMulLinear_apply, vecMul_vecMul, he.eq]
    have hproj : proj v = bV i := Subtype.ext (by
      change v ᵥ* e = v
      exact hve)
    have hψ : ψ (bV i) = bW ⟨j, lt_of_lt_of_le j.isLt (min_le_right _ _)⟩ := by
      simp only [ψ, Module.Basis.constr_basis]
      exact dite_eq_left_of_eq_true (eq_true (lt_of_lt_of_le j.isLt (min_le_right _ _)))
    have hwW : ∀ w ∈ W, w ᵥ* (1 - e) = w := by
      rintro w ⟨z, rfl⟩
      simp only [vecMulLinear_apply, vecMul_vecMul, he.one_sub.eq]
    refine ⟨v, ?_⟩
    rw [vecMulLinear_apply, ← vecMul_vecMul, ← vecMul_vecMul, hve, hM]
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, hproj, hψ]
    exact hwW _ (Subtype.prop _)
  -- a linearly independent family of `min p q` vectors in the row space
  let f : Fin (min p q) → LinearMap.range (e * M * (1 - e)).vecMulLinear := fun j ↦
    ⟨_, hmem j⟩
  have hf : LinearIndependent E f := by
    apply LinearIndependent.of_comp (LinearMap.range (e * M * (1 - e)).vecMulLinear).subtype
    have hind : LinearIndependent E (fun j : Fin (min p q) ↦
        bW ⟨j, lt_of_lt_of_le j.isLt (min_le_right _ _)⟩) :=
      bW.linearIndependent.comp _ (fun a b h ↦ Fin.ext (by
        simpa using congrArg Fin.val h))
    exact hind.map' W.subtype (Submodule.ker_subtype W)
  have := hf.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  exact this

end LinearAlgebra

variable (k : ℕ → ℕ) (E : Type u) [DivisionRing E] [Fact (∀ v, 0 < k v)]

/-- Goodearl 19.16(c) with `α = 1` for `lim→ M_{n_v}(E)`. -/
theorem exists_Nlim_corner (e : Lim k E) (he : IsIdempotentElem e) :
    ∃ r : Lim k E, min (Nlim k E e) (Nlim k E (1 - e)) ≤ Nlim k E (e * r * (1 - e)) := by
  obtain ⟨v, A, rfl⟩ := exists_ιL k E e
  have hA : IsIdempotentElem A := ιL_injective k E v (by rw [map_mul]; exact he)
  obtain ⟨M, hM⟩ := exists_rk_corner A hA
  refine ⟨ιL k E v M, ?_⟩
  rw [← map_one (ιL k E v), ← map_sub, ← map_mul, ← map_mul, Nlim_ιL, Nlim_ιL, Nlim_ιL]
  unfold Nm
  rw [min_div_div_right (Nat.cast_nonneg _)]
  gcongr
  exact_mod_cast hM

/-- **Goodearl 19.14 (b)**: `RC k E` has no central idempotents other than `0` and `1`. -/
theorem central_idempotent_RC (c : RC k E) (hc : IsIdempotentElem c) (hcen : ∀ x, c * x = x * c) :
    c = 0 ∨ c = 1 :=
  (NlimRank k E).completion_central_idempotent (dist_eq k E) (isVonNeumannRegular_Lim k E)
    (exists_Nlim_corner k E) c hc hcen

/-- **Goodearl, Theorem 19.14** (p. 290), for the rank-metric completion of `lim→ M_{n_v}(E)`:
`RC k E` is a simple ring. -/
theorem isSimpleRing_RC : IsSimpleRing (RC k E) :=
  (NlimRank k E).isSimpleRing_completion (dist_eq k E) (isVonNeumannRegular_Lim k E)
    (exists_Nlim_corner k E)

end RankCompletion
end DartLean
