module

public import DartLean.Slop.EventuallyToeplitz.ToeplitzCorner
public import DartLean.Slop.EventuallyToeplitz.LiftSL

@[expose] public section

namespace DartLean

namespace SterT54

universe u v

/-! # Šter's Theorem 5.4 at `R = F`

> J. Šter, *The clean property is not a Morita invariant*, Journal of Algebra **420** (2014),
> 15–38, **Theorem 5.4** (p. 29): *Let `k ≥ 1`.  If the ring `R` is clean and separative then
> every `A ∈ M_k(S)`, with `ψ(A)` a non-scalar matrix, is clean in `M_k(S)`.*

Here `R = F` is a field and `S = S(F, F)`.  Strong induction on `k`, following Šter:

1. put `α = ψ(A)` in normal form `β = μ⁻¹ α μ` with `det μ = 1` (`exists_isHessNormal_det_eq_one`);
2. lift `μ` to a unit `U ∈ GL_k(S)` (`exists_isUnit_map_eq_of_det_eq_one`, Šter's Prop. 4.4) and
   replace `A` by `B = U⁻¹ A U`, so `ψ(B) = β`;
3. if the lower-right block of `β` is scalar (always when the cyclic block is everything), cut:
   `cut_clean` + `isCleanElem_cornerToep_of_isHessNormal` (Cases 1.1 and 2.1);
4. otherwise (Case 2.2) the top-left block `B₁` and the Schur complement `B₄ − B₃ U₁⁻¹ B₂` have
   non-scalar symbols of smaller size, so are clean by induction, and `isCleanElem_of_schur`
   glues them.

The proof is carried out over any clean `F`-algebra `A` (`isCleanElem_of_not_scalar_of_isClean`):
Šter's separativity hypothesis is only used, via Prop. 4.4, to lift `μ`, and `det μ = 1` matrices
lift along any surjection by transvections.
-/

open SterS P53 Matrix

section Generic

variable {A : Type u} [Ring A] [Nontrivial A] {F : Type v} [Field F] [Algebra F A]

/-- **Šter 2014, Theorem 5.4, over any clean `F`-algebra `A`** (no separativity needed: the
normalising matrix has determinant `1`, so it lifts along `ψ` by transvections). -/
theorem isCleanElem_of_not_scalar_of_isClean (hA : IsClean A) (k : ℕ) :
    ∀ B : Matrix (Fin k) (Fin k) ↥(sub A F),
      (∀ c : LaurentSeries F, B.map (symbol A F) ≠ Matrix.scalar (Fin k) c) → IsCleanElem B := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro B₀ hB₀
  set ψ := symbol A F with hψ
  obtain ⟨r, hr, hrk, μ, hμ, b, hbPS, hb, hβ⟩ := exists_isHessNormal_det_eq_one (B₀.map ψ) hB₀
  obtain ⟨U, ⟨U', rfl⟩, hUμ⟩ :=
    exists_isUnit_map_eq_of_det_eq_one ψ symbol_surjective μ hμ
  obtain ⟨V, hV⟩ : ∃ V : Matrix (Fin k) (Fin k) ↥(sub A F), V = ↑(U'⁻¹) := ⟨_, rfl⟩
  have hUV : (U' : Matrix (Fin k) (Fin k) ↥(sub A F)) * V = 1 := by rw [hV]; exact U'.mul_inv
  have hVU : V * (U' : Matrix (Fin k) (Fin k) ↥(sub A F)) = 1 := by rw [hV]; exact U'.inv_mul
  refine IsCleanElem.of_conj (u := (U' : Matrix (Fin k) (Fin k) ↥(sub A F))) (v := V) hUV hVU ?_
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin k) (Fin k) ↥(sub A F), B = V * B₀ * (U' : Matrix (Fin k) (Fin k) ↥(sub A F)) :=
    ⟨_, rfl⟩
  rw [← hB]
  have hVmap : V.map ψ = μ⁻¹ := by
    have h1 : V.map ψ * μ = 1 := by
      rw [← hUμ, ← Matrix.map_mul, hVU, Matrix.map_one _ (map_zero ψ) (map_one ψ)]
    exact (Matrix.inv_eq_left_inv h1).symm
  have hBmap : B.map ψ = μ⁻¹ * B₀.map ψ * μ := by
    rw [hB, Matrix.map_mul, Matrix.map_mul, hVmap, hUμ]
  rw [← hBmap] at hβ
  by_cases hsc : ∃ t : LaurentSeries F,
      ∀ i j : Fin k, r ≤ i.val → r ≤ j.val → B.map ψ i j = if i = j then t else 0
  · exact cut_clean_of_isClean hA (by omega) B fun h =>
      isCleanElem_cornerToep_of_isHessNormal h hr hrk hbPS hb hβ hsc
  · -- Case 2.2
    have hrk' : r < k := by
      rcases hrk.lt_or_eq with h | h
      · exact h
      · exact absurd ⟨0, fun i j hi _ => absurd i.isLt (by omega)⟩ hsc
    have htl : IsCleanElem (tl hrk B) := by
      refine ih r hrk' _ fun c hc => ?_
      have h10 := congrFun (congrFun hc ⟨1, by omega⟩) ⟨0, by omega⟩
      have h00 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨0, by omega⟩
      have e10 : (tl hrk B).map ψ ⟨1, by omega⟩ ⟨0, by omega⟩ = 1 := by
        change B.map ψ ⟨1, by omega⟩ ⟨0, by omega⟩ = 1
        rw [hβ.1 ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp; omega)]
        simp only [ite_true]
        rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]
      rw [e10, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by simp)] at h10
      exact one_ne_zero h10
    obtain ⟨ε, u, hε, ⟨u', rfl⟩, hεu⟩ := htl
    obtain ⟨v, hv⟩ : ∃ v : Matrix (Fin r) (Fin r) ↥(sub A F), v = ↑(u'⁻¹) := ⟨_, rfl⟩
    refine isCleanElem_of_schur hrk B hε (v := v) (by rw [hv]; exact u'.mul_inv)
      (by rw [hv]; exact u'.inv_mul) hεu
      (ih (k - r) (by omega) _ fun c hc => hsc ⟨c, fun i j hi0 hj0 => ?_⟩)
    have hbl : (bl hrk B).map ψ = 0 := by
      refine Matrix.ext fun p q => ?_
      change B.map ψ _ _ = 0
      exact hβ.2 _ _ q.isLt (show r ≤ r + p.val by omega)
    have hmap : (br hrk B - bl hrk B * v * tr hrk B).map ψ = br hrk (B.map ψ) := by
      rw [Matrix.map_sub _ (map_sub ψ), Matrix.map_mul, Matrix.map_mul, hbl, Matrix.zero_mul, Matrix.zero_mul,
        sub_zero]
      rfl
    rw [hmap] at hc
    have := congrFun (congrFun hc ⟨i.val - r, by omega⟩) ⟨j.val - r, by omega⟩
    have hi' : SterT54.hi hrk ⟨i.val - r, by omega⟩ = i := Fin.ext (by simp [SterT54.hi]; omega)
    have hj' : SterT54.hi hrk ⟨j.val - r, by omega⟩ = j := Fin.ext (by simp [SterT54.hi]; omega)
    change B.map ψ (SterT54.hi hrk _) (SterT54.hi hrk _) = _ at this
    rw [hi', hj', Matrix.scalar_apply, Matrix.diagonal_apply] at this
    rw [this]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij, ite_eq_right]
      intro h
      exact hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))

end Generic

section Field

variable {F : Type u} [Field F]

/-- **Šter 2014, Theorem 5.4, for `R = F`.** -/
theorem isCleanElem_of_not_scalar (k : ℕ) :
    ∀ A : Matrix (Fin k) (Fin k) ↥(sub F F),
      (∀ c : LaurentSeries F, A.map (symbol F F) ≠ Matrix.scalar (Fin k) c) → IsCleanElem A :=
  isCleanElem_of_not_scalar_of_isClean isClean_of_isLocalRing k

end Field

end SterT54

end DartLean
