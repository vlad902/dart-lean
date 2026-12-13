module

public import DartLean.Slop.Rings.R_118.WitnessDelta
public import DartLean.Slop.Rings.R_118.Param

@[expose] public section

namespace DartLean.R_118.Witness

open DartLean.FreeField

universe u

/-! # Cohn's witness for `R_118.Param`, part 3: non-innerness and assembly

Step 3 of Cohn's witness, and the capstone
`R_118.Param.nonempty_of_hasUniversalFieldOfFractions`: **a universal field of fractions for
Cohn's free algebra makes `Param` inhabited**.  That existence holds
(`FreeField.hasUniversalFieldOfFractions_freeAlgebra`), so `Param` is inhabited: `Param.nonempty`
in `ParamNonempty.lean`.
-/

variable {k : Type u} [Field k] {K : Type u} [DivisionRing K] {ι : FA k →+* K}
variable (hK : IsUniversalFieldOfFractions K ι)
include hK

private theorem alphaK_iterate_ι_x (m i j : ℕ) :
    (⇑(alphaK hK))^[m] (ι (x k (i, j))) = ι (x k (i + m, j)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, alphaK_ι_x]; rfl

/-- **§7.4 Step 3**: `δ̃` is not inner on `im α̃ᵐ`, for any `m`. -/
theorem deltaK_not_inner [CharZero k] (m : ℕ) (a : K) : ∃ c : K,
    deltaK hK ((⇑(alphaK hK))^[m] c)
      ≠ alphaK hK ((⇑(alphaK hK))^[m] c) * a - a * (⇑(alphaK hK))^[m] c := by
  obtain ⟨Y, hY⟩ := exists_finset_mem_D hK a
  -- `N` exceeds `m` and every coordinate occurring in `Y`
  set N := m + 1 + Y.sup (fun p => p.1 + p.2) with hN
  have hYlt : ∀ p ∈ Y, p.1 < N ∧ p.2 < N := by
    intro p hp
    have := Finset.le_sup (f := fun p : ℕ × ℕ => p.1 + p.2) hp
    omega
  refine ⟨ι (x k (N - m, N)), fun h => ?_⟩
  rw [alphaK_iterate_ι_x, show N - m + m = N by omega, deltaK_ι_x, alphaK_ι_x] at h
  simp only at h
  set Y' : Set (ℕ × ℕ) := (Y : Set (ℕ × ℕ)) ∪ {(N + 1, N), (N, N)} with hY'
  have hmem : ι (x k (N + 1, N)) * a - a * ι (x k (N, N)) ∈ D ι Y' := by
    have hsub : (Y : Set (ℕ × ℕ)) ⊆ Y' := Set.subset_union_left
    refine Subfield.sub_mem _ (Subfield.mul_mem _ ?_ (D_mono hsub hY))
      (Subfield.mul_mem _ (D_mono hsub hY) ?_)
    · exact ι_x_mem_D (by simp [hY'])
    · exact ι_x_mem_D (by simp [hY'])
  rw [← h] at hmem
  refine lemmaS hK ?_ hmem
  simp only [hY', Set.mem_union, Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq, not_or]
  refine ⟨fun hp => ?_, by omega, by omega⟩
  have := hYlt _ hp
  simp only at this
  omega

/-- Cohn's witness, as a `Param`. -/
noncomputable def param [CharZero k] : R_118.Param.{u} :=
  haveI := charZero hK
  { K := K
    α := alphaK hK
    δ := deltaK hK
    alpha_not_surjective := alphaK_not_surjective hK
    comm := alphaK_deltaK hK
    delta_not_inner := deltaK_not_inner hK }

end DartLean.R_118.Witness

namespace DartLean.R_118.Param

universe u

/-- **Nonemptiness.**  If Cohn's free algebra `k⟨x_{ij}⟩` over a field of
characteristic `0` has a universal field of fractions (Cohn *Skew Fields* Cor. 4.5.9), then
`R_118.Param` is inhabited.  That existence holds
(`FreeField.hasUniversalFieldOfFractions_freeAlgebra`, `FreeField/UniversalField.lean`), and the
two are combined into `Param.nonempty` in `ParamNonempty.lean`. -/
theorem nonempty_of_hasUniversalFieldOfFractions (k : Type u) [Field k] [CharZero k]
    (h : FreeField.HasUniversalFieldOfFractions (FreeAlgebra k (ℕ × ℕ))) : Nonempty Param.{u} := by
  obtain ⟨K, _, ι, hK⟩ := h
  exact ⟨Witness.param hK⟩

end DartLean.R_118.Param
