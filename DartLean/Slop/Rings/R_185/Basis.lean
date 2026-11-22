module

public import DartLean.Slop.Rings.R_185.Def
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section

namespace DartLean

namespace R_185

/-! # `RING_000185` is `5`-dimensional over `ℚ`

DART's reason for `PROP_000063` (Artinian) is *"5 dimensional as a vector space"*.  The span of
`{1, e, x, y, z}` is closed under the `25` products of its members (the sixteen defining relations
plus the trivial products with `1`), so it is a `ℚ`-subalgebra; it contains the four generators,
hence is everything.  A ring that is a finite module over an Artinian base ring is Artinian
(`IsArtinianRing.of_finite`), and a field is Artinian. -/

/-! ### The nine remaining products of `x, y, z` -/

theorem x_mul_x : x * x = 0 := by
  rw [x, ← map_mul]; exact (RingQuot.mkAlgHom_rel ℚ R_185.Rel.x_x).trans (map_zero _)

theorem y_mul_y : y * y = 0 := by
  rw [y, ← map_mul]; exact (RingQuot.mkAlgHom_rel ℚ R_185.Rel.y_y).trans (map_zero _)

theorem z_mul_z : z * z = 0 := by
  rw [z, ← map_mul]; exact (RingQuot.mkAlgHom_rel ℚ R_185.Rel.z_z).trans (map_zero _)

theorem x_mul_y : x * y = 0 := by
  rw [x, y, ← map_mul]; exact (RingQuot.mkAlgHom_rel ℚ R_185.Rel.x_y).trans (map_zero _)

theorem x_mul_z : x * z = 0 := by
  rw [x, z, ← map_mul]; exact (RingQuot.mkAlgHom_rel ℚ R_185.Rel.x_z).trans (map_zero _)

theorem y_mul_x : y * x = 0 := by
  rw [x, y, ← map_mul]; exact (RingQuot.mkAlgHom_rel ℚ R_185.Rel.y_x).trans (map_zero _)

theorem y_mul_z : y * z = 0 := by
  rw [y, z, ← map_mul]; exact (RingQuot.mkAlgHom_rel ℚ R_185.Rel.y_z).trans (map_zero _)

theorem z_mul_x : z * x = 0 := by
  rw [x, z, ← map_mul]; exact (RingQuot.mkAlgHom_rel ℚ R_185.Rel.z_x).trans (map_zero _)

theorem z_mul_y : z * y = 0 := by
  rw [y, z, ← map_mul]; exact (RingQuot.mkAlgHom_rel ℚ R_185.Rel.z_y).trans (map_zero _)

/-! ### The `5`-element spanning set -/

/-- The `ℚ`-span of `{1, e, x, y, z}`. -/
noncomputable def span5 : Submodule ℚ R_185 := Submodule.span ℚ {1, e, x, y, z}

theorem one_mem_span5 : (1 : R_185) ∈ span5 := Submodule.subset_span (by simp)

theorem e_mem_span5 : e ∈ span5 := Submodule.subset_span (by simp)
theorem x_mem_span5 : x ∈ span5 := Submodule.subset_span (by simp)
theorem y_mem_span5 : y ∈ span5 := Submodule.subset_span (by simp)
theorem z_mem_span5 : z ∈ span5 := Submodule.subset_span (by simp)

theorem zero_mem_span5 : (0 : R_185) ∈ span5 := Submodule.zero_mem _

/-- The span is closed under multiplication: all `25` products of `1, e, x, y, z` lie back in
`{0, 1, e, x, y, z}`. -/
theorem span5_mul_mem : ∀ u v : R_185, u ∈ span5 → v ∈ span5 → u * v ∈ span5 := by
  have hle : (span5 * span5 : Submodule ℚ R_185) ≤ span5 := by
    rw [span5, Submodule.span_mul_span, Submodule.span_le]
    rintro w ⟨p, hp, q, hq, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    have hgoal : ∀ t : R_185, t ∈ (span5 : Submodule ℚ R_185) →
        t ∈ (Submodule.span ℚ ({1, e, x, y, z} : Set R_185) : Set R_185) := fun _ h => h
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      refine hgoal _ ?_ <;>
      simp only [one_mul, mul_one, e_mul_e, e_mul_x, x_mul_e, e_mul_y, y_mul_e, e_mul_z, z_mul_e,
        x_mul_x, y_mul_y, z_mul_z, x_mul_y, x_mul_z, y_mul_x, y_mul_z, z_mul_x, z_mul_y] <;>
      first
        | exact one_mem_span5
        | exact e_mem_span5
        | exact x_mem_span5
        | exact y_mem_span5
        | exact z_mem_span5
        | exact zero_mem_span5
  exact fun u v hu hv => hle (Submodule.mul_mem_mul hu hv)

/-- `span5` as a `ℚ`-subalgebra of `R_185`. -/
noncomputable def A5 : Subalgebra ℚ R_185 := span5.toSubalgebra one_mem_span5 span5_mul_mem

theorem range_ι_eq :
    (Set.range (FreeAlgebra.ι ℚ (X := Fin 4)))
      = {R_185.E0, R_185.X0, R_185.Y0, R_185.Z0} := by
  ext w
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

/-- `R_185` is generated as a `ℚ`-algebra by `e, x, y, z`. -/
theorem adjoin_gens_eq_top : Algebra.adjoin ℚ ({e, x, y, z} : Set R_185) = ⊤ := by
  have h1 : Subalgebra.map mk (Algebra.adjoin ℚ (Set.range (FreeAlgebra.ι ℚ (X := Fin 4))))
      = Algebra.adjoin ℚ ({e, x, y, z} : Set R_185) := by
    rw [AlgHom.map_adjoin, range_ι_eq]
    congr 1
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  rw [← h1, FreeAlgebra.adjoin_range_ι]
  refine le_antisymm le_top fun w _ => ?_
  obtain ⟨v, rfl⟩ := mk_surjective w
  exact ⟨v, trivial, rfl⟩

theorem A5_eq_top : A5 = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← adjoin_gens_eq_top]
  refine Algebra.adjoin_le ?_
  rintro w (rfl | rfl | rfl | rfl)
  · exact e_mem_span5
  · exact x_mem_span5
  · exact y_mem_span5
  · exact z_mem_span5

theorem span5_eq_top : span5 = ⊤ := by
  refine le_antisymm le_top fun w _ => ?_
  have hw : w ∈ A5 := A5_eq_top ▸ Algebra.mem_top
  exact hw

/-- **`RING_000185` is `5`-dimensional over `ℚ`** — DART's reason for its being Artinian. -/
instance : Module.Finite ℚ R_185 := by
  refine ⟨?_⟩
  rw [← span5_eq_top, span5]
  exact Submodule.fg_span (Set.toFinite _)

end R_185

/-- `R_185` is a finite-dimensional algebra over the (Artinian) field `ℚ`, hence an Artinian
ring. -/
instance R_185_isArtinianRing : IsArtinianRing R_185 := IsArtinianRing.of_finite ℚ R_185

end DartLean
