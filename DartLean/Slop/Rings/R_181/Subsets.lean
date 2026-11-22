module

public import DartLean.Slop.Rings.R_181.Def
public import DartLean.Slop.Socle.IdempotentSplitting
public import DartLean.Slop.Localization.DirectLimitIdeal
public import DartLean.Slop.Rings.R_181.BlockDoublingColumn
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
import DartLean.Slop.Rings.R_181.Properties

@[expose] public section

namespace DartLean

open BlockDoubling

namespace R_181

/-- Every element of `Fin 2` is `0` or `1`. -/
theorem fin_two_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  have h := c.isLt
  rcases (by omega : (c : ℕ) = 0 ∨ (c : ℕ) = 1) with h0 | h1
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Fin.ext h1)

/-- The diagonal idempotent of `T_{2^{n+1}}(ℚ)` supported on the **first** diagonal block.  It is
upper triangular because it is diagonal. -/
def blockProj (n : ℕ) : Tri (n + 1) :=
  ⟨Matrix.diagonal (fun p : I (n + 1) ↦ if p.2 = 0 then (1 : ℚ) else 0), by
    intro p q hpq
    refine Matrix.diagonal_apply_ne _ ?_
    rintro rfl
    exact absurd hpq (lt_irrefl _)⟩

theorem coe_blockProj (n : ℕ) :
    (blockProj n : Mat (n + 1))
      = Matrix.diagonal (fun p : I (n + 1) ↦ if p.2 = 0 then (1 : ℚ) else 0) := rfl

theorem coe_dblUT (n : ℕ) (X : Tri n) :
    ((dblUT n X : Tri (n + 1)) : Mat (n + 1)) = dbl n (X : Mat n) := rfl

end R_181

/-! ## `RING_000181` has no minimal one-sided ideals

`R_181 = ⟶lim T_{2^n}(ℚ)` is **not** von Neumann regular (its Jacobson radical is the nonzero nil
ideal of strictly upper triangular elements), so the idempotent-splitting route used for
`RING_000182`/`RING_000183` is unavailable.  Instead we exhibit, for every nonzero `x`, a nonzero
left multiple generating a strictly smaller left ideal, and refute the reverse containment at
*every* level of the tower using `DirectLimit.exists_mul_left_mk_iff` together with the
"a vanishing column stays vanishing" invariant of `BlockDoublingColumn.lean`.

Concretely: `x = ι n X`, and at level `n+1` it is `W = [[X,0],[0,X]]`.  Multiplying on the left by
the first-block projector `Q = diag(1,0)` gives `M = [[X,0],[0,0]]`, whose column `(j₀,1)` is
identically zero, while `W` has the entry `X i₀ j₀ ≠ 0` at `((i₀,1),(j₀,1))`.  Since the tower maps
preserve a vanishing column at the `emb`-indices, no `C` at any level can satisfy
`matHom W = C * matHom M`. -/

open BlockDoubling R_181 Matrix in
/-- **Every principal left ideal of `R_181` strictly contains a nonzero one.** -/
theorem R_181_exists_lt (x : R_181) (hx : x ≠ 0) :
    ∃ y : R_181, (∃ c : R_181, y = c * x) ∧ y ≠ 0 ∧ ∀ r : R_181, x ≠ r * y := by
  obtain ⟨n, X, rfl⟩ := R_181.exists_ι x
  have hX0 : (X : Mat n) ≠ 0 := fun h ↦ hx (by rw [show X = 0 from Subtype.ext h, map_zero])
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hX0
  obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hi0
  have hXij : (X : Mat n) i0 j0 ≠ 0 := by simpa using hj0
  set u : I (n + 1) := ((i0, 1) : I n × Fin 2) with hu
  set v : I (n + 1) := ((j0, 1) : I n × Fin 2) with hv
  set W : Tri (n + 1) := dblUT n X with hWdef
  set Q : Tri (n + 1) := blockProj n with hQdef
  set M : Tri (n + 1) := Q * W with hMdef
  have hWval : (W : Mat (n + 1)) = dbl n (X : Mat n) := rfl
  have hWι : ι (n + 1) W = ι n X := ι_dblUT n X
  have hMval : ∀ p q : I (n + 1), (M : Mat (n + 1)) p q
      = (if p.2 = 0 then (1 : ℚ) else 0) * dbl n (X : Mat n) p q := by
    intro p q
    have hcoe : (M : Mat (n + 1)) = (Q : Mat (n + 1)) * (W : Mat (n + 1)) := rfl
    rw [hcoe, hQdef, coe_blockProj, Matrix.diagonal_mul, hWval]
  -- the column `v` of `M` vanishes
  have hcol : ∀ t : I (n + 1), (M : Mat (n + 1)) t v = 0 := by
    intro t
    rw [hMval, hv, dbl_apply]
    rcases fin_two_cases t.2 with h | h <;> simp [h]
  have hM0 : (M : Mat (n + 1)) ((i0, 0) : I n × Fin 2) ((j0, 0) : I n × Fin 2) ≠ 0 := by
    rw [hMval, dbl_apply]
    simpa using hXij
  have hMne : M ≠ 0 := fun h ↦ hM0 (by rw [h]; simp)
  refine ⟨ι (n + 1) M, ⟨ι (n + 1) Q, ?_⟩, ?_, ?_⟩
  · rw [← hWι, ← map_mul]
  · exact fun h ↦ hMne (ι_injective (n + 1) (by rw [h, map_zero]))
  · intro r hr
    rw [← hWι] at hr
    obtain ⟨m, hm, C, hC⟩ :=
      (DirectLimit.exists_mul_left_mk_iff (f := fun i j h ↦ triHom i j h) triHom_injective
        (n + 1) W M).mp ⟨r, hr⟩
    have hval : matHom (n + 1) m hm (W : Mat (n + 1))
        = (C : Mat m) * matHom (n + 1) m hm (M : Mat (n + 1)) := by
      have h2 : ((triHom (n + 1) m hm W : Tri m) : Mat m)
          = (C : Mat m) * ((triHom (n + 1) m hm M : Tri m) : Mat m) :=
        congrArg (fun Z : Tri m ↦ (Z : Mat m)) hC
      rwa [triHom_val (n + 1) W m hm, triHom_val (n + 1) M m hm] at h2
    have hLHS : matHom (n + 1) m hm (W : Mat (n + 1)) (emb (n + 1) m hm u) (emb (n + 1) m hm v)
        = (X : Mat n) i0 j0 := by
      rw [matHom_apply_emb (n + 1) (W : Mat (n + 1)) u v m hm, hWval, hu, hv, dbl_apply]
      simp
    have hRHS : ((C : Mat m) * matHom (n + 1) m hm (M : Mat (n + 1)))
        (emb (n + 1) m hm u) (emb (n + 1) m hm v) = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [matHom_col_eq_zero (n + 1) (M : Mat (n + 1)) v hcol m hm t, mul_zero]
    rw [hval, hRHS] at hLHS
    exact hXij hLHS.symm

open BlockDoubling R_181 Matrix in
/-- The right-handed mirror of `R_181_exists_lt`: every principal **right** ideal of `R_181`
strictly contains a nonzero one.  Same witness `Q`, but multiplied on the other side, so that a
vanishing *row* replaces the vanishing column. -/
theorem R_181_exists_lt_right (x : R_181) (hx : x ≠ 0) :
    ∃ y : R_181, (∃ c : R_181, y = x * c) ∧ y ≠ 0 ∧ ∀ r : R_181, x ≠ y * r := by
  obtain ⟨n, X, rfl⟩ := R_181.exists_ι x
  have hX0 : (X : Mat n) ≠ 0 := fun h ↦ hx (by rw [show X = 0 from Subtype.ext h, map_zero])
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hX0
  obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hi0
  have hXij : (X : Mat n) i0 j0 ≠ 0 := by simpa using hj0
  set u : I (n + 1) := ((i0, 1) : I n × Fin 2) with hu
  set v : I (n + 1) := ((j0, 1) : I n × Fin 2) with hv
  set W : Tri (n + 1) := dblUT n X with hWdef
  set Q : Tri (n + 1) := blockProj n with hQdef
  set M : Tri (n + 1) := W * Q with hMdef
  have hWval : (W : Mat (n + 1)) = dbl n (X : Mat n) := rfl
  have hWι : ι (n + 1) W = ι n X := ι_dblUT n X
  have hMval : ∀ p q : I (n + 1), (M : Mat (n + 1)) p q
      = dbl n (X : Mat n) p q * (if q.2 = 0 then (1 : ℚ) else 0) := by
    intro p q
    have hcoe : (M : Mat (n + 1)) = (W : Mat (n + 1)) * (Q : Mat (n + 1)) := rfl
    rw [hcoe, hQdef, coe_blockProj, Matrix.mul_diagonal, hWval]
  -- the row `u` of `M` vanishes
  have hrow : ∀ t : I (n + 1), (M : Mat (n + 1)) u t = 0 := by
    intro t
    rw [hMval, hu, dbl_apply]
    rcases fin_two_cases t.2 with h | h <;> simp [h]
  have hM0 : (M : Mat (n + 1)) ((i0, 0) : I n × Fin 2) ((j0, 0) : I n × Fin 2) ≠ 0 := by
    rw [hMval, dbl_apply]
    simpa using hXij
  have hMne : M ≠ 0 := fun h ↦ hM0 (by rw [h]; simp)
  refine ⟨ι (n + 1) M, ⟨ι (n + 1) Q, ?_⟩, ?_, ?_⟩
  · rw [← hWι, ← map_mul]
  · exact fun h ↦ hMne (ι_injective (n + 1) (by rw [h, map_zero]))
  · intro r hr
    rw [← hWι] at hr
    obtain ⟨m, hm, C, hC⟩ :=
      (DirectLimit.exists_mul_right_mk_iff (f := fun i j h ↦ triHom i j h) triHom_injective
        (n + 1) W M).mp ⟨r, hr⟩
    have hval : matHom (n + 1) m hm (W : Mat (n + 1))
        = matHom (n + 1) m hm (M : Mat (n + 1)) * (C : Mat m) := by
      have h2 : ((triHom (n + 1) m hm W : Tri m) : Mat m)
          = ((triHom (n + 1) m hm M : Tri m) : Mat m) * (C : Mat m) :=
        congrArg (fun Z : Tri m ↦ (Z : Mat m)) hC
      rwa [triHom_val (n + 1) W m hm, triHom_val (n + 1) M m hm] at h2
    have hLHS : matHom (n + 1) m hm (W : Mat (n + 1)) (emb (n + 1) m hm u) (emb (n + 1) m hm v)
        = (X : Mat n) i0 j0 := by
      rw [matHom_apply_emb (n + 1) (W : Mat (n + 1)) u v m hm, hWval, hu, hv, dbl_apply]
      simp
    have hRHS : (matHom (n + 1) m hm (M : Mat (n + 1)) * (C : Mat m))
        (emb (n + 1) m hm u) (emb (n + 1) m hm v) = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [matHom_row_eq_zero (n + 1) (M : Mat (n + 1)) u hrow m hm t, zero_mul]
    rw [hval, hRHS] at hLHS
    exact hXij hLHS.symm

/-- DART's `SUBSET_000007`/`SUBSET_000008` for `RING_000181`: both socles are `{0}`. -/
@[dart_ring_fact]
theorem R_181_socle_eq : Ring.socle R_181 = ⊥ :=
  socle_eq_bot_of_exists_lt R_181_exists_lt

@[dart_ring_fact]
theorem R_181_socle_op_eq : Ring.socle R_181ᵐᵒᵖ = ⊥ :=
  socle_mop_eq_bot_of_exists_lt R_181_exists_lt_right

open BlockDoubling R_181 in
/-- An upper-triangular matrix of `T_{2^n}(ℚ)` is a unit iff its diagonal entries are nonzero:
the diagonal map has nil kernel, hence kernel inside the Jacobson radical. -/
theorem R_181.tri_isUnit_iff {n : ℕ} (A : Tri n) : IsUnit A ↔ ∀ i, (A : Mat n) i i ≠ 0 := by
  have hsurj : Function.Surjective (utDiag n) := fun v => by
    refine ⟨⟨Matrix.diagonal v, fun i j h => Matrix.diagonal_apply_ne _ ?_⟩, ?_⟩
    · exact fun hij => absurd (congrArg (rk n) hij) (by omega)
    · funext i; simp
  have hker : ∀ A : Tri n, utDiag n A = 0 → A ∈ Ring.jacobson (Tri n) := fun A hA => by
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro r
    exact (isNilpotent_of_utDiag_eq_zero (by rw [map_mul, hA, mul_zero])).isUnit_one_add
  rw [isUnit_iff_isUnit_map_of_ker_le_jacobson (utDiag n) hsurj hker, Pi.isUnit_iff]
  simp only [utDiag_apply, isUnit_iff_ne_zero]

open BlockDoubling R_181 in
/-- The units of `lim T_{2^n}(ℚ)` are the elements represented by upper-triangular matrices
with nonzero diagonal. -/
theorem R_181_mem_units_iff (x : R_181) :
    x ∈ units R_181 ↔ ∃ (n : ℕ) (C : Tri n), x = ι n C ∧ ∀ i, (C : Mat n) i i ≠ 0 := by
  constructor
  · intro hx
    obtain ⟨n, C, rfl⟩ := exists_ι x
    exact ⟨n, C, rfl, diag_ne_zero_of_isUnit hx⟩
  · rintro ⟨n, C, rfl, hC⟩
    exact ((R_181.tri_isUnit_iff C).mpr hC).map (ι n)

open BlockDoubling R_181 in
/-- `units R_181` as a set (`R_181_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_181_units_eq :
    (units R_181 : Set R_181) =
      {x : R_181 | ∃ (n : ℕ) (C : Tri n), x = ι n C ∧ ∀ i, (C : Mat n) i i ≠ 0} :=
  Set.ext fun y => R_181_mem_units_iff (x := y)

open BlockDoubling R_181 in
/-- **Nilpotents** of `lim T_{2^n}(ℚ)`: the elements represented by an upper triangular matrix with
zero diagonal. -/
theorem R_181_mem_nilpotents_iff (x : R_181) :
    x ∈ nilpotents R_181 ↔ ∃ (n : ℕ) (C : Tri n), x = ι n C ∧ ∀ i, (C : Mat n) i i = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨n, C, rfl⟩ := exists_ι x
    have hC : IsNilpotent C := ⟨k, ι_injective n (by rw [map_pow, hk, map_zero])⟩
    exact ⟨n, C, rfl, fun i => congrFun (isNilpotent_tri_iff.mp hC) i⟩
  · rintro ⟨n, C, rfl, hC⟩
    exact (isNilpotent_tri_iff.mpr (funext hC)).map (ι n)

open BlockDoubling R_181 in
/-- `nilpotents R_181` as a set (`R_181_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_181_nilpotents_eq :
    (nilpotents R_181 : Set R_181) =
      {x : R_181 | ∃ (n : ℕ) (C : Tri n), x = ι n C ∧ ∀ i, (C : Mat n) i i = 0} :=
  Set.ext fun y => R_181_mem_nilpotents_iff (x := y)

open BlockDoubling R_181 in
/-- **Idempotents** of `lim T_{2^n}(ℚ)`: the elements represented by an upper triangular matrix
acting on `ℚ^{2^n}` as a projection onto a subspace along a complement. -/
theorem R_181_mem_idempotents_iff (x : R_181) :
    x ∈ idempotents R_181 ↔ ∃ (n : ℕ) (C : Tri n), x = ι n C ∧
      ∃ (p q : Submodule ℚ (I n → ℚ)) (h : IsCompl p q),
        Matrix.toLin' (C : Mat n) = p.projection q h := by
  constructor
  · intro hx
    obtain ⟨n, C, rfl⟩ := exists_ι x
    have hC : C * C = C := ι_injective n (by rw [map_mul]; exact hx)
    have hC' : IsIdempotentElem (C : Mat n) := by
      change (C : Mat n) * C = C
      exact congrArg Subtype.val hC
    exact ⟨n, C, rfl, (matrix_isIdempotentElem_iff_exists_projection _).mp hC'⟩
  · rintro ⟨n, C, rfl, hC⟩
    have hC' := (matrix_isIdempotentElem_iff_exists_projection _).mpr hC
    have hC'' : C * C = C := Subtype.ext hC'
    change ι n C * ι n C = ι n C
    rw [← map_mul, hC'']

open BlockDoubling R_181 in
/-- `idempotents R_181` as a set (`R_181_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_181_idempotents_eq :
    (idempotents R_181 : Set R_181) =
      {x : R_181 | ∃ (n : ℕ) (C : Tri n), x = ι n C ∧ ∃ (p q : Submodule ℚ (I n → ℚ))
        (h : IsCompl p q), Matrix.toLin' (C : Mat n) = p.projection q h} :=
  Set.ext fun y => R_181_mem_idempotents_iff (x := y)

open BlockDoubling R_181 in
/-- **Zero divisors** of `lim T_{2^n}(ℚ)`: the elements represented by an upper triangular matrix
with some zero diagonal entry (equivalently, the non-units). -/
theorem R_181_mem_zeroDivisors_iff (x : R_181) :
    x ∈ zeroDivisors R_181 ↔ ∃ (n : ℕ) (C : Tri n), x = ι n C ∧ ∃ i, (C : Mat n) i i = 0 := by
  constructor
  · intro hx
    obtain ⟨n, C, rfl⟩ := exists_ι x
    refine ⟨n, C, rfl, ?_⟩
    by_contra h
    push Not at h
    exact hx (((R_181.tri_isUnit_iff C).mpr h).map (ι n)).mem_nonZeroDivisors
  · rintro ⟨n, C, rfl, i, hi⟩ hx
    have : IsArtinianRing (Tri n) := IsArtinianRing.of_finite ℚ (Tri n)
    have hC : C ∈ zeroDivisors (Tri n) := by
      rw [zeroDivisors_eq_compl_units_of_artinian]
      exact fun hu => (R_181.tri_isUnit_iff C).mp hu i hi
    exact hC (mem_nonZeroDivisors_of_injective (ι_injective n) hx)

open BlockDoubling R_181 in
/-- `zeroDivisors R_181` as a set (`R_181_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_181_zeroDivisors_eq :
    (zeroDivisors R_181 : Set R_181) =
      {x : R_181 | ∃ (n : ℕ) (C : Tri n), x = ι n C ∧ ∃ i, (C : Mat n) i i = 0} :=
  Set.ext fun y => R_181_mem_zeroDivisors_iff (x := y)

end DartLean
