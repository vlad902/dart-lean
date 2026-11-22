module

public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_107.Def

@[expose] public section

namespace DartLean

/-! # Column left ideals of a matrix ring

For a ring `C`, a left ideal `A` of `C` and a column index `j`, `colIdeal A j` is the left ideal
of `Mₙ(C)` of matrices supported in column `j` with entries in `A` (Morita image of `A`).

* `isAtom_colIdeal`: a minimal left ideal `A` gives a minimal left ideal `colIdeal A j`.
* `not_P_98_left_of_isAtom`: if `C` has a minimal left ideal, the left socle of `M₂(C)` contains
  two independent minimal left ideals (columns `0`, `1`), so it is not simple (`PROP_000098`).
* `P_107_left_of_matrix`: left simple-injectivity (`PROP_000107`) descends from `Mₙ(C)` to `C`:
  a non-extendable `φ : J → C` with simple image lifts column-wise.
-/

namespace MatrixColumn

open _root_.Matrix

universe u

variable {C : Type u} [Ring C] {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrices supported in column `j` with entries in the left ideal `A`. -/
def colIdeal (A : Ideal C) (j : n) : Ideal (Matrix n n C) where
  carrier := {M | (∀ i, M i j ∈ A) ∧ ∀ i k, k ≠ j → M i k = 0}
  add_mem' := by
    rintro M N ⟨hM1, hM2⟩ ⟨hN1, hN2⟩
    exact ⟨fun i => A.add_mem (hM1 i) (hN1 i), fun i k hk => by simp [hM2 i k hk, hN2 i k hk]⟩
  zero_mem' := ⟨fun _ => A.zero_mem, fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro r M ⟨hM1, hM2⟩
    refine ⟨fun i => ?_, fun i k hk => ?_⟩
    · change (r * M) i j ∈ A
      rw [Matrix.mul_apply]
      exact A.sum_mem fun l _ => A.mul_mem_left _ (hM1 l)
    · change (r * M) i k = 0
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun l _ => by rw [hM2 l k hk, mul_zero]

theorem mem_colIdeal {A : Ideal C} {j : n} {M : Matrix n n C} :
    M ∈ colIdeal A j ↔ (∀ i, M i j ∈ A) ∧ ∀ i k, k ≠ j → M i k = 0 := Iff.rfl

theorem single_mem_colIdeal {A : Ideal C} {a : C} (ha : a ∈ A) (i j : n) :
    single i j a ∈ colIdeal A j :=
  ⟨fun l => by by_cases h : i = l <;> simp [h, ha],
    fun l k hk => by simp [Ne.symm hk]⟩

theorem eq_sum_single {A : Ideal C} {j : n} {M : Matrix n n C} (hM : M ∈ colIdeal A j) :
    M = ∑ l, single l j (M l j) := by
  ext p k
  rw [Matrix.sum_apply]
  by_cases hk : k = j
  · subst hk
    simp [Matrix.single_apply]
  · simp [Ne.symm hk, hM.2 p k hk]

/-- **A minimal left ideal of `C` gives a minimal column left ideal of `Mₙ(C)`.** -/
theorem isAtom_colIdeal {A : Ideal C} (hA : IsAtom A) (j : n) : IsAtom (colIdeal A j) := by
  obtain ⟨a, haA, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA.1
  refine ⟨fun h => ?_, fun L hL => ?_⟩
  · have hm := single_mem_colIdeal haA j j
    rw [h, Submodule.mem_bot] at hm
    have := congrFun (congrFun hm j) j
    exact ha0 (by simpa using this)
  · by_contra hne
    obtain ⟨M, hML, hM0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hMc := hL.le hML
    obtain ⟨i0, hi0⟩ : ∃ i0, M i0 j ≠ 0 := by
      by_contra h
      push Not at h
      apply hM0
      ext p k
      by_cases hk : k = j
      · subst hk; exact h p
      · exact hMc.2 p k hk
    have hspan : Ideal.span {M i0 j} = A := by
      rcases hA.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr (hMc.1 i0)) with h | h
      · exact absurd (Ideal.span_singleton_eq_bot.mp h) hi0
      · exact h
    refine (lt_iff_le_not_ge.mp hL).2 fun X hX => ?_
    rw [eq_sum_single hX]
    refine Submodule.sum_mem _ fun l _ => ?_
    have hXl : X l j ∈ Ideal.span {M i0 j} := hspan ▸ hX.1 l
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hXl
    have hEq : single l j (X l j) = single l i0 r * M := by
      ext p k
      rw [Matrix.mul_apply]
      simp only [Matrix.single_apply]
      by_cases hp : l = p
      · subst hp
        by_cases hk : j = k
        · subst hk; simp [hr]
        · simp [hk, hMc.2 i0 k (Ne.symm hk)]
      · simp [hp]
    rw [hEq]
    exact L.mul_mem_left _ hML

/-- **`M₂(C)` does not have a simple left socle** once `C` has a minimal left ideal. -/
theorem not_P_98_left_of_isAtom {A : Ideal C} (hA : IsAtom A) :
    ¬ P_98.left (Matrix (Fin 2) (Fin 2) C) := by
  intro h
  have hs : IsAtom (Ring.socle (Matrix (Fin 2) (Fin 2) C)) := isSimpleModule_iff_isAtom.mp h
  have hle : ∀ j : Fin 2, (colIdeal A j : Ideal (Matrix (Fin 2) (Fin 2) C)) ≤
      Ring.socle (Matrix (Fin 2) (Fin 2) C) := fun j =>
    TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr (isAtom_colIdeal hA j))
  have h0 := (hs.le_iff.mp (hle 0)).resolve_left (isAtom_colIdeal hA 0).1
  have h1 := (hs.le_iff.mp (hle 1)).resolve_left (isAtom_colIdeal hA 1).1
  obtain ⟨a, haA, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA.1
  have hm : single (0 : Fin 2) (0 : Fin 2) a ∈ colIdeal A (1 : Fin 2) :=
    h1 ▸ h0 ▸ single_mem_colIdeal haA 0 0
  exact ha0 (by simpa using hm.2 0 0 (by decide))

/-- The column-`j` lift `Φ(M) = (φ(Mᵢⱼ))ᵢ` of `φ : J → C`, on `colIdeal J j`. -/
noncomputable def liftCol {J : Ideal C} (φ : J →ₗ[C] C) (j : n) :
    colIdeal J j →ₗ[Matrix n n C] Matrix n n C where
  toFun M := Matrix.of fun i k => if k = j then φ ⟨M.val i j, M.property.1 i⟩ else 0
  map_add' M N := by
    ext i k
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs
    · rw [← map_add]; rfl
    · simp
  map_smul' r M := by
    ext i k
    simp only [Matrix.of_apply, RingHom.id_apply, smul_eq_mul, Matrix.mul_apply]
    by_cases hk : k = j
    · subst hk
      have hsum : (⟨(r • M).val i k, (r • M).property.1 i⟩ : J) = ∑ l, r i l • ⟨M.val l k, M.property.1 l⟩ :=
        Subtype.ext (by simp [Matrix.mul_apply])
      simp only [ite_true]
      rw [hsum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, smul_eq_mul]
    · simp [hk]

theorem range_liftCol {J : Ideal C} (φ : J →ₗ[C] C) (j : n) :
    LinearMap.range (liftCol φ j) = colIdeal (LinearMap.range φ) j := by
  apply le_antisymm
  · rintro _ ⟨M, rfl⟩
    refine ⟨fun i => ?_, fun i k hk => ?_⟩
    · simp [liftCol]
    · simp [liftCol, hk]
  · intro X hX
    choose y hy using fun i => hX.1 i
    let M : Matrix n n C := Matrix.of fun i k => if k = j then (y i : C) else 0
    have hM : M ∈ colIdeal J j :=
      ⟨fun i => by simp [M], fun i k hk => by simp [M, hk]⟩
    refine ⟨⟨M, hM⟩, ?_⟩
    ext i k
    by_cases hk : k = j
    · subst hk
      simp [liftCol, M, ← hy i]
    · simp [liftCol, hk, hX.2 i k hk]

/-- **Left simple-injectivity descends from `Mₙ(C)` to `C`.** -/
theorem P_107_left_of_matrix (j : n) (h : P_107.left (Matrix n n C)) : P_107.left C := by
  intro J φ hsimple
  obtain ⟨g, hg⟩ := h _ (liftCol φ j) (by
    rw [range_liftCol, isSimpleModule_iff_isAtom]
    exact isAtom_colIdeal (isSimpleModule_iff_isAtom.mp hsimple) j)
  set c := g 1
  refine ⟨{ toFun := fun r => r * c j j
            map_add' := fun x y => add_mul x y _
            map_smul' := fun r x => mul_assoc r x _ }, fun x hx => ?_⟩
  have hm : single j j x ∈ colIdeal J j := single_mem_colIdeal hx j j
  have h1 := hg _ hm
  have h3 : g (single j j x) = single j j x * c := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h2 := congrFun (congrFun (h3.symm.trans h1) j) j
  simp only [liftCol, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, ite_true] at h2
  rw [Matrix.single_mul_apply_same] at h2
  change x * c j j = _
  rw [h2]
  congr 1
  exact Subtype.ext (by simp)

end MatrixColumn

end DartLean
