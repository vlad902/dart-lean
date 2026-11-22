module

public import DartLean.Slop.RingProperties.P_178.MetaRefutations
public import DartLean.Slop.Rings.R_181.Jacobson

@[expose] public section

namespace DartLean

open BlockDoubling

/-! # `RING_000181` is not subdirectly irreducible (`PROP_000178`)

For `d : ℕ` let `J_d` be the set of elements of `R_181 = lim T_{2^n}(ℚ)` represented, at some
level, by an upper triangular matrix whose nonzero entries `(x, y)` all satisfy
`rk x + d ≤ rk y` (they lie at distance `≥ d` above the diagonal).  This band condition is
preserved by block doubling (the distance of an entry is unchanged) and is an ideal condition
(multiplying by an upper triangular matrix on either side can only move an entry further from the
diagonal).  The ideals `J_{2^n - 1}` are nonzero (the corner matrix unit at level `n`) and have
zero intersection: an element represented at level `m` has all entries at distance `< 2^m`. -/

namespace R_181

/-- Every nonzero entry `(x, y)` of `A` satisfies `rk x + d ≤ rk y`. -/
def Band {n : ℕ} (d : ℕ) (A : Tri n) : Prop :=
  ∀ x y, (A : Mat n) x y ≠ 0 → rk n x + d ≤ rk n y

/-- Every nonzero entry `(x, y)` of `A` satisfies `rk y < rk x + c`. -/
def Narrow {n : ℕ} (c : ℕ) (A : Tri n) : Prop :=
  ∀ x y, (A : Mat n) x y ≠ 0 → rk n y < rk n x + c

theorem tri_apply_eq_zero {n : ℕ} (A : Tri n) {x y : I n} (h : rk n y < rk n x) :
    (A : Mat n) x y = 0 := A.property x y h

theorem dblUT_apply {n : ℕ} (A : Tri n) (x y : I (n + 1)) :
    ((dblUT n A : Tri (n + 1)) : Mat (n + 1)) x y = if x.2 = y.2 then (A : Mat n) x.1 y.1 else 0 :=
  rfl

theorem Band.dblUT {n d : ℕ} {A : Tri n} (h : Band d A) : Band d (dblUT n A) := by
  intro x y hxy
  rw [dblUT_apply] at hxy
  split_ifs at hxy with hb
  · have := h _ _ hxy
    simp only [rk_succ, hb]
    omega
  · exact absurd rfl hxy

theorem Narrow.dblUT {n c : ℕ} {A : Tri n} (h : Narrow c A) : Narrow c (dblUT n A) := by
  intro x y hxy
  rw [dblUT_apply] at hxy
  split_ifs at hxy with hb
  · have := h _ _ hxy
    simp only [rk_succ, hb]
    omega
  · exact absurd rfl hxy

theorem Band.triHom {n d : ℕ} {A : Tri n} (h : Band d A) (m : ℕ) (hm : n ≤ m) :
    Band d (triHom n m hm A) := by
  induction m, hm using Nat.le_induction with
  | base => simpa using h
  | succ m hm ih =>
      rw [DartLean.R_181.triHom_succ n m hm]
      exact ih.dblUT

theorem Narrow.triHom {n c : ℕ} {A : Tri n} (h : Narrow c A) (m : ℕ) (hm : n ≤ m) :
    Narrow c (triHom n m hm A) := by
  induction m, hm using Nat.le_induction with
  | base => simpa using h
  | succ m hm ih =>
      rw [DartLean.R_181.triHom_succ n m hm]
      exact ih.dblUT

theorem narrow_two_pow {n : ℕ} (A : Tri n) : Narrow (2 ^ n) A := by
  intro x y _
  have := rk_lt n y
  omega

theorem Band.zero {n d : ℕ} : Band d (0 : Tri n) := fun _ _ h => absurd rfl h

theorem Band.add {n d : ℕ} {A B : Tri n} (hA : Band d A) (hB : Band d B) : Band d (A + B) := by
  intro x y h
  by_cases h1 : (A : Mat n) x y = 0
  · refine hB x y fun h2 => h ?_
    change (A : Mat n) x y + (B : Mat n) x y = 0
    rw [h1, h2, add_zero]
  · exact hA x y h1

theorem Band.neg {n d : ℕ} {A : Tri n} (hA : Band d A) : Band d (-A) := by
  intro x y h
  exact hA x y fun h2 => h (by change -(A : Mat n) x y = 0; rw [h2, neg_zero])

theorem Band.mul_left {n d : ℕ} (X : Tri n) {B : Tri n} (hB : Band d B) : Band d (X * B) := by
  intro x y h
  change ((X : Mat n) * (B : Mat n)) x y ≠ 0 at h
  rw [Matrix.mul_apply] at h
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : (X : Mat n) x t ≠ 0 := left_ne_zero_of_mul ht
  have h2 : (B : Mat n) t y ≠ 0 := right_ne_zero_of_mul ht
  have h3 := hB t y h2
  have h4 : rk n x ≤ rk n t := by
    by_contra hc
    exact h1 (tri_apply_eq_zero X (by omega))
  omega

theorem Band.mul_right {n d : ℕ} {A : Tri n} (hA : Band d A) (Y : Tri n) : Band d (A * Y) := by
  intro x y h
  change ((A : Mat n) * (Y : Mat n)) x y ≠ 0 at h
  rw [Matrix.mul_apply] at h
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : (A : Mat n) x t ≠ 0 := left_ne_zero_of_mul ht
  have h2 : (Y : Mat n) t y ≠ 0 := right_ne_zero_of_mul ht
  have h3 := hA x t h1
  have h4 : rk n t ≤ rk n y := by
    by_contra hc
    exact h2 (tri_apply_eq_zero Y (by omega))
  omega

/-- The underlying set of `J_d`. -/
def bandSet (d : ℕ) : Set R_181 := {a | ∃ (m : ℕ) (A : Tri m), a = ι m A ∧ Band d A}

theorem bandSet_common {d : ℕ} {a b : R_181} (ha : a ∈ bandSet d) (hb : b ∈ bandSet d) :
    ∃ (K : ℕ) (A B : Tri K), a = ι K A ∧ b = ι K B ∧ Band d A ∧ Band d B := by
  obtain ⟨m, A, rfl, hA⟩ := ha
  obtain ⟨k, B, rfl, hB⟩ := hb
  refine ⟨max m k, triHom m _ (le_max_left _ _) A, triHom k _ (le_max_right _ _) B,
    (ι_triHom _ _ _ A).symm, (ι_triHom _ _ _ B).symm, hA.triHom _ _, hB.triHom _ _⟩

theorem bandSet_common_any {d : ℕ} {a : R_181} (ha : a ∈ bandSet d) (x : R_181) :
    ∃ (K : ℕ) (X B : Tri K), x = ι K X ∧ a = ι K B ∧ Band d B := by
  obtain ⟨m, B, rfl, hB⟩ := ha
  obtain ⟨k, hk, X, rfl⟩ := exists_level_ge x m
  refine ⟨k, X, triHom m k hk B, rfl, (ι_triHom _ _ _ B).symm, hB.triHom _ _⟩

/-- The two-sided ideal `J_d` of elements representable by a matrix supported at distance `≥ d`
from the diagonal. -/
noncomputable def bandIdeal (d : ℕ) : TwoSidedIdeal R_181 :=
  TwoSidedIdeal.mk' (bandSet d)
    ⟨0, 0, (map_zero _).symm, Band.zero⟩
    (fun {a b} ha hb => by
      obtain ⟨K, A, B, rfl, rfl, hA, hB⟩ := bandSet_common ha hb
      exact ⟨K, A + B, (map_add _ _ _).symm, hA.add hB⟩)
    (fun {a} ha => by
      obtain ⟨m, A, rfl, hA⟩ := ha
      exact ⟨m, -A, (map_neg _ _).symm, hA.neg⟩)
    (fun {x y} hy => by
      obtain ⟨K, X, B, rfl, rfl, hB⟩ := bandSet_common_any hy x
      exact ⟨K, X * B, (map_mul _ _ _).symm, hB.mul_left X⟩)
    (fun {x y} hx => by
      obtain ⟨K, Y, B, rfl, rfl, hB⟩ := bandSet_common_any hx y
      exact ⟨K, B * Y, (map_mul _ _ _).symm, hB.mul_right Y⟩)

theorem mem_bandIdeal {d : ℕ} {a : R_181} :
    a ∈ bandIdeal d ↔ ∃ (m : ℕ) (A : Tri m), a = ι m A ∧ Band d A := by
  exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- The index of rank `0` at level `n`. -/
noncomputable def cx (n : ℕ) : I n := (rkEquiv n).symm ⟨0, by positivity⟩

/-- The index of rank `2ⁿ - 1` at level `n`. -/
noncomputable def cy (n : ℕ) : I n :=
  (rkEquiv n).symm ⟨2 ^ n - 1, by have := Nat.one_le_two_pow (n := n); omega⟩

theorem rk_cx (n : ℕ) : rk n (cx n) = 0 := by
  rw [cx, ← rkEquiv_val, Equiv.apply_symm_apply]

theorem rk_cy (n : ℕ) : rk n (cy n) = 2 ^ n - 1 := by
  rw [cy, ← rkEquiv_val, Equiv.apply_symm_apply]

/-- The corner matrix unit `E_{0, 2ⁿ-1}` of `T_{2ⁿ}(ℚ)`. -/
noncomputable def corner (n : ℕ) : Tri n :=
  ⟨Matrix.single (cx n) (cy n) (1 : ℚ), by
    intro i j hij
    refine Matrix.single_apply_of_ne _ _ _ _ _ ?_
    rintro ⟨rfl, -⟩
    rw [rk_cx] at hij
    omega⟩

theorem corner_band (n : ℕ) : Band (2 ^ n - 1) (corner n) := by
  intro x y h
  by_cases hxy : cx n = x ∧ cy n = y
  · obtain ⟨rfl, rfl⟩ := hxy
    rw [rk_cx, rk_cy]
    omega
  · exact absurd (Matrix.single_apply_of_ne _ _ _ _ _ hxy) h

theorem corner_ne_zero (n : ℕ) : corner n ≠ 0 := by
  intro h
  have := congrFun (congrFun (congrArg Subtype.val h) (cx n)) (cy n)
  change Matrix.single (cx n) (cy n) (1 : ℚ) (cx n) (cy n) = 0 at this
  rw [Matrix.single_apply_same] at this
  exact one_ne_zero this

theorem bandIdeal_ne_bot (n : ℕ) : bandIdeal (2 ^ n - 1) ≠ ⊥ := by
  intro h
  have hmem : ι n (corner n) ∈ bandIdeal (2 ^ n - 1) :=
    mem_bandIdeal.mpr ⟨n, corner n, rfl, corner_band n⟩
  rw [h, TwoSidedIdeal.mem_bot] at hmem
  exact corner_ne_zero n (ι_injective n (hmem.trans (map_zero _).symm))

theorem not_mem_bandIdeal {f : R_181} (hf : f ≠ 0) :
    ∃ n, f ∉ bandIdeal (2 ^ n - 1) := by
  obtain ⟨m, A, rfl⟩ := exists_ι f
  refine ⟨m + 1, fun hmem => ?_⟩
  obtain ⟨k, B, hAB, hB⟩ := mem_bandIdeal.mp hmem
  have hEq : triHom m (max m k) (le_max_left _ _) A = triHom k (max m k) (le_max_right _ _) B :=
    ι_injective (max m k) (by rw [ι_triHom, ι_triHom]; exact hAB)
  have hA0 : A ≠ 0 := fun h => hf (by rw [h, map_zero])
  have hA'0 : triHom m (max m k) (le_max_left _ _) A ≠ 0 := fun h =>
    hA0 (triHom_injective m _ _ (h.trans (map_zero _).symm))
  have hnar := (narrow_two_pow A).triHom (max m k) (le_max_left _ _)
  have hband := hB.triHom (max m k) (le_max_right _ _)
  rw [← hEq] at hband
  obtain ⟨x, y, hxy⟩ : ∃ x y, ((triHom m (max m k) (le_max_left _ _) A : Tri (max m k)) :
      Mat (max m k)) x y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hA'0 (Subtype.ext (Matrix.ext hcon))
  have h1 := hnar x y hxy
  have h2 := hband x y hxy
  have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have := Nat.one_le_two_pow (n := m)
  omega

end R_181

/-- `PROP_000178` fails for `RING_000181`: the ideals `J_{2ⁿ-1}` (matrices supported at distance
`≥ 2ⁿ - 1` from the diagonal) are nonzero, and `⋂ₙ Jₙ = 0`. -/
@[dart_ring_property]
theorem not_P_178_R_181 : ¬ P_178 R_181 :=
  SubdirectlyIrreducibleChain.not_P_178 (fun n => R_181.bandIdeal (2 ^ n - 1))
    R_181.bandIdeal_ne_bot (fun _ hf => R_181.not_mem_bandIdeal hf)

end DartLean
