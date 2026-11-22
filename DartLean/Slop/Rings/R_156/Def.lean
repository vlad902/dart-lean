module

public import DartLean.Slop.PI.CyclicAlgebra
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.CharP.Algebra
public import DartLean.Attributes

@[expose] public section

namespace DartLean

open Polynomial

/-! # `RING_000156` — the cyclic division algebra `(K/ℚ, σ, 2)` of degree 3

DART's description, verbatim:

> Let `K` be the unique cubic subextension of `ℚ(ζ₇)`.  Let `σ` be a generator of the Galois
> group (of order `3`) for `K/ℚ`.  Define the ring `R` by adjoining an indeterminate `x` to `K`
> with the relations `x k x⁻¹ = σ k` for all `k ∈ K` and `x³ = 2`.  This is a central simple `ℚ`
> algebra with Brauer group of order `3`.

(Notes: *"Central simple `ℚ` division algebra."*  `PROP_000001` commutative **false**,
`PROP_000002` division ring **true**, `PROP_000162` anti-automorphic **false**.)

## How `K` is presented here

`K = ℚ(ζ₇ + ζ₇⁻¹)`, the real cubic subfield of `ℚ(ζ₇)`, is presented as
`AdjoinRoot (X³ + X² − 2X − 1)`.  `X³ + X² − 2X − 1` really is the minimal polynomial of
`ζ₇ + ζ₇⁻¹`: `isRoot_f156_of_isPrimitiveRoot` below checks `(ζ + ζ⁻¹)³ + (ζ + ζ⁻¹)² −
2(ζ + ζ⁻¹) − 1 = 0` for any primitive 7th root of unity, and the polynomial is irreducible over
`ℚ` (`f156_irreducible`), so `AdjoinRoot` of it is *the* cubic subfield — `ℚ(ζ₇)/ℚ` is cyclic of
degree `6`, hence has exactly one cubic subextension.

## `σ`

`σ` is the ℚ-algebra map `τ ↦ τ² − 2` (which is `ζ₇ + ζ₇⁻¹ ↦ ζ₇² + ζ₇⁻²`, i.e. the restriction of
`ζ₇ ↦ ζ₇²`).  It satisfies `σ³ = id` (`σ156A_cube`) and `σ ≠ id` (`σ156_ne_id`), so it has order
exactly `3` and therefore *generates* `Gal(K/ℚ)`, as DART requires.  Independently of any Galois
theory, its **fixed field is exactly `ℚ`** (`σ156_fixed_iff`), which is the form in which
"generator" is actually used downstream.

DART's "a generator" also allows `σ²`, which gives `R_156ᵐᵒᵖ` — not isomorphic to `R_156`
(`not_P_162_R_156`) — but every DART cell for this ring is left/right symmetric, so nothing
depends on the choice.

## The ring

`R_156 = Cyclic3 K156 σ156 2 = K ⊕ K x ⊕ K x²` with `x c = σ(c) x` and `x³ = 2`; see
`DartLean/Slop/PI/CyclicAlgebra.lean`.  That file also carries the division-ring criterion; the
verification that `2` is not a norm from `K` (so that `R_156` really is a division ring) is in
`DartLean/Slop/Rings/R_156/Properties.lean`.

Also proved here: coordinates in the `ℚ`-basis `1, τ, τ²` exist and are unique (`exists_coords`,
`coords_unique`); `σ` in coordinates (`σ156_coords`); the fixed field of `σ` is `ℚ`
(`σ156_fixed_iff`); `dim_ℚ K = 3` and `dim_ℚ R_156 = 9` (`finrank_K156`, `finrank_R_156`); and
**`R_156` is central over `ℚ`** (`R_156_mem_center_iff`).  With `P_2_R_156` (division ring, hence
simple) that is exactly DART's "central simple `ℚ` algebra" of degree 3.

`PROP_000162` (no anti-automorphism) is `not_P_162_R_156` in
`DartLean/Slop/Rings/R_156/P_162.lean`.
-/

/-- `x³ + x² − 2x − 1` over `ℤ`, the minimal polynomial of `ζ₇ + ζ₇⁻¹`. -/
noncomputable def f156Z : ℤ[X] := X ^ 3 + X ^ 2 - 2 * X - 1

/-- `x³ + x² − 2x − 1` over `ℚ`, the minimal polynomial of `ζ₇ + ζ₇⁻¹`. -/
noncomputable def f156 : ℚ[X] := X ^ 3 + X ^ 2 - 2 * X - 1

theorem f156Z_monic : f156Z.Monic := by
  unfold f156Z; monicity!

@[simp] theorem f156Z_coeff_zero : f156Z.coeff 0 = -1 := by
  simp [f156Z]

theorem map_f156Z : f156Z.map (Int.castRingHom ℚ) = f156 := by
  simp [f156Z, f156]

theorem f156_natDegree : f156.natDegree = 3 := by
  unfold f156; compute_degree!

/-- **Faithfulness check**: `ζ₇ + ζ₇⁻¹` is a root of `x³ + x² − 2x − 1`, in any field containing a
primitive 7th root of unity.  (Uses only `1 + ζ + ⋯ + ζ⁶ = 0`.) -/
theorem isRoot_f156_of_isPrimitiveRoot {L : Type*} [Field L] {ζ : L}
    (h : IsPrimitiveRoot ζ 7) :
    (ζ + ζ⁻¹) ^ 3 + (ζ + ζ⁻¹) ^ 2 - 2 * (ζ + ζ⁻¹) - 1 = 0 := by
  have hζ0 : ζ ≠ 0 := h.ne_zero (by norm_num)
  have h7 : ζ ^ 7 = 1 := h.pow_eq_one
  have hgeom : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := by
    have hne : ζ - 1 ≠ 0 := sub_ne_zero.mpr (h.ne_one (by norm_num))
    have : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6) = 0 := by
      linear_combination h7
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hne
    · exact h'
  have hinv : ζ⁻¹ = ζ ^ 6 := inv_eq_of_mul_eq_one_right (by linear_combination h7)
  rw [hinv]
  linear_combination (ζ ^ 12 - ζ ^ 11 + 3 * ζ ^ 7 - 2 * ζ ^ 6 - ζ ^ 4 + 3 * ζ ^ 2 - ζ - 1) * hgeom

/-- No rational root: by the integral root theorem a root would be `±1`, and neither works. -/
theorem f156_no_root (r : ℚ) : ¬ f156.IsRoot r := by
  intro hr
  have h0 : Polynomial.aeval r f156Z = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    have : (algebraMap ℤ ℚ) = Int.castRingHom ℚ := rfl
    rw [this, map_f156Z]
    exact hr
  obtain ⟨s, hs, hdvd⟩ := exists_integer_of_is_root_of_monic f156Z_monic h0
  rw [f156Z_coeff_zero] at hdvd
  have hunit : s = 1 ∨ s = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one (dvd_neg.mp hdvd))
  rcases hunit with rfl | rfl <;> rw [hs] at hr <;>
    · simp only [f156, IsRoot, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_one,
        eval_ofNat] at hr
      norm_num at hr

theorem f156_irreducible : Irreducible f156 :=
  Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by simp [f156_natDegree]) f156_no_root

instance : Fact (Irreducible f156) := ⟨f156_irreducible⟩

/-- `K₁₅₆ = ℚ(ζ₇ + ζ₇⁻¹)`, the unique cubic subextension of `ℚ(ζ₇)`. -/
abbrev K156 : Type := AdjoinRoot f156

instance : CharZero (AdjoinRoot f156) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot f156)).injective

/-- `τ = ζ₇ + ζ₇⁻¹`, the distinguished generator of `K₁₅₆` over `ℚ`. -/
noncomputable def τ156 : K156 := AdjoinRoot.root f156

theorem τ156_cubic : τ156 ^ 3 + τ156 ^ 2 - 2 * τ156 - 1 = 0 := by
  have h : Polynomial.aeval τ156 f156 = 0 := by
    unfold τ156; exact AdjoinRoot.eval₂_root f156
  simpa only [f156, map_add, map_sub, map_pow, map_mul, map_one, map_ofNat, aeval_X] using h

theorem σ156_aux : Polynomial.aeval (τ156 ^ 2 - 2) f156 = 0 := by
  simp only [f156, map_sub, map_add, map_pow, map_mul, map_one, map_ofNat, aeval_X]
  linear_combination (τ156 ^ 3 - τ156 ^ 2 - 2 * τ156 + 1) * τ156_cubic

/-- `σ`, as a `ℚ`-algebra endomorphism: `τ ↦ τ² − 2`, i.e. `ζ₇ + ζ₇⁻¹ ↦ ζ₇² + ζ₇⁻²`. -/
noncomputable def σ156A : K156 →ₐ[ℚ] K156 :=
  AdjoinRoot.liftAlgHom f156 (Algebra.ofId ℚ K156) (τ156 ^ 2 - 2)
    (by change Polynomial.aeval (τ156 ^ 2 - 2) f156 = 0; exact σ156_aux)

@[simp] theorem σ156A_τ : σ156A τ156 = τ156 ^ 2 - 2 :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem σ156A_cube (a : K156) : σ156A (σ156A (σ156A a)) = a := by
  have key : σ156A.comp (σ156A.comp σ156A) = AlgHom.id ℚ K156 := by
    apply AdjoinRoot.algHom_ext
    change σ156A (σ156A (σ156A τ156)) = τ156
    simp only [σ156A_τ, map_sub, map_pow, map_ofNat]
    linear_combination (τ156 ^ 5 - τ156 ^ 4 - 5 * τ156 ^ 3 + 4 * τ156 ^ 2 + 5 * τ156 - 2) *
      τ156_cubic
  exact congrArg (fun g : K156 →ₐ[ℚ] K156 => g a) key

/-- `σ`, as a ring endomorphism of `K₁₅₆`. -/
noncomputable def σ156 : K156 →+* K156 := σ156A.toRingHom

@[simp] theorem σ156_apply (a : K156) : σ156 a = σ156A a := rfl

instance : IsCubeId σ156 := ⟨σ156A_cube⟩

instance : IsCyclic3 K156 σ156 (2 : K156) where
  toIsCubeId := inferInstance
  σ_u := map_ofNat σ156 2

/-- `σ ≠ id`, so (its order divides `3` and is not `1`, hence is `3`, so) `σ` generates
`Gal(K₁₅₆/ℚ)` — this is DART's "`σ` a generator of the Galois group (of order 3)". -/
theorem σ156_ne_id : σ156 τ156 ≠ τ156 := by
  intro h
  simp only [σ156_apply, σ156A_τ] at h
  -- `τ² − τ − 2 = 0`, i.e. `(τ − 2)(τ + 1) = 0`
  have hfac : (τ156 - 2) * (τ156 + 1) = 0 := by linear_combination h
  have hc := τ156_cubic
  rcases mul_eq_zero.mp hfac with h' | h'
  · have hτ : τ156 = 2 := sub_eq_zero.mp h'
    rw [hτ] at hc
    norm_num at hc
  · have hτ : τ156 = -1 := by linear_combination h'
    rw [hτ] at hc
    norm_num at hc

/-- **`RING_000156`** — the degree-3 cyclic algebra `(K/ℚ, σ, 2)`, `K = ℚ(ζ₇ + ζ₇⁻¹)`. -/
@[implicit_reducible]
noncomputable def R_156 : Type := Cyclic3 K156 σ156 2

noncomputable instance : Ring R_156 := inferInstanceAs (Ring (Cyclic3 K156 σ156 2))

instance : Nontrivial R_156 := inferInstanceAs (Nontrivial (Cyclic3 K156 σ156 2))

noncomputable instance : Module K156 R_156 :=
  inferInstanceAs (Module K156 (Cyclic3 K156 σ156 2))

/-! ### Coordinates in `K₁₅₆` -/

private noncomputable def coordSpan : Submodule ℚ K156 where
  carrier := {μ | ∃ a b c : ℚ, μ = algebraMap ℚ K156 a + algebraMap ℚ K156 b * τ156
    + algebraMap ℚ K156 c * τ156 ^ 2}
  add_mem' := by
    rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
    exact ⟨a + a', b + b', c + c', by simp only [map_add]; ring⟩
  zero_mem' := ⟨0, 0, 0, by simp⟩
  smul_mem' := by
    rintro r _ ⟨a, b, c, rfl⟩
    refine ⟨r * a, r * b, r * c, ?_⟩
    simp only [map_mul, Algebra.smul_def]
    rw [Algebra.commutes]; ring_nf; with_unfolding_all rfl

private theorem τ156_pow_mem : ∀ n : ℕ, τ156 ^ n ∈ coordSpan := by
  intro n
  induction n with
  | zero => exact ⟨1, 0, 0, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, c, hn⟩ := ih
    refine ⟨c, a + 2 * c, b - c, ?_⟩
    rw [pow_succ, hn]
    simp only [map_add, map_sub, map_mul, map_ofNat]
    linear_combination (algebraMap ℚ K156 c) * τ156_cubic

private theorem aeval_mem_coordSpan (p : ℚ[X]) : Polynomial.aeval τ156 p ∈ coordSpan := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact coordSpan.add_mem hp hq
  | monomial n r =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    exact coordSpan.smul_mem r (τ156_pow_mem n)

theorem exists_coords (μ : K156) :
    ∃ a b c : ℚ, μ = algebraMap ℚ K156 a + algebraMap ℚ K156 b * τ156
      + algebraMap ℚ K156 c * τ156 ^ 2 := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective (g := f156) μ
  rw [show AdjoinRoot.mk f156 p = Polynomial.aeval τ156 p from (AdjoinRoot.aeval_eq p).symm]
  exact aeval_mem_coordSpan p

/-! ### The norm form -/

theorem σ156_algebraMap (q : ℚ) : σ156 (algebraMap ℚ K156 q) = algebraMap ℚ K156 q :=
  σ156A.commutes q

theorem σ156_τ : σ156 τ156 = τ156 ^ 2 - 2 := σ156A_τ

theorem σ156_coords (a b c : ℚ) :
    σ156 (algebraMap ℚ K156 a + algebraMap ℚ K156 b * τ156 + algebraMap ℚ K156 c * τ156 ^ 2)
      = algebraMap ℚ K156 (a - 2 * b + 3 * c) + algebraMap ℚ K156 (-c) * τ156
        + algebraMap ℚ K156 (b - c) * τ156 ^ 2 := by
  simp only [map_add, map_mul, map_pow, σ156_algebraMap, σ156_τ, map_sub, map_neg, map_ofNat]
  linear_combination (algebraMap ℚ K156 c * (τ156 - 1)) * τ156_cubic


/-! ### Uniqueness of coordinates, and the fixed field of `σ` -/

theorem coords_unique {a b c : ℚ}
    (h : algebraMap ℚ K156 a + algebraMap ℚ K156 b * τ156 + algebraMap ℚ K156 c * τ156 ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  set p : ℚ[X] := C a + C b * X + C c * X ^ 2 with hp
  have hzero : AdjoinRoot.mk f156 p = 0 := by
    rw [← AdjoinRoot.aeval_eq p, show AdjoinRoot.root f156 = τ156 from rfl]
    simp only [hp, map_add, map_mul, map_pow, aeval_C, aeval_X]; exact h
  have hdvd : f156 ∣ p := (AdjoinRoot.mk_eq_zero).mp hzero
  have hdeg : p.degree < f156.degree := by
    have h3 : f156.degree = 3 := by
      rw [Polynomial.degree_eq_natDegree f156_irreducible.ne_zero, f156_natDegree]; rfl
    rw [h3, hp]
    have hle : (C a + C b * X + C c * X ^ 2 : ℚ[X]).degree ≤ (2 : ℕ) := by
      compute_degree
      norm_num
    exact lt_of_le_of_lt hle (by decide)
  have hp0 : p = 0 := by
    by_contra hne
    exact absurd (Polynomial.degree_le_of_dvd hdvd hne) (not_le.mpr hdeg)
  refine ⟨?_, ?_, ?_⟩
  · simpa [hp] using congrArg (fun q : ℚ[X] => q.coeff 0) hp0
  · simpa [hp, Polynomial.coeff_C] using congrArg (fun q : ℚ[X] => q.coeff 1) hp0
  · simpa [hp, Polynomial.coeff_C] using congrArg (fun q : ℚ[X] => q.coeff 2) hp0

/-- **The fixed field of `σ` is `ℚ`.**  (Elementary: in coordinates `σ` fixes `a + bτ + cτ²` iff
`−c = b` and `b − c = c`, forcing `b = c = 0`.) -/
theorem σ156_fixed_iff (μ : K156) :
    σ156 μ = μ ↔ ∃ q : ℚ, μ = algebraMap ℚ K156 q := by
  constructor
  · intro h
    obtain ⟨a, b, c, rfl⟩ := exists_coords μ
    rw [σ156_coords] at h
    have h0 : algebraMap ℚ K156 ((a - 2 * b + 3 * c) - a) +
        algebraMap ℚ K156 (-c - b) * τ156 + algebraMap ℚ K156 ((b - c) - c) * τ156 ^ 2 = 0 := by
      simp only [map_sub, map_add, map_mul, map_neg, map_ofNat] at h ⊢
      linear_combination h
    obtain ⟨-, h2, h3⟩ := coords_unique h0
    have hb : b = 0 := by linarith [h2, h3]
    have hc : c = 0 := by linarith [h2, h3]
    exact ⟨a, by rw [hb, hc]; simp⟩
  · rintro ⟨q, rfl⟩
    exact σ156_algebraMap q

/-! ### Dimensions -/

noncomputable instance : Module ℚ R_156 := inferInstanceAs (Module ℚ (Fin 3 → K156))

instance : IsScalarTower ℚ K156 R_156 :=
  inferInstanceAs (IsScalarTower ℚ K156 (Fin 3 → K156))

theorem finrank_K156 : Module.finrank ℚ K156 = 3 := by
  rw [(AdjoinRoot.powerBasis (f156_irreducible.ne_zero)).finrank,
    AdjoinRoot.powerBasis_dim, f156_natDegree]

/-- `dim_ℚ R_156 = 9`: `R_156` is a central simple `ℚ`-algebra of degree `3`, as DART says. -/
theorem finrank_R_156 : Module.finrank ℚ R_156 = 9 := by
  rw [← Module.finrank_mul_finrank ℚ K156 R_156, finrank_K156]
  rw [show Module.finrank K156 R_156 = Module.finrank K156 (Cyclic3 K156 σ156 2) from rfl,
    Cyclic3.finrank_eq_three]

/-! ### The centre -/

/-- **`R_156` is central over `ℚ`**: its centre is exactly the image of `ℚ`. -/
theorem R_156_mem_center_iff (a : R_156) :
    a ∈ Set.center R_156 ↔ ∃ q : ℚ, a = Cyclic3.ι (algebraMap ℚ K156 q) := by
  have hσ : ∃ c : K156, σ156 c ≠ c := ⟨τ156, σ156_ne_id⟩
  have hσ2 : ∃ c : K156, σ156 (σ156 c) ≠ c := by
    refine ⟨τ156, fun h => σ156_ne_id ?_⟩
    have h2 : σ156 (σ156 (σ156 τ156)) = σ156 τ156 := congrArg σ156 h
    rw [IsCubeId.σ_cube] at h2
    exact h2.symm
  constructor
  · intro hmem
    obtain ⟨c, hc, rfl⟩ := (Cyclic3.mem_center_iff' hσ hσ2 a).mp hmem
    obtain ⟨q, rfl⟩ := (σ156_fixed_iff c).mp hc
    exact ⟨q, rfl⟩
  · rintro ⟨q, rfl⟩
    exact (Cyclic3.mem_center_iff' hσ hσ2 _).mpr ⟨algebraMap ℚ K156 q, σ156_algebraMap q, rfl⟩

/-- `x` is a unit in `R_156`, so DART's own form of the defining relation, `x k x⁻¹ = σ k`,
holds literally (combine with `Cyclic3.x_mul_ι : x * ι c = ι (σ c) * x`). -/
theorem R_156_isUnit_x : IsUnit (Cyclic3.x : R_156) :=
  Cyclic3.isUnit_x (by norm_num)

/-- `R_156` is not commutative (`PROP_000001` is **false**, as DART records): `x` and `τ` do not
commute, because `σ τ ≠ τ`. -/
theorem R_156_not_commutative : ¬ ∀ a b : R_156, a * b = b * a :=
  Cyclic3.not_commutative ⟨τ156, σ156_ne_id⟩

attribute [dart_ring] R_156

end DartLean
