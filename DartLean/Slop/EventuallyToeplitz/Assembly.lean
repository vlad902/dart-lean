module

public import DartLean.Slop.EventuallyToeplitz.FreeShift
public import DartLean.Slop.EventuallyToeplitz.Theorem54
public import DartLean.Slop.EventuallyToeplitz.ShiftCorner
public import DartLean.Slop.EventuallyToeplitz.ScalarCase
public import DartLean.Slop.EventuallyToeplitz.Main

@[expose] public section

namespace DartLean

namespace Ster2014

universe u v

/-! # Stage 8: assembly — `Mₙ(R_83)` is clean

Stage **S8**.  J. Šter, *The clean property is not a Morita invariant*, J. Algebra
**420** (2014) 15–38, **Theorem 6.2**, "conversely" half (pp. 34–37), in the K-theory-free form
explained at the end of this comment:

* `isClean_matrix_sub` (general): if `R` is a clean `F`-algebra with `R ≅ R^{n+1}` then
  `Mₙ(S(R, F))` is clean — non-scalar symbol: Theorem 5.4 (S5); scalar symbol `c · Iₙ`: the cut
  (S5) reduces to the Toeplitz corners, which are the image of `toepS c · Iₙ` under the unital map
  `S → fSf` (S6), and that is clean by the scalar case (S7b).
* `P_52_matrix_R_83'`: instantiate at `R = C` (S2: `C` clean; S3: `C ≅ C^{n+1}`).

## Why no K-theory or separativity is needed

Šter's "if" direction uses `K₀`, the connecting map `∂ : K₁(S/I) → K₀(I)`, separativity
(Ara–Goodearl–O'Meara–Pardo, *Separative cancellation for projective modules over exchange rings*,
Israel J. Math. 105 (1998) 105–137, Prop. 2.2, Thm 4.2) and Perera's unit-lifting theorem
(F. Perera, *Lifting units modulo exchange ideals and C\*-algebras with real rank zero*,
J. reine angew. Math. 522 (2000) 51–62, Thm 2.4 = Šter's Thm 2.2) **only** through Prop. 4.4
(lifting `α ∈ GL_k(F((X)))` to `GL_k(S)` iff `σ(det α) = 0`), and only twice:

1. **Theorem 5.4** lifts matrices with `det μ' = 1` (Cases 1.1, 1.2, 2).  A determinant-one matrix
   over a field is a product of transvections, and transvections lift along *any* surjection.
   This is already `SterT54.exists_isUnit_map_eq_of_det_eq_one` (`LiftSL.lean`),
   stated for an arbitrary ring `R ↠ K`.  So Thm 5.4 needs only `R` clean.
2. **Theorem 6.2 / Prop. 6.1** need a unit `u₀ ∈ U(S(C, F))` with `ψ(u₀) = X^{−n}`, `h(u₀) = n+1`.
   By the block-triangular criterion (S4), a matrix `[[K, 0], [0, shift]]` with `K : C → C^{n+1}`
   is such a unit iff `K` is an isomorphism.  So all that is needed is **`C_C ≅ C_C^{n+1}`**, an
   explicit construction in `End_F(V)` (S3).  (Šter's `u = u₀^k` is only used via its block
   shape, which we get directly from `R^k ≅ R^{(n+1)k}`.)

Consequently Props. 3.3–3.5, 4.1–4.4, 6.1, Lemma 2.3 and Perera's theorem are all bypassed.

**Fredholm-index approach (assessment).**  The index argument of `FreeRank.lean` /
`SterSShiftUnit.lean` is an *obstruction* (it proves `C^a ≅ C^b ⇒ n ∣ a − b`, hence the "only if"
half, `not_P_52_R_83`).  The "if" half needs *existence* of units, which no index computation
supplies; Perera's theorem is an existence theorem.  What replaces it is the converse of
`SterS.nonempty_linearEquiv_of_rowsVanish_sub_shiftUp` (a module isomorphism `R^k ≅ R^{k+m}`
*builds* the unit, S4) plus an explicit `C ≅ C^{n+1}` (S3).  So Fredholm indices are not used,
but the same elementary philosophy removes the K₀/separativity machinery entirely.

Byproducts: Theorem 5.4 holds for every clean base `R` (separativity unnecessary), and the "if"
half of Theorem 6.2 holds for any clean `F`-algebra `R` with `R ≅ R^{n+1}` (no `K₀` hypothesis).
-/

open SterS SterT54 P53

/-- Clean elements map to clean elements under unital ring maps. -/
theorem isCleanElem_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {x : R}
    (hx : IsCleanElem x) : IsCleanElem (f x) := by
  obtain ⟨e, u, he, hu, rfl⟩ := hx
  exact ⟨f e, f u, he.map f, hu.map f, map_add f e u⟩

/-- **Šter 2014, Theorem 6.2 ("if" half, `k = n`), K-theory-free form**: if `R` is a clean
`F`-algebra with `R ≅ R^{n+1}` as right `R`-modules, then `Mₙ(S(R, F))` is clean. -/
theorem isClean_matrix_sub {R : Type u} [Ring R] [Nontrivial R] {F : Type v} [Field F]
    [Algebra F R] (hR : IsClean R) {n : ℕ} (a b : Fin (n + 1) → R)
    (hab : ∀ i j, a i * b j = if i = j then 1 else 0) (hba : ∑ i, b i * a i = 1) :
    IsClean (Matrix (Fin n) (Fin n) ↥(sub R F)) := by
  intro B
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 1, IsIdempotentElem.zero, isUnit_one, Subsingleton.elim _ _⟩
  by_cases hsc : ∃ c, B.map (symbol R F) = Matrix.scalar (Fin n) c
  · obtain ⟨c, hc⟩ := hsc
    refine cut_clean' hR hn B fun h => ?_
    obtain ⟨Φ, hΦ⟩ := exists_shiftCornerHom (A := R) (F := F) h
    have key : (Matrix.of fun i j => cornerToep (A := R) h (symbol R F (B i j))) =
        Φ.mapMatrix (Matrix.scalar (Fin n) (toepS c)) := by
      ext i j
      have hij := congrFun (congrFun hc i) j
      rw [Matrix.map_apply] at hij
      rw [Matrix.of_apply, hij, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.scalar_apply,
        Matrix.scalar_apply]
      by_cases h' : i = j
      · subst h'
        simp [hΦ]
      · simp [Matrix.diagonal_apply_ne _ h', cornerToep_zero]
    rw [key]
    exact isCleanElem_map _ (isCleanElem_scalar_toepS hR a b hab hba c)
  · push Not at hsc
    exact DartLean.SterT54.isCleanElem_of_not_scalar_of_isClean hR n B hsc

/-- **Šter 2014, Theorem 6.2 ("if", `k = n`)**: `Mₙ(R_83)` is clean — the statement of
`P_52_matrix_R_83` in `Rings/R_83/MatrixClean.lean`. -/
theorem P_52_matrix_R_83' (prm : R_83.Param.{u}) :
    P_52 (Matrix (Fin prm.n) (Fin prm.n) (R_83 prm)) := by
  obtain ⟨a, b, hab, hba⟩ := exists_C_iso_pow_succ (F_83 prm) (F'_83 prm)
  have key := isClean_matrix_sub (F := F_83 prm) (isClean_C (F_83 prm) (F'_83 prm)) a b hab hba
  have hn : Module.finrank (F_83 prm) (F'_83 prm) = prm.n :=
    Module.finrank_eq_of_rank_eq prm.rank_eq
  have hgen : ∀ m, Module.finrank (F_83 prm) (F'_83 prm) = m →
      IsClean (Matrix (Fin m) (Fin m) ↥(sub (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm))) := by
    rintro m rfl
    exact key
  exact hgen _ hn

end Ster2014

end DartLean
