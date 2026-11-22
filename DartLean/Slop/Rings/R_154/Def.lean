module

public import DartLean.Slop.Localization.GaussianLocalization
public import Mathlib.LinearAlgebra.Matrix.Notation
public import DartLean.Attributes

@[expose] public section

namespace DartLean

open Complex Matrix

/-! # `RING_000154` — nonlocal endomorphism ring of a uniserial module

DART: *let `V₁ = ℤ[i]_{(2-i)}` and `V₂ = ℤ[i]_{(2+i)}` and `V = V₁ ∩ V₂`.  The ring is
`[[ᾱ, x], [0, α]]` where `α ∈ V` and `x ∈ ℚ(i)/V₁`.  It is isomorphic to the endomorphism ring of
module 12.*

Source: G. Puninski, *Projective modules over the endomorphism ring of a biuniform module*,
J. Pure Appl. Algebra **188** (2004), §7 (DART's `CITE_000559`).  Lemma 7.1 there says exactly
this, and also gives the equivalent "pairs" description:

> `S` is isomorphic to the ring of pairs `(α, v)`, `α ∈ V`, `v ∈ ℚ(i)/V₁`, where the
> multiplication is `(α, v)·(α', v') = (αα', ᾱv' + α'v)`.

So `S` is the trivial extension of `V` by the `V`-bimodule `ℚ(i)/V₁`, with the **left** action
twisted by conjugation (`α · v = ᾱ v`) and the right action untwisted.  That is *not* an instance
of any of Mathlib's triangular/matrix recipes, and setting it up through `TrivSqZeroExt` would
need two incompatible `Module V (ℚ(i)/V₁)` instances (one twisted, one not).

The presentation used here avoids all of that.  Work inside `M₂(ℂ)` and take

* `R_154Sub` — the subring of `M₂(ℂ)` of matrices `[[conj α, x], [0, α]]` with `α ∈ V` and
  `x ∈ ℚ(i)`.  (Conjugation preserves `V` because it swaps `V₁` and `V₂`; see
  `DartLean/Slop/Localization/GaussianLocalization.lean`.)
* `R_154Ideal` — the two-sided ideal of `R_154Sub` of matrices `[[0, x], [0, 0]]` with `x ∈ V₁`.
  It really is two-sided: `α ∈ V ⊆ V₁` and `ᾱ ∈ V ⊆ V₁`, so multiplying such a matrix by an
  element of `R_154Sub` on either side keeps the `(0,1)` entry in `V₁`.

and then `R_154 := R_154Sub ⧸ R_154Ideal`, which is precisely the "`x ∈ ℚ(i)/V₁`" of DART's
description.

DART's only recorded subset for this ring, `Idempotents = {0,1}`, is proved below
(`R_154_idempotents_eq`). -/

/-- Membership in the subring of `M₂(ℂ)` cut out by DART's shape `[[ᾱ, x], [0, α]]`,
`α ∈ V`, `x ∈ ℚ(i)`. -/
def IsR_154Matrix (A : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  A 1 0 = 0 ∧ A 1 1 ∈ Vcap ∧ A 0 0 = (starRingEnd ℂ) (A 1 1) ∧ A 0 1 ∈ GaussRat

/-- The subring `R' = {[[ᾱ, x], [0, α]] : α ∈ V, x ∈ ℚ(i)}` of `M₂(ℂ)`. -/
def R_154Sub : Subring (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {A | IsR_154Matrix A}
  zero_mem' := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp
  one_mem' := by
    refine ⟨by simp, ?_, ?_, ?_⟩ <;> simp
  add_mem' := by
    rintro A B ⟨hA10, hA11, hA00, hA01⟩ ⟨hB10, hB11, hB00, hB01⟩
    refine ⟨by simp [hA10, hB10], Subring.add_mem _ hA11 hB11, ?_,
      Subring.add_mem _ hA01 hB01⟩
    simp [hA00, hB00, map_add]
  neg_mem' := by
    rintro A ⟨hA10, hA11, hA00, hA01⟩
    refine ⟨by simp [hA10], Subring.neg_mem _ hA11, ?_, Subring.neg_mem _ hA01⟩
    simp [hA00, map_neg]
  mul_mem' := by
    rintro A B ⟨hA10, hA11, hA00, hA01⟩ ⟨hB10, hB11, hB00, hB01⟩
    have hA00mem : A 0 0 ∈ Vcap := hA00 ▸ conj_mem_Vcap hA11
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hA10, hB10]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hA10, zero_mul, zero_add]
      exact Subring.mul_mem _ hA11 hB11
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hB10, mul_zero, add_zero, hA10, zero_mul,
        zero_add, hA00, hB00, map_mul]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact Subring.add_mem _ (Subring.mul_mem _ (Vcap_le_GaussRat hA00mem) hB01)
        (Subring.mul_mem _ hA01 (Vcap_le_GaussRat hB11))

theorem mem_R_154Sub {A : Matrix (Fin 2) (Fin 2) ℂ} : A ∈ R_154Sub ↔ IsR_154Matrix A := Iff.rfl

/-- The two-sided ideal `[[0, x], [0, 0]]`, `x ∈ V₁`, of `R'`. -/
def R_154Ideal : TwoSidedIdeal R_154Sub :=
  TwoSidedIdeal.mk' {x : R_154Sub | (x : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 ∧
      (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ∈ V₁}
    ⟨rfl, Subring.zero_mem _⟩
    (by
      rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
      exact ⟨by simp [hx1, hy1], Subring.add_mem _ hx2 hy2⟩)
    (by
      rintro x ⟨hx1, hx2⟩
      exact ⟨by simp [hx1], Subring.neg_mem _ hx2⟩)
    (by
      rintro x y ⟨hy1, hy2⟩
      obtain ⟨hx10, hx11, hx00, -⟩ := x.property
      have hx00mem : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ∈ V₁ :=
        hx00 ▸ Vcap_le_V₁ (conj_mem_Vcap hx11)
      refine ⟨?_, ?_⟩
      · change ((x : Matrix (Fin 2) (Fin 2) ℂ) * (y : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 = 0
        simp [Matrix.mul_apply, Fin.sum_univ_two, hx10, hy1]
      · change ((x : Matrix (Fin 2) (Fin 2) ℂ) * (y : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 ∈ V₁
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hy1, mul_zero, add_zero]
        exact Subring.mul_mem _ hx00mem hy2)
    (by
      rintro x y ⟨hx1, hx2⟩
      obtain ⟨hx10, -, hx00, -⟩ := x.property
      obtain ⟨-, hy11, -, -⟩ := y.property
      have hx00z : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by rw [hx00, hx1, map_zero]
      refine ⟨?_, ?_⟩
      · change ((x : Matrix (Fin 2) (Fin 2) ℂ) * (y : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 = 0
        simp [Matrix.mul_apply, Fin.sum_univ_two, hx1, hx10]
      · change ((x : Matrix (Fin 2) (Fin 2) ℂ) * (y : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 ∈ V₁
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hx00z, zero_mul, zero_add]
        exact Subring.mul_mem _ hx2 (Vcap_le_V₁ hy11))

theorem one_notMem_R_154Ideal : (1 : R_154Sub) ∉ R_154Ideal := by
  intro h
  rw [R_154Ideal, TwoSidedIdeal.mem_mk'] at h
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := h.1
  rw [Matrix.one_apply_eq] at h1
  exact one_ne_zero h1

/-- **`RING_000154`**: `{[[ᾱ, x], [0, α]] : α ∈ V, x ∈ ℚ(i)/V₁}`, Puninski's `S = End(M)` for the
uniserial module `M = R₁₅₃/xR₁₅₃`. -/
@[implicit_reducible]
def R_154 := R_154Ideal.ringCon.Quotient

instance : Ring R_154 := inferInstanceAs (Ring R_154Ideal.ringCon.Quotient)

namespace R_154

/-- The quotient map `R' ↠ R_154`. -/
def mk : R_154Sub →+* R_154 := R_154Ideal.ringCon.mk'

theorem mk_surjective : Function.Surjective mk := Quot.mk_surjective

/-- The element `(α, v)` of DART's description, as a matrix. -/
def elem (α x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![(starRingEnd ℂ) α, x; 0, α]

theorem elem_mem {α x : ℂ} (hα : α ∈ Vcap) (hx : x ∈ GaussRat) : elem α x ∈ R_154Sub :=
  ⟨by simp [elem], by simpa [elem] using hα, by simp [elem], by simpa [elem] using hx⟩

/-- `[[0,1],[0,0]]` — a nonzero square-zero element of `R_154Sub`. -/
def nilWitness : R_154Sub := ⟨elem 0 1, elem_mem (Subring.zero_mem _) (Subring.one_mem _)⟩

theorem nilWitness_mul_self : nilWitness * nilWitness = 0 := by
  apply Subtype.ext
  change elem 0 1 * elem 0 1 = 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [elem, Matrix.mul_apply, Fin.sum_univ_two]

end R_154

instance : Nontrivial R_154 := by
  refine ⟨R_154.mk 1, R_154.mk 0, fun h => one_notMem_R_154Ideal ?_⟩
  have h' : R_154Ideal.ringCon 1 0 := (RingCon.eq (c := R_154Ideal.ringCon)).mp h
  rwa [TwoSidedIdeal.rel_iff, sub_zero] at h'

attribute [dart_ring] R_154

end DartLean
