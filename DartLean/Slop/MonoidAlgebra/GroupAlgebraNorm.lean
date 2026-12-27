module

public import DartLean.Slop.Socle.SocleSimpleCells
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import DartLean.Slop.Annihilators.Singular
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Logic.Equiv.PartialEquiv

@[expose] public section

namespace DartLean

universe u v

/-! # The norm element of a group algebra, and the converse of Maschke's theorem

For a finite group `G` and a commutative ring `k`, the **norm element**
`N = ∑_{g ∈ G} g ∈ k[G]` satisfies `h · N = N · h = N` for every `h ∈ G`, hence
`N · x = ε(x) · N` for every `x ∈ k[G]` (`ε` the augmentation), and `N² = |G| · N`.

Consequently, when `|G| = 0` in `k` (i.e. `char k` divides `|G|`), the **left** ideal
`k[G]·N` consists of square-zero elements, so it lies in the Jacobson radical, which is
therefore nonzero: `k[G]` is not semisimple.  This is the converse half of Maschke's theorem
(Mathlib has only the positive half, `Mathlib/RepresentationTheory/Maschke.lean`), and is
DART's stated reason for `RING_000157` (`𝔽₂[S₄]`) lacking `PROP_000005`:
*"Ring characteristic is not coprime to group order (Maschke)"*.
-/

namespace GroupAlgebraNorm

open MonoidAlgebra

variable (k : Type v) (G : Type u) [CommRing k] [Group G] [Fintype G]

/-- The norm element `N = ∑_{g ∈ G} g` of a group algebra. -/
noncomputable def normElt : MonoidAlgebra k G := ∑ g : G, MonoidAlgebra.single g 1

variable {k G}

theorem single_mul_normElt (h : G) (c : k) :
    MonoidAlgebra.single h c * normElt k G = c • normElt k G := by
  classical
  rw [normElt, Finset.mul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.smul_single]
  simp

theorem normElt_mul_single (h : G) (c : k) :
    normElt k G * MonoidAlgebra.single h c = c • normElt k G := by
  classical
  rw [normElt, Finset.sum_mul, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.smul_single]
  simp [mul_comm]

/-- `N · x` is always a scalar multiple of `N` (the scalar is the augmentation of `x`). -/
theorem exists_normElt_mul (x : MonoidAlgebra k G) :
    ∃ c : k, normElt k G * x = c • normElt k G := by
  induction x using MonoidAlgebra.induction_on with
  | of g => exact ⟨1, by simpa using normElt_mul_single (k := k) g 1⟩
  | add x y hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      exact ⟨c + d, by rw [mul_add, hc, hd, add_smul]⟩
  | smul r x hx =>
      obtain ⟨c, hc⟩ := hx
      exact ⟨r * c, by rw [mul_smul_comm, hc, smul_smul]⟩

theorem normElt_mul_normElt : normElt k G * normElt k G = (Fintype.card G : k) • normElt k G := by
  classical
  have hexp : normElt k G * normElt k G
      = ∑ g : G, normElt k G * MonoidAlgebra.single g (1 : k) := by
    rw [← Finset.mul_sum]; rfl
  rw [hexp, Finset.sum_congr rfl fun g _ => normElt_mul_single (k := k) g (1 : k)]
  simp [Finset.card_univ, Algebra.smul_def, show (MonoidAlgebra.single (1:G) (1:k)) = 1 from rfl]

omit [Group G] in
theorem coeff_normElt (h : G) : (normElt k G).coeff h = 1 := by
  classical
  have : (normElt k G).coeff h = ∑ g : G, (MonoidAlgebra.single g (1 : k)).coeff h := by
    rw [normElt, MonoidAlgebra.coeff_sum]
    exact sum_apply (s := Finset.univ) (f := fun g => (MonoidAlgebra.single g (1 : k)).coeff) h
  rw [this, Finset.sum_eq_single h]
  · simp [MonoidAlgebra.coeff_single]
  · intro b _ hb
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (Ne.symm hb)]
  · intro hc; simp at hc

theorem normElt_ne_zero [Nontrivial k] : normElt k G ≠ 0 := by
  intro h
  have := coeff_normElt (k := k) (G := G) 1
  rw [h] at this
  simp at this

/-- **Converse Maschke**: if `|G| = 0` in `k`, the Jacobson radical of `k[G]` is nonzero. -/
theorem normElt_mem_jacobson (hcard : (Fintype.card G : k) = 0) :
    normElt k G ∈ Ring.jacobson (MonoidAlgebra k G) := by
  refine DartLean.CenterTopRegular.le_jacobson_of_forall_isNilpotent (I := Ideal.span {normElt k G}) ?_ ?_
  · intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨c, hc⟩ := exists_normElt_mul (k := k) a
    refine ⟨2, ?_⟩
    rw [pow_two, smul_eq_mul, mul_assoc, ← mul_assoc (normElt k G), hc, smul_mul_assoc,
      normElt_mul_normElt, hcard, zero_smul, smul_zero, mul_zero]
  · exact Ideal.subset_span (Set.mem_singleton _)

/-- **Converse Maschke**: `k[G]` is not semisimple when `char k` divides `|G|`. -/
theorem not_isSemisimpleRing_of_card_eq_zero [Nontrivial k]
    (hcard : (Fintype.card G : k) = 0) : ¬ IsSemisimpleRing (MonoidAlgebra k G) := by
  intro hss
  have hbot : Ring.jacobson (MonoidAlgebra k G) = ⊥ := IsSemisimpleRing.jacobson_eq_bot _
  have := normElt_mem_jacobson (k := k) (G := G) hcard
  rw [hbot] at this
  exact normElt_ne_zero (k := k) (G := G) (Ideal.mem_bot.mp this)

/-- Dually, `x · N` is a scalar multiple of `N`. -/
theorem exists_mul_normElt (x : MonoidAlgebra k G) :
    ∃ c : k, x * normElt k G = c • normElt k G := by
  induction x using MonoidAlgebra.induction_on with
  | of g => exact ⟨1, by simpa using single_mul_normElt (k := k) g 1⟩
  | add x y hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      exact ⟨c + d, by rw [add_mul, hc, hd, add_smul]⟩
  | smul r x hx =>
      obtain ⟨c, hc⟩ := hx
      exact ⟨r * c, by rw [smul_mul_assoc, hc, smul_smul]⟩

/-- Over `𝔽₂` (or any base ring where `c • N ∈ {0, N}`), `R·N` is the two-element ideal
`{0, N}`; combined with `normElt_ne_zero` this makes it a **minimal left ideal**. -/
theorem isAtom_span_normElt [Nontrivial k]
    (hk : ∀ c : k, c • normElt k G = 0 ∨ c • normElt k G = normElt k G) :
    IsAtom (Ideal.span ({normElt k G} : Set (MonoidAlgebra k G))) := by
  refine isAtom_span_singleton_of_smul normElt_ne_zero fun c => ?_
  obtain ⟨d, hd⟩ := exists_mul_normElt (k := k) c
  rw [hd]
  exact hk d

end GroupAlgebraNorm

end DartLean
