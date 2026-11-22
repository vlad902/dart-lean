module

public import DartLean.Slop.Dimension.GlobalDimNonReduced

@[expose] public section

/-! # Transferring Osofsky annihilator pairs

An *annihilator pair* `ann a = (b)`, `ann b = (a)`, `(a, b) ≠ R` in a commutative ring forces
infinite weak global dimension (`GlobalDimNonReduced.weakGlobalDim_eq_top_of_ann_pair`).  Such
pairs survive

* localization at a submonoid of nonzerodivisors (`ann_algebraMap_of_isLocalization`), and
* passing to the polynomial ring `A[X]` (`ann_C_eq`, `span_C_sup_ne_top`). -/

namespace DartLean

namespace R_214

open BadRelation

universe u v

/-- In a localization `B = M⁻¹A` with `M` consisting of nonzerodivisors, an annihilator
computation `ann a = (b)` in `A` (with `a b = 0`) persists. -/
theorem ann_algebraMap_of_isLocalization {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] (M : Submonoid A) [IsLocalization M B] (hM : M ≤ nonZeroDivisors A) {a b : A}
    (h : ∀ f : A, f * a = 0 → f ∈ Ideal.span {b}) (hab : a * b = 0) :
    ann (algebraMap A B a) = Ideal.span {algebraMap A B b} := by
  ext y
  rw [mem_ann, Ideal.mem_span_singleton']
  constructor
  · intro hy
    obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective M y
    have hspec := IsLocalization.mk'_spec B f s
    have hfa : f * a = 0 := by
      apply IsLocalization.injective B hM
      rw [map_mul, map_zero, ← hspec]
      linear_combination (algebraMap A B (s : A)) * hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp (h f hfa)
    refine ⟨algebraMap A B c * IsLocalization.mk' B (1 : A) s, ?_⟩
    change _ = IsLocalization.mk' B (c * b) s
    rw [IsLocalization.mk'_eq_mul_mk'_one (c * b) s, map_mul]
    ring
  · rintro ⟨z, rfl⟩
    rw [mul_assoc, ← map_mul, mul_comm b a, hab, map_zero, mul_zero]

variable {A : Type u} [CommRing A]

/-- `ann (C a) = (C b)` in `A[X]` when `ann a = (b)` in `A`. -/
theorem ann_C_eq {a b : A} (h : ann a = Ideal.span {b}) :
    ann (Polynomial.C a) = Ideal.span {Polynomial.C b} := by
  have hba : b * a = 0 := mem_ann.mp (h ▸ Ideal.mem_span_singleton_self b)
  ext f
  rw [mem_ann]
  constructor
  · intro hf
    have hmap : f ∈ Ideal.map (Polynomial.C : A →+* Polynomial A) (Ideal.span {b}) := by
      rw [Ideal.mem_map_C_iff]
      intro n
      rw [← h, mem_ann, ← Polynomial.coeff_mul_C, hf, Polynomial.coeff_zero]
    rwa [Ideal.map_span, Set.image_singleton] at hmap
  · intro hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
    rw [mul_assoc, ← Polynomial.C_mul, hba, Polynomial.C_0, mul_zero]

theorem span_C_sup_ne_top {a b : A} (hne : Ideal.span {a} ⊔ Ideal.span {b} ≠ ⊤) :
    Ideal.span {Polynomial.C a} ⊔ Ideal.span {Polynomial.C b} ≠ ⊤ := by
  intro htop
  apply hne
  have h1 : (1 : Polynomial A) ∈ Ideal.map (Polynomial.C : A →+* Polynomial A)
      (Ideal.span {a} ⊔ Ideal.span {b}) := by
    rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      htop]
    trivial
  rw [Ideal.mem_map_C_iff] at h1
  have := h1 0
  rw [AddMonoidAlgebra.coeff_one_zero] at this
  exact (Ideal.eq_top_iff_one _).mpr this

/-- **An annihilator pair in `A` gives `w.gl.dim A[X] = ∞`.** -/
theorem weakGlobalDim_polynomial_eq_top {a b : A} (hab : ann a = Ideal.span {b})
    (hba : ann b = Ideal.span {a}) (hne : Ideal.span {a} ⊔ Ideal.span {b} ≠ ⊤) :
    weakGlobalDim (Polynomial A) = ⊤ :=
  GlobalDimNonReduced.weakGlobalDim_eq_top_of_ann_pair (ann_C_eq hab) (ann_C_eq hba)
    (span_C_sup_ne_top hne)

end R_214

end DartLean
