module

public import DartLean.Slop.Matrix.Compressible
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Tactic.Group

@[expose] public section

namespace DartLean

/-! # Group algebras of "conjugation-avoiding" groups are compressible

Call a group `G` *conjugation-avoiding* (`GroupAlgebraICC.ConjAvoid G`) if for all finite
`S ⊆ G \ {1}` and finite `F ⊆ G` there is `x ∈ G` with `s x ≠ x f` (i.e. `x⁻¹ s x ∉ F`) for all
`s ∈ S`, `f ∈ F`.  (By B. H. Neumann's lemma this is equivalent to `G` being ICC, but we only use
it as a hypothesis, to be checked by hand for a concrete group.)

* `GroupAlgebraICC.tr_smul_eq`: if `α x β = γ x δ` for all `x ∈ G`, then
  `tr(α) β = tr(γ) δ`, where `tr` is the coefficient at `1`.  Compare the coefficients at `x w`
  for a conjugation-avoiding `x`: only `a = 1` contributes.
* `GroupAlgebraICC.P_144_of_conjAvoid`: for a field `k`, `k[G]` is compressible
  (`PROP_000144`).  If `a ∈ Z(eRe)` then `a x e = e x a` for all `x ∈ G`, so
  `(y a) x e = (y e) x a` and `tr_smul_eq` gives `tr(ya) e = tr(ye) a`; with `y⁻¹ ∈ supp e`,
  `a` is a scalar multiple of `e`. -/

namespace GroupAlgebraICC

/-- Conjugation avoidance. -/
def ConjAvoid (G : Type*) [Group G] : Prop :=
  ∀ S F : Finset G, 1 ∉ S → ∃ x : G, ∀ s ∈ S, ∀ f ∈ F, s * x ≠ x * f

variable {k G : Type*} [Field k] [Group G]

/-- The coefficient of `x w` in `μ x ν` when `x` avoids the relevant conjugates. -/
theorem coeff_mul_single_mul {μ ν : MonoidAlgebra k G} {x w : G} {S F : Finset G}
    (hμ : ∀ a ∈ μ.coeff.support, a ≠ 1 → a ∈ S) (hν : ∀ b ∈ ν.coeff.support, w * b⁻¹ ∈ F)
    (hx : ∀ s ∈ S, ∀ f ∈ F, s * x ≠ x * f) :
    (μ * MonoidAlgebra.single x 1 * ν).coeff (x * w) = μ.coeff 1 * ν.coeff w := by
  classical
  rw [mul_assoc, MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  have hterm : ∀ a, (μ.coeff a) * (MonoidAlgebra.single x (1 : k) * ν).coeff (a⁻¹ * (x * w)) =
      if a = 1 then μ.coeff 1 * ν.coeff w else 0 := by
    intro a
    rw [MonoidAlgebra.coeff_single_mul_apply, one_mul]
    split_ifs with ha
    · subst ha; congr 1; group
    · by_cases haμ : a ∈ μ.coeff.support
      · have hb : ν.coeff (x⁻¹ * (a⁻¹ * (x * w))) = 0 := by
          by_contra hne
          have hbm := hν _ (Finsupp.mem_support_iff.mpr hne)
          refine hx a (hμ a haμ ha) _ hbm ?_
          group
        rw [hb, mul_zero]
      · rw [Finsupp.notMem_support_iff.mp haμ, zero_mul]
  rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_ite_eq']
  split_ifs with h1
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h1, zero_mul]

/-- If `α x β = γ x δ` for all `x ∈ G`, then `tr(α) β = tr(γ) δ`. -/
theorem tr_smul_eq (hG : ConjAvoid G) (α β γ δ : MonoidAlgebra k G)
    (h : ∀ x : G, α * MonoidAlgebra.single x 1 * β = γ * MonoidAlgebra.single x 1 * δ) :
    α.coeff 1 • β = γ.coeff 1 • δ := by
  classical
  let W : Finset G := β.coeff.support ∪ δ.coeff.support
  let S : Finset G := (α.coeff.support ∪ γ.coeff.support).erase 1
  let F : Finset G := (W ×ˢ W).image fun p => p.1 * p.2⁻¹
  obtain ⟨x, hx⟩ := hG S F (Finset.notMem_erase 1 _)
  have hF : ∀ w ∈ W, ∀ b ∈ W, w * b⁻¹ ∈ F := fun w hw b hb =>
    Finset.mem_image.mpr ⟨(w, b), Finset.mem_product.mpr ⟨hw, hb⟩, rfl⟩
  apply MonoidAlgebra.coeff_injective
  ext w
  rw [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul]
  by_cases hw : w ∈ W
  · have h1 := coeff_mul_single_mul (μ := α) (ν := β) (x := x) (w := w)
      (fun a ha ha1 => Finset.mem_erase.mpr ⟨ha1, Finset.mem_union_left _ ha⟩)
      (fun b hb => hF w hw b (Finset.mem_union_left _ hb)) hx
    have h2 := coeff_mul_single_mul (μ := γ) (ν := δ) (x := x) (w := w)
      (fun a ha ha1 => Finset.mem_erase.mpr ⟨ha1, Finset.mem_union_right _ ha⟩)
      (fun b hb => hF w hw b (Finset.mem_union_right _ hb)) hx
    rw [← h1, ← h2, h x]
  · have hβ : β.coeff w = 0 := Finsupp.notMem_support_iff.mp fun h' =>
      hw (Finset.mem_union_left _ h')
    have hδ : δ.coeff w = 0 := Finsupp.notMem_support_iff.mp fun h' =>
      hw (Finset.mem_union_right _ h')
    rw [hβ, hδ, mul_zero, mul_zero]

/-- **Group algebras of conjugation-avoiding groups are compressible.** -/
theorem P_144_of_conjAvoid (hG : ConjAvoid G) : P_144 (MonoidAlgebra k G) := by
  classical
  intro e he
  refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter he)
  rintro _ ⟨⟨r, rfl⟩, hcomm⟩
  set a := e * r * e with ha
  have hae : a * e = a := by rw [ha, mul_assoc, he.eq]
  have hea : e * a = a := by rw [ha, ← mul_assoc, ← mul_assoc, he.eq]
  have hxe : ∀ x : G, a * MonoidAlgebra.single x 1 * e = e * MonoidAlgebra.single x 1 * a := by
    intro x
    have := hcomm (e * MonoidAlgebra.single x 1 * e) ⟨MonoidAlgebra.single x 1, rfl⟩
    calc a * MonoidAlgebra.single x 1 * e = a * (e * MonoidAlgebra.single x 1 * e) := by
          rw [← mul_assoc, ← mul_assoc, hae]
      _ = e * MonoidAlgebra.single x 1 * e * a := this
      _ = e * MonoidAlgebra.single x 1 * a := by rw [mul_assoc _ e a, hea]
  clear_value a
  have hy : ∀ y : G, (MonoidAlgebra.single y 1 * a).coeff 1 • e =
      (MonoidAlgebra.single y 1 * e).coeff 1 • a := fun y =>
    tr_smul_eq hG _ _ _ _ fun x => by
      calc MonoidAlgebra.single y 1 * a * MonoidAlgebra.single x 1 * e
          = MonoidAlgebra.single y 1 * (a * MonoidAlgebra.single x 1 * e) := by
            simp only [mul_assoc]
        _ = MonoidAlgebra.single y 1 * (e * MonoidAlgebra.single x 1 * a) := by rw [hxe x]
        _ = MonoidAlgebra.single y 1 * e * MonoidAlgebra.single x 1 * a := by
            simp only [mul_assoc]
  by_cases he0 : e = 0
  · refine ⟨0, Set.zero_mem_center, ?_⟩
    simp [he0]
  obtain ⟨g0, hg0⟩ : e.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h0 => he0 (MonoidAlgebra.coeff_injective (by simpa using h0))
  have hs : (MonoidAlgebra.single g0⁻¹ (1 : k) * e).coeff 1 = e.coeff g0 := by
    rw [MonoidAlgebra.coeff_single_mul_apply, inv_inv, mul_one, one_mul]
  have hne : e.coeff g0 ≠ 0 := Finsupp.mem_support_iff.mp hg0
  set t := (MonoidAlgebra.single g0⁻¹ (1 : k) * a).coeff 1
  have key := hy g0⁻¹
  rw [hs] at key
  refine ⟨algebraMap k (MonoidAlgebra k G) (t / e.coeff g0), ?_, ?_⟩
  · rw [Semigroup.mem_center_iff]
    intro z
    exact (Algebra.commutes _ z).symm
  · change e * algebraMap k _ (t / e.coeff g0) * e = e * r * e
    rw [← ha]
    rw [← Algebra.commutes, mul_assoc, he.eq, ← Algebra.smul_def, div_eq_mul_inv, mul_comm,
      mul_smul, key, smul_smul, inv_mul_cancel₀ hne, one_smul]

end GroupAlgebraICC

end DartLean
