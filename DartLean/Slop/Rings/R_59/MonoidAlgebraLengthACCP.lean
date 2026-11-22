module

public import DartLean.Slop.MonoidAlgebra.MonoidAlgebraLengthGraded
public import DartLean.Slop.RingProperties.P_88.Def
public import Mathlib.Algebra.MonoidAlgebra.Support

@[expose] public section

namespace DartLean

/-! # Length-graded monoid algebras over a field have ACC on principal left ideals

Let `A` be a monoid with `UniqueProds` and an additive length `ℓ` detecting the identity (as in
`MonoidAlgebraLengthGraded.lean`), and `k` a field.  The top length `top f` of a nonzero
`f ∈ k[A]` is additive on products (`top_mul`: a uniquely represented product of two top-length
support elements survives), and an element of top length `0` is a nonzero scalar.  So in a chain
`Ra₀ ⊆ Ra₁ ⊆ ⋯`, `aₙ = tₙ aₙ₊₁`, the top lengths of the `aₙ` decrease, hence stabilize, after
which every `tₙ` is a unit and the chain is constant (`P_88_left`). -/

namespace R_59

open MonoidAlgebra MonoidAlgebraLength

variable {k A : Type*} [Monoid A] (ℓ : A → ℕ)

/-- The top length of an element (`0` for `0`). -/
noncomputable def top [Semiring k] (f : MonoidAlgebra k A) : ℕ := f.coeff.support.sup ℓ

omit [Monoid A] in
theorem le_top [Semiring k] {f : MonoidAlgebra k A} {a : A} (ha : a ∈ f.coeff.support) :
    ℓ a ≤ top ℓ f :=
  Finset.le_sup (f := ℓ) ha

theorem top_mul [Semiring k] [NoZeroDivisors k] [UniqueProds A]
    (hmul : ∀ a b : A, ℓ (a * b) = ℓ a + ℓ b) {f g : MonoidAlgebra k A} (hf : f ≠ 0)
    (hg : g ≠ 0) : top ℓ (f * g) = top ℓ f + top ℓ g := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp (support_coeff_mul_subset _ _ hx)
    rw [hmul]
    exact add_le_add (le_top ℓ ha) (le_top ℓ hb)
  · obtain ⟨a, ha, b, hb, huniq, hamax, hbmax⟩ :=
      exists_uniqueMul_top ℓ hmul (support_nonempty hf) (support_nonempty hg)
    have hcoeff := MonoidAlgebra.coeff_mul_mul_of_uniqueMul huniq
    have hne : (f * g).coeff (a * b) ≠ 0 := by
      rw [hcoeff]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
    have h1 : top ℓ f ≤ ℓ a := Finset.sup_le hamax
    have h2 : top ℓ g ≤ ℓ b := Finset.sup_le hbmax
    have := le_top ℓ (Finsupp.mem_support_iff.mpr hne)
    rw [hmul] at this
    omega

theorem eq_single_of_top_eq_zero [Semiring k] (hone : ∀ a : A, ℓ a = 0 → a = 1)
    {t : MonoidAlgebra k A} (ht : top ℓ t = 0) : t = single 1 (t.coeff 1) := by
  classical
  refine MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hx : (1 : A) = x
  · simp [← hx]
  · have : t.coeff x = 0 := by
      by_contra hxt
      have := le_top ℓ (Finsupp.mem_support_iff.mpr hxt)
      exact hx (hone x (by omega)).symm
    simp [this, hx]

/-- **ACC on principal left ideals** for a length-graded monoid algebra over a field. -/
theorem P_88_left [Field k] [UniqueProds A] (hmul : ∀ a b : A, ℓ (a * b) = ℓ a + ℓ b)
    (hone : ∀ a : A, ℓ a = 0 → a = 1) : P_88.left (MonoidAlgebra k A) := by
  change WellFoundedGT {I : Ideal (MonoidAlgebra k A) // I.IsPrincipal}
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro c
  have hgen : ∀ n, ∃ g : MonoidAlgebra k A, (c n).val = Ideal.span {g} := fun n =>
    @Submodule.IsPrincipal.principal _ _ _ _ _ (c n).val (c n).property
  choose a ha using hgen
  have hstep : ∀ n, ∃ s : MonoidAlgebra k A, a n = s * a (n + 1) := fun n => by
    have hmem : a n ∈ (c (n + 1)).val :=
      c.monotone (Nat.le_succ n) (by rw [ha n]; exact Ideal.subset_span rfl)
    rw [ha (n + 1)] at hmem
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨s, hs.symm⟩
  choose t ht using hstep
  suffices H : ∃ n0, ∀ m ≥ n0, a m ∈ Ideal.span {a n0} by
    obtain ⟨n0, hn0⟩ := H
    refine ⟨n0, fun m hm => Subtype.ext (le_antisymm (c.monotone hm) ?_)⟩
    change (c m).val ≤ (c n0).val
    rw [ha m, ha n0, Ideal.span_le, Set.singleton_subset_iff]
    exact hn0 m hm
  by_cases hz : ∀ n, a n = 0
  · exact ⟨0, fun m _ => by rw [hz m]; exact zero_mem _⟩
  push Not at hz
  obtain ⟨N, hN⟩ := hz
  have hne : ∀ j, a (N + j) ≠ 0 := by
    intro j
    induction j with
    | zero => exact hN
    | succ j ih =>
      intro h0
      apply ih
      rw [ht (N + j), show N + j + 1 = N + (j + 1) from rfl, h0, mul_zero]
  have htne : ∀ j, t (N + j) ≠ 0 := fun j h0 => hne j (by rw [ht (N + j), h0, zero_mul])
  set D : ℕ → ℕ := fun j => top ℓ (a (N + j)) with hDdef
  have hD : ∀ j, D j = top ℓ (t (N + j)) + D (j + 1) := fun j => by
    simp only [hDdef]
    rw [← top_mul ℓ hmul (htne j) (hne (j + 1)), show N + (j + 1) = N + j + 1 from rfl,
      ← ht (N + j)]
  obtain ⟨j0, hj0⟩ : ∃ j0, ∀ j ≥ j0, D j = D j0 :=
    (WellFoundedLT.antitone_chain_condition (f := D) (antitone_nat_of_succ_le fun j => by
      rw [hD j]; omega)).imp fun _ h j hj => (h j hj).symm
  refine ⟨N + j0, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = N + j0 + j := ⟨m - (N + j0), by omega⟩
  induction j with
  | zero => exact Ideal.subset_span rfl
  | succ j ih =>
    have htop : top ℓ (t (N + (j0 + j))) = 0 := by
      have h1 := hD (j0 + j)
      have h2 := hj0 (j0 + j) (by omega)
      have h3 := hj0 (j0 + j + 1) (by omega)
      omega
    set s := t (N + (j0 + j)) with hs
    have hs1 := eq_single_of_top_eq_zero ℓ hone htop
    set κ := s.coeff 1 with hκ
    have hc : κ ≠ 0 := fun h0 => htne (j0 + j) (by rw [← hs, hs1, h0, single_zero])
    have hnext : a (N + j0 + (j + 1)) = single 1 κ⁻¹ * a (N + j0 + j) := by
      rw [show N + j0 + j = N + (j0 + j) by omega, ht (N + (j0 + j)), ← hs, ← mul_assoc, hs1,
        single_mul_single, one_mul, inv_mul_cancel₀ hc, ← one_def, one_mul]
      congr 1
      omega
    rw [hnext]
    exact Ideal.mul_mem_left _ _ (ih (by omega))

end R_59

end DartLean
