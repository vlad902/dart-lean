module

public import DartLean.Slop.Products.PiSocle
public import DartLean.Slop.Socle.MinIdealSocle
public import DartLean.Slop.Products.EventuallyConstSubring
public import Mathlib.RingTheory.LocalRing.Basic

@[expose] public section

namespace DartLean

/-! # The socle of a subring of `∏ᵢ K` containing `⊕ᵢ K`

Let `K` be a field and `A` a subring of `ι → K` containing every `Pi.single i c`.  Then the socle
of `A` is the ideal of finitely supported elements of `A`, i.e. `⊕ᵢ K`:

* each `A · δᵢ = K · δᵢ` is a minimal ideal (`isAtom_span_single`): a nonzero element of it is
  `c · δᵢ` with `c ≠ 0`, and `c⁻¹ δᵢ · (c δᵢ) = δᵢ`;
* every minimal ideal `p` is principal on some `y_i δᵢ` with `y ∈ p`, `yᵢ ≠ 0`, hence finitely
  supported.

This covers DART's eventually-constant sequence rings `RING_000095`, `RING_000096`,
`RING_000209` and the full product `RING_000177 = ∏ ℚ`. -/

namespace SubringPiSocle

variable {ι K : Type*} [Field K]

/-- The ideal of finitely supported elements of a subring `A` of `ι → K` (DART's `⊕ᵢ K`). -/
def finsupp (A : Subring (ι → K)) : Ideal A :=
  (PiSocle.finsuppIdeal (R := fun _ : ι => K)).comap A.subtype

@[simp] theorem mem_finsupp {A : Subring (ι → K)} {x : A} :
    x ∈ finsupp A ↔ {j | (x : ι → K) j ≠ 0}.Finite := Iff.rfl

variable [DecidableEq ι] {A : Subring (ι → K)} (hA : ∀ i (c : K), Pi.single i c ∈ A)

include hA

/-- `δᵢ c ∈ A ∙ y` as soon as `yᵢ ≠ 0`. -/
theorem single_mem_span {y : A} {i : ι} (hy : (y : ι → K) i ≠ 0) (c : K) :
    (⟨Pi.single i c, hA i c⟩ : A) ∈ Ideal.span ({y} : Set A) := by
  refine Ideal.mem_span_singleton'.mpr ⟨⟨Pi.single i (c / (y : ι → K) i), hA _ _⟩, ?_⟩
  refine Subtype.ext (funext fun j => ?_)
  simp only [Subring.coe_mul, Pi.mul_apply]
  by_cases hj : j = i
  · subst hj
    simp [div_mul_cancel₀ c hy]
  · simp [Pi.single_eq_of_ne hj]

/-- `A ∙ δᵢ` is a minimal ideal of `A`. -/
theorem isAtom_span_single (i : ι) :
    IsAtom (Ideal.span ({⟨Pi.single i 1, hA i 1⟩} : Set A)) := by
  refine isAtom_span_singleton_of_regenerates (fun h => ?_) fun z hz hz0 => ?_
  · have := congrFun (congrArg Subtype.val h) i
    simp at this
  · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    refine single_mem_span hA (fun h0 => hz0 (Subtype.ext (funext fun j => ?_))) 1
    by_cases hj : j = i
    · subst hj
      simpa using h0
    · simp [Pi.single_eq_of_ne hj]

/-- `δᵢ c` lies in the socle of `A`. -/
theorem single_mem_socle (i : ι) (c : K) : (⟨Pi.single i c, hA i c⟩ : A) ∈ Ring.socle A := by
  have hle : Ideal.span ({⟨Pi.single i 1, hA i 1⟩} : Set A) ≤ Ring.socle A := by
    rw [socle_eq_sSup_atoms]
    exact le_sSup (isAtom_span_single hA i)
  refine hle (single_mem_span hA ?_ c)
  simp

/-- **The socle of a subring `A ≤ ∏ᵢ K` containing `⊕ᵢ K` is `⊕ᵢ K`.** -/
theorem socle_eq : Ring.socle A = finsupp A := by
  refine le_antisymm ?_ fun x hx => ?_
  · rw [socle_eq_sSup_atoms]
    refine sSup_le fun p hp => ?_
    obtain ⟨y, hyp, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp.1
    obtain ⟨i, hi⟩ : ∃ i, (y : ι → K) i ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h : (y : ι → K) = 0 => hy0 (Subtype.ext h))
      exact ⟨i, by simpa using hi⟩
    set z : A := ⟨Pi.single i ((y : ι → K) i), hA _ _⟩
    have hzp : z ∈ p := by
      have : z ∈ Ideal.span ({y} : Set A) := single_mem_span hA hi _
      exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hyp)) this
    have hz0 : z ≠ 0 := fun h => hi (by simpa [z] using congrFun (congrArg Subtype.val h) i)
    have hspan : Ideal.span ({z} : Set A) = p :=
      (hp.le_iff.mp (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzp))).resolve_left
        (by rw [Ideal.span_singleton_eq_bot]; exact hz0)
    rw [← hspan, Ideal.span_le, Set.singleton_subset_iff]
    change {j | (z : ι → K) j ≠ 0}.Finite
    exact (Set.finite_singleton i).subset fun j hj => by
      by_contra hji
      exact hj (Pi.single_eq_of_ne hji _)
  · have hfin : {j | (x : ι → K) j ≠ 0}.Finite := hx
    have hsum : ∑ i ∈ hfin.toFinset, (⟨Pi.single i ((x : ι → K) i), hA _ _⟩ : A) = x := by
      refine Subtype.ext (funext fun j => ?_)
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      by_cases hj : j ∈ hfin.toFinset
      · rw [Finset.sum_eq_single j]
        · exact Pi.single_eq_same j _
        · exact fun b _ hbj => Pi.single_eq_of_ne (Ne.symm hbj) _
        · exact fun h => absurd hj h
      · have hx0 : (x : ι → K) j = 0 := by
          by_contra hc
          exact hj (hfin.mem_toFinset.mpr hc)
        rw [hx0]
        exact Finset.sum_eq_zero fun b hb =>
          Pi.single_eq_of_ne (fun h => hj (by rw [h]; exact hb)) _
    rw [← hsum]
    exact Ideal.sum_mem _ fun i _ => single_mem_socle hA i _

omit hA in
/-- `Pi.single i c` is eventually `0`, so it lies in every `R(D, S)` (`EvConst S`). -/
theorem single_mem_evConst (S : Subring K) (i : ℕ) (c : K) :
    Pi.single i c ∈ EvConst S :=
  evZero_subset_EvConst ⟨i + 1, fun j (hj : j ≥ i + 1) => by
    simp [show j ≠ i by omega]⟩

omit hA in
/-- **The socle of `R(K, S)` is `⊕ K`.** -/
theorem socle_evConst (S : Subring K) : Ring.socle (EvConst S) = finsupp (EvConst S) :=
  socle_eq (single_mem_evConst S)

end SubringPiSocle

end DartLean
