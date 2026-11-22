module

public import DartLean.Slop.Products.PiUpperTriangular
public import DartLean.Slop.ChainConditions.OrthogonalIdempotentUniform
public import DartLean.Slop.ChainConditions.UdimRingEquiv

@[expose] public section

namespace DartLean

/-! # Uniform dimension of the upper triangular matrix ring `UT m K` is `m`

`1 = ∑ᵢ eᵢ` with `eᵢ = Eᵢᵢ` the diagonal matrix units, and each left ideal `UT·eᵢ` (the `i`th
column) is uniform: every nonzero left ideal inside it contains `E₀ᵢ`.  By the peeling step
`isUniformSum_span_add`, `UT m K` is the sum of `m` uniform left ideals, so `udim = m`; the right
value follows from `UpperTri.antiEquivOp`. -/

namespace UpperTri

variable {K : Type*} [Field K] {m : ℕ}

/-- The diagonal matrix unit `Eᵢᵢ` in `UT m K`. -/
def eT (i : Fin m) : UT m K := ⟨Matrix.single i i (1 : K), single_mem_UT le_rfl 1⟩

theorem eT_idem (i : Fin m) : IsIdempotentElem (eT i : UT m K) :=
  Subtype.ext (by simp [eT, Matrix.single_mul_single_same])

theorem eT_mul_eT_of_ne {i j : Fin m} (h : i ≠ j) : (eT i : UT m K) * eT j = 0 :=
  Subtype.ext (by simp [eT, Matrix.single_mul_single_of_ne _ _ _ _ h])

theorem eT_ne_zero [Nonempty (Fin m)] (i : Fin m) : (eT i : UT m K) ≠ 0 := by
  intro h
  have := congrArg (fun x : UT m K => x.val i i) h
  simp [eT] at this

/-- The first row index. -/
def zero' (hm : 0 < m) : Fin m := ⟨0, hm⟩

theorem zero'_le (hm : 0 < m) (i : Fin m) : zero' hm ≤ i := Nat.zero_le _

/-- `Eᵢⱼ`-type element `E_{0 i}` of `UT m K`. -/
def uT (hm : 0 < m) (i : Fin m) : UT m K :=
  ⟨Matrix.single (zero' hm) i (1 : K), single_mem_UT (zero'_le hm i) 1⟩

theorem uT_ne_zero (hm : 0 < m) (i : Fin m) : (uT hm i : UT m K) ≠ 0 := by
  intro h
  have := congrArg (fun x : UT m K => x.val (zero' hm) i) h
  simp [uT] at this

theorem mem_span_eT {i : Fin m} {z : UT m K} :
    z ∈ Ideal.span ({eT i} : Set (UT m K)) ↔ z * eT i = z :=
  TauCeti.mem_span_singleton_iff_mul_eq_self (eT_idem i)

theorem entry_eq_zero_of_mem_span {i : Fin m} {z : UT m K}
    (hz : z ∈ Ideal.span ({eT i} : Set (UT m K))) {a b : Fin m} (hb : b ≠ i) : z.val a b = 0 := by
  have h := congrArg (fun x : UT m K => x.val a b) (mem_span_eT.mp hz)
  simp only [eT, Subring.coe_mul] at h
  rw [Matrix.mul_apply] at h
  have hib : ¬ i = b := fun h' => hb h'.symm
  simp [hib] at h
  exact h.symm

theorem uT_mem_of_mem_span {hm : 0 < m} {i : Fin m} {Kid : Ideal (UT m K)}
    (hK : Kid ≤ Ideal.span ({eT i} : Set (UT m K))) (hK0 : Kid ≠ ⊥) : uT hm i ∈ Kid := by
  obtain ⟨z, hzK, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
  have hzs := hK hzK
  obtain ⟨r, hr⟩ : ∃ r, z.val r i ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hz0
    refine Subtype.ext (Matrix.ext fun a b => ?_)
    by_cases hb : b = i
    · subst hb; exact hc a
    · exact entry_eq_zero_of_mem_span hzs hb
  let u : UT m K := ⟨Matrix.single (zero' hm) r (1 : K), single_mem_UT (zero'_le hm r) 1⟩
  let v : UT m K := ⟨Matrix.single (zero' hm) (zero' hm) ((z.val r i)⁻¹), single_mem_UT le_rfl _⟩
  have hkey : v * (u * z) = uT hm i := by
    refine Subtype.ext (Matrix.ext fun a b => ?_)
    simp only [Subring.coe_mul, v, u, uT]
    by_cases ha : a = zero' hm
    · subst ha
      rw [Matrix.single_mul_apply_same, Matrix.single_mul_apply_same]
      by_cases hb : b = i
      · subst hb; simp [inv_mul_cancel₀ hr]
      · simp [entry_eq_zero_of_mem_span hzs hb, Ne.symm hb]
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ ha]
      simp [Ne.symm ha]
  rw [← hkey]
  exact Kid.mul_mem_left v (Kid.mul_mem_left u hzK)

theorem isUniform_span_eT (hm : 0 < m) (i : Fin m) :
    IsUniformSubmodule (Ideal.span ({eT i} : Set (UT m K))) := by
  have : Nonempty (Fin m) := ⟨zero' hm⟩
  refine ⟨?_, fun A B hA hB hA0 hB0 => ?_⟩
  · intro h
    have : eT i ∈ Ideal.span ({eT i} : Set (UT m K)) := Ideal.mem_span_singleton_self _
    rw [h, Ideal.mem_bot] at this
    exact eT_ne_zero i this
  · intro hbot
    have h1 := uT_mem_of_mem_span (hm := hm) hA hA0
    have h2 := uT_mem_of_mem_span (hm := hm) hB hB0
    have : uT hm i ∈ A ⊓ B := ⟨h1, h2⟩
    rw [hbot, Ideal.mem_bot] at this
    exact uT_ne_zero hm i this

/-- `F s = ∑_{i ∈ s} Eᵢᵢ`. -/
def FT (s : Finset (Fin m)) : UT m K := ∑ i ∈ s, eT i

theorem FT_idem (s : Finset (Fin m)) : IsIdempotentElem (FT s : UT m K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FT, IsIdempotentElem]
  | insert a s ha ih =>
    have h1 : (eT a : UT m K) * FT s = 0 := by
      unfold FT
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i hi => eT_mul_eT_of_ne (K := K) (by rintro rfl; exact ha hi)
    have h2 : (FT s : UT m K) * eT a = 0 := by
      unfold FT
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i hi => eT_mul_eT_of_ne (K := K) (by rintro rfl; exact ha hi)
    have : (FT (insert a s) : UT m K) = eT a + FT s := by unfold FT; rw [Finset.sum_insert ha]
    rw [this]
    unfold IsIdempotentElem
    rw [add_mul, mul_add, mul_add, (eT_idem a).eq, ih.eq, h1, h2, add_zero, zero_add]

theorem isUniformSum_span_FT (hm : 0 < m) (s : Finset (Fin m)) :
    IsUniformSum s.card (Ideal.span ({FT s} : Set (UT m K))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FT, IsUniformSum]
  | insert a s ha ih =>
    have h1 : (eT a : UT m K) * FT s = 0 := by
      unfold FT
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i hi => eT_mul_eT_of_ne (K := K) (by rintro rfl; exact ha hi)
    have h2 : (FT s : UT m K) * eT a = 0 := by
      unfold FT
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i hi => eT_mul_eT_of_ne (K := K) (by rintro rfl; exact ha hi)
    have : (FT (insert a s) : UT m K) = eT a + FT s := by unfold FT; rw [Finset.sum_insert ha]
    rw [this, Finset.card_insert_of_notMem ha]
    exact isUniformSum_span_add (eT_idem a) (FT_idem s) h1 h2 (isUniform_span_eT hm a) ih

theorem FT_univ (_ : 0 < m) : (FT Finset.univ : UT m K) = 1 := by
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  rw [FT, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab; simp [eT]
    · simp [eT, hab]
  · intro x _ hx
    simp [eT, hx]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- **`udim (UT m K) (UT m K) = m`** (left), for a field `K` and `m > 0`. -/
theorem udim_UT_eq (hm : 0 < m) : udim (UT m K) (UT m K) = m := by
  have h := isUniformSum_span_FT (K := K) hm Finset.univ
  rw [FT_univ hm, Ideal.span_singleton_one, Finset.card_univ, Fintype.card_fin] at h
  exact udim_eq_of_isUniformSum h isEssential_top

/-- **`udim` of `(UT m K)ᵐᵒᵖ` is `m`** too (via `antiEquivOp`). -/
theorem udim_op_UT_eq (hm : 0 < m) : udim (UT m K)ᵐᵒᵖ (UT m K)ᵐᵒᵖ = m := by
  rw [← udim_ringEquiv (antiEquivOp m K)]
  exact udim_UT_eq hm

end UpperTri

end DartLean
