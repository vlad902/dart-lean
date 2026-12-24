module

public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.CSContinuous.CSHalving

@[expose] public section

/-! # Patching regular elements in Abelian CS rings

* `mem_singular_of_supported`, `essential_span_of_regular`, `singular_of_mul_regular`: left singular
  elements and regular elements in a left CS ring.
* `patch_annihilators`, `annihilator_intersection`: finitely many elements of a set `D` of an Abelian
  ring patch along central idempotents to one element with a small left annihilator.
* `regular_splice`: in an Abelian ring that is CS on both sides, an element of `D` with zero left
  annihilator and one with zero right annihilator give a regular element of `D`.
-/

namespace DartLean.AbelianCSPatching

open MulOpposite

universe u

variable {R : Type u} [Ring R]

/-- If a left annihilator is essential in a central summand, multiplying the element by
any coefficient supported in that summand gives a left singular element. -/
theorem mem_singular_of_supported {e d r : R} (he : IsIdempotentElem e)
    (hess : IsEssentialIn (leftAnnihilator {d}) (Ideal.span {e})) (hr : r * e = r) :
    r * d ∈ singularIdeal R := by
  refine mem_singularIdeal.mpr (isEssential_of_forall_exists_mul fun x hx => ?_)
  by_cases hxr : x * r = 0
  · exact ⟨1, by simpa using hx, mem_leftAnnihilator_singleton.mpr (by simp [← mul_assoc, hxr])⟩
  · obtain ⟨t, ht0, ht⟩ := exists_smul_mem_of_isEssentialIn hess
      ((TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr (by rw [mul_assoc, hr])) hxr
    refine ⟨t, fun h => ht0 (by rw [smul_eq_mul, ← mul_assoc, h, zero_mul]), ?_⟩
    exact mem_leftAnnihilator_singleton.mpr (by
      rw [← mul_assoc, mul_assoc t x]
      exact mem_leftAnnihilator_singleton.mp ht)

/-- In a left CS ring, an element with zero right annihilator generates an essential left ideal. -/
theorem essential_span_of_regular (hcs : IsCSRing R) {s : R}
    (hs : ∀ x : R, s * x = 0 → x = 0) : IsEssential (Ideal.span {s}) := by
  obtain ⟨e, he, hess⟩ := exists_idem_isEssentialIn hcs (Ideal.span {s})
  have hse := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp
    (hess.le (Ideal.mem_span_singleton_self s))
  have h : e = 1 := sub_eq_zero.mp (hs (e - 1) (by rw [mul_sub, hse, mul_one, sub_self]))
  subst e
  simpa only [Ideal.span_singleton_one, isEssentialIn_top_iff] using hess

/-- In a left CS ring, regular elements are left cancellable modulo the left singular ideal. -/
theorem singular_of_mul_regular (hcs : IsCSRing R) {s z : R}
    (hsR : ∀ x : R, s * x = 0 → x = 0) (hsL : ∀ x : R, x * s = 0 → x = 0)
    (hz : s * z ∈ singularIdeal R) : z ∈ singularIdeal R := by
  have hess := isEssentialIn_top_iff.mpr (essential_span_of_regular hcs hsR)
  have hz' := isEssentialIn_top_iff.mpr (mem_singularIdeal.mp hz)
  refine mem_singularIdeal.mpr (isEssential_of_forall_exists_mul fun x hx => ?_)
  obtain ⟨t, ht0, ht⟩ := exists_smul_mem_of_isEssentialIn hess (Submodule.mem_top) hx
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp ht
  have hr0 : r ≠ 0 := fun h => ht0 (hr.symm.trans (by simp [h]))
  obtain ⟨w, hw0, hw⟩ := exists_smul_mem_of_isEssentialIn hz' Submodule.mem_top hr0
  refine ⟨w * t, fun h => hw0 (hsL _ ?_), mem_leftAnnihilator_singleton.mpr ?_⟩
  · simpa only [smul_eq_mul, mul_assoc w r s, hr, ← mul_assoc w t x] using h
  · rw [mul_assoc w t x, ← smul_eq_mul t x, ← hr, ← mul_assoc]
    rw [mul_assoc (w * r)]
    exact mem_leftAnnihilator_singleton.mp hw

/-- The left annihilator of `(1 - e) u + e v`, for a central idempotent `e`, splits along `e`. -/
theorem splice_kernel {e u v x : R} (he : IsIdempotentElem e)
    (hc : ∀ y : R, e * y = y * e)
    (h : x * ((1 - e) * u + e * v) = 0) :
    (x * (1 - e)) * u = 0 ∧ (x * e) * v = 0 := by
  have h' (y : R) : e * (y * ((1 - e) * u + e * v)) = (y * e) * v := by
    calc
      _ = y * (e * ((1 - e) * u + e * v)) := by rw [← mul_assoc, hc, mul_assoc]
      _ = _ := by
        rw [mul_add, ← mul_assoc e, mul_sub, mul_one, he.eq, sub_self, zero_mul,
          zero_add, ← mul_assoc e, he.eq, mul_assoc]
  have hv : (x * e) * v = 0 := by rw [← h', h, mul_zero]
  exact ⟨by simpa only [mul_add, ← mul_assoc x, hv, add_zero] using h, hv⟩

/-- In an Abelian ring, let `D` be closed under sums and left multiplication by idempotents. Finitely
many `dᵢ ∈ D` with `l(dᵢ) ≤ R eᵢ` patch to one `z ∈ D` whose left annihilator lies in every `R eᵢ`. -/
theorem patch_annihilators (h40 : P_40 R)
    (D : Set R) (h0 : 0 ∈ D)
    (hadd : ∀ {a b}, a ∈ D → b ∈ D → a + b ∈ D)
    (hmul : ∀ {e z}, IsIdempotentElem e → z ∈ D → e * z ∈ D)
    {ι : Type*} [Finite ι] (d e : ι → R) (hd : ∀ i, d i ∈ D)
    (he : ∀ i, IsIdempotentElem (e i))
    (hspan : ∀ i, leftAnnihilator ({d i} : Set R) ≤ Ideal.span {e i}) :
    ∃ z ∈ D, ∀ x : R, x * z = 0 → ∀ i, x * e i = x := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ (s : Finset ι), ∃ z ∈ D, ∀ x : R, x * z = 0 → ∀ i ∈ s, x * e i = x by
    obtain ⟨z, hz, hz'⟩ := this Finset.univ
    exact ⟨z, hz, fun x hx i => hz' x hx i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, h0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨z, hz, hzann⟩ := ih
    let p := e i
    have hp : IsIdempotentElem p := he i
    have hc : IsIdempotentElem (1 - p) := hp.one_sub
    let g : R := (1 - p) * d i + p * z
    refine ⟨g, hadd (hmul hc (hd i)) (hmul hp hz), fun x hx j hj => ?_⟩
    have hpc : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp.eq, sub_self]
    obtain ⟨hleft, hright⟩ := splice_kernel hp (h40 _ hp) hx
    have hzero : x * (1 - p) = 0 := by
      have h := (TauCeti.mem_span_singleton_iff_mul_eq_self hp).mp
        (hspan i (mem_leftAnnihilator_singleton.mpr hleft))
      rwa [mul_assoc, hpc, mul_zero, eq_comm] at h
    have hxp : x * p = x := by
      rw [mul_sub, mul_one, sub_eq_zero] at hzero
      exact hzero.symm
    have hxz : x * z = 0 := by simpa only [hxp] using hright
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hxp
    · exact hzann x hxz j hj

/-- If `l(dᵢ)` is essential in `R eᵢ` for finitely many `i`, a nonzero element of all the `R eᵢ` has
a nonzero left multiple that kills every `dᵢ`. -/
theorem annihilator_intersection {ι : Type*} (d e : ι → R)
    (he : ∀ i, IsIdempotentElem (e i))
    (hess : ∀ i, IsEssentialIn (leftAnnihilator {d i}) (Ideal.span {e i}))
    (s : Finset ι) (x : R) (hx : x ≠ 0) (hxe : ∀ i ∈ s, x * e i = x) :
    ∃ t : R, t * x ≠ 0 ∧ ∀ i ∈ s, (t * x) * d i = 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨1, by simpa using hx, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨t, ht0, ht⟩ := exists_smul_mem_of_isEssentialIn (hess i)
      ((TauCeti.mem_span_singleton_iff_mul_eq_self (he i)).mpr (hxe i (Finset.mem_insert_self _ _))) hx
    obtain ⟨w, hw0, hw⟩ := ih (t * x) ht0 fun j hj => by
      rw [mul_assoc, hxe j (Finset.mem_insert_of_mem hj)]
    refine ⟨w * t, by simpa only [mul_assoc] using hw0, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [mul_assoc w, mul_assoc w, show (t * x) * d j = 0 from mem_leftAnnihilator_singleton.mp ht, mul_zero]
    · simpa only [mul_assoc w t x] using hw j hj

/-- On an essential annihilator summand for one summand, its sum with a left regular
element is left regular. -/
theorem add_regular_on {u v f x : R} (hf : IsIdempotentElem f)
    (hess : IsEssentialIn (leftAnnihilator {v}) (Ideal.span {f}))
    (hu : ∀ x : R, x * u = 0 → x = 0)
    (hxf : x * f = x) (h : x * (u + v) = 0) : x = 0 := by
  by_contra hx
  obtain ⟨t, ht0, ht⟩ := exists_smul_mem_of_isEssentialIn hess
    ((TauCeti.mem_span_singleton_iff_mul_eq_self hf).mpr hxf) hx
  apply ht0
  apply hu
  have ht' : (t * x) * v = 0 := mem_leftAnnihilator_singleton.mp ht
  have h' : (t * x) * (u + v) = 0 := by rw [mul_assoc, h, mul_zero]
  rwa [mul_add, ht', add_zero] at h'

/-- The right annihilator version of `splice_kernel`. -/
theorem splice_kernel_right {e u v x : R} (he : IsIdempotentElem e)
    (hc : ∀ y : R, e * y = y * e)
    (h : ((1 - e) * u + e * v) * x = 0) :
    u * ((1 - e) * x) = 0 ∧ v * (e * x) = 0 := by
  have he' : IsIdempotentElem (op e) := by simpa [IsIdempotentElem] using congrArg op he.eq
  have hc' (y : Rᵐᵒᵖ) : op e * y = y * op e :=
    unop_injective ((hc y.unop).symm)
  have hec (y : R) : (1 - e) * y = y * (1 - e) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hc]
  have h' : op x * ((1 - op e) * op u + op e * op v) = 0 := by
    apply unop_injective
    simpa only [unop_mul, unop_add, unop_sub, unop_one, unop_op, unop_zero, ← hec u, ← hc v]
      using h
  obtain ⟨hu, hv⟩ := splice_kernel he' hc' h'
  exact ⟨by simpa using congrArg unop hu, by simpa using congrArg unop hv⟩

/-- In an Abelian ring that is CS on both sides, let `D` be closed under sums and left
multiplication by idempotents. If `D` contains an element with zero left annihilator and one with
zero right annihilator, it contains a regular element. -/
theorem regular_splice (h40 : P_40 R) (hL : IsCSRing R) (hR : IsCSRing Rᵐᵒᵖ)
    (D : Set R) (hadd : ∀ {a b}, a ∈ D → b ∈ D → a + b ∈ D)
    (hmul : ∀ {e z}, IsIdempotentElem e → z ∈ D → e * z ∈ D)
    {u v : R} (hDu : u ∈ D) (hDv : v ∈ D)
    (hu : ∀ x : R, x * u = 0 → x = 0) (hv : ∀ x : R, v * x = 0 → x = 0) :
    ∃ z ∈ D, z ∈ nonZeroDivisors R := by
  obtain ⟨e', he', heess⟩ := exists_idem_isEssentialIn hR (leftAnnihilator {op u})
  obtain ⟨f, hf, hfess⟩ := exists_idem_isEssentialIn hL (leftAnnihilator {v})
  let e := e'.unop
  have he : IsIdempotentElem e := by simpa [e, IsIdempotentElem] using congrArg unop he'.eq
  have hc := h40 _ he
  have hfc := h40 _ hf
  let w := (1 - f) * v + f * (u + v)
  let z := (1 - e) * u + e * w
  refine ⟨z, hadd (hmul he.one_sub hDu)
    (hmul he (hadd (hmul hf.one_sub hDv) (hmul hf (hadd hDu hDv)))),
    mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := splice_kernel_right he hc hx
    have huxe := (TauCeti.mem_span_singleton_iff_mul_eq_self he').mp
      (heess.le (mem_leftAnnihilator_singleton.mpr (unop_injective hx₁)))
    have hx₀ : (1 - e) * x = 0 := by
      have hh : e * ((1 - e) * x) = (1 - e) * x := congrArg unop huxe
      rwa [← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul, eq_comm] at hh
    obtain ⟨hy₁, hy₂⟩ := splice_kernel_right hf hfc hx₂
    have hy₀ := hv _ hy₁
    have hy : f * (e * x) = e * x := by rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at hy₀
    rw [hy] at hy₂
    have hxₑ : e * x = 0 := by
      have h := add_regular_on he' heess (fun y hy => unop_injective (hv _ (congrArg unop hy)))
        (x := op (e * x))
        (unop_injective (by change e * (e * x) = e * x; rw [← mul_assoc, he.eq]))
        (by
          change op (e * x) * (op v + op u) = (0 : Rᵐᵒᵖ)
          rw [add_comm]
          exact unop_injective hy₂)
      exact op_injective h
    simpa only [sub_mul, one_mul, hxₑ, sub_zero] using hx₀
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := splice_kernel he hc hx
    obtain ⟨hy₁, hy₂⟩ := splice_kernel hf hfc hx₂
    have hyf := (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp
      (hfess.le (mem_leftAnnihilator_singleton.mpr hy₁))
    have hy₀ : (x * e) * (1 - f) = 0 := by
      rwa [mul_assoc, sub_mul, one_mul, hf.eq, sub_self, mul_zero, eq_comm] at hyf
    have hy₁' : (x * e) * f = x * e := by
      rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at hy₀
    have hxₑ : x * e = 0 := add_regular_on hf hfess hu
      (by rw [mul_assoc (x * e), hf.eq]) hy₂ |> fun h => hy₁'.symm.trans h
    simpa only [mul_sub, mul_one, hxₑ, sub_zero] using hu _ hx₁

end DartLean.AbelianCSPatching
