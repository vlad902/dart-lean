module

public import DartLean.Slop.Radicals.TwoSidedSpan
public import DartLean.Slop.Injectivity.NakayamaPermutation
public import DartLean.Slop.FPF.FPFSemiArtinianHelpers

@[expose] public section

universe u v w

namespace DartLean

/-! # Idempotents with simple top in a semiprimary ring

`J = Ring.jacobson Q`, bars denote images in `Q ⧸ J`, and `topKernel Q e = {x | x e ∈ J}`
(`NakayamaPermutation.lean`), so `Q ⧸ topKernel Q e` is the top of `Q e`.

* `mem_of_isIdempotentElem_of_sub_mem`: an idempotent in `I + (nilpotent)`, for a two-sided ideal
  `I`, lies in `I`.
* `isAtom_span_mk_of_isMaximal_topKernel`: if the top of `Q e` is simple, `ē` generates a minimal
  left ideal.
* `mk_mul_eq_zero_or_eq`: then `ē h ∈ {0, ē}` for every central idempotent `h` of `Q ⧸ J`.
* `mem_jacobson_of_mul_eq_zero`: `0 ≠ x ∈ Q e`, `p ∈ e Q` and `x p = 0` give `p ∈ J`.
* `mem_span_of_nonempty_linearEquiv`: if the tops of `Q a` and `Q b` are isomorphic, `b ∈ Q a Q`. -/

namespace SemiprimaryTop

open MulOpposite TwoSidedSpan

/-! ### Idempotents modulo nilpotents -/

section Idem

variable {Q : Type u} [Ring Q]

/-- If `f` is idempotent and `f - j ∈ I` with `j` nilpotent and `I` two-sided, then
`f ∈ I` (in `Q ⧸ I`, `f̄ = j̄` is idempotent and nilpotent). -/
theorem mem_of_isIdempotentElem_of_sub_mem {I : TwoSidedIdeal Q} {f j : Q}
    (hf : IsIdempotentElem f) (hj : IsNilpotent j) (h : f - j ∈ I) : f ∈ I := by
  let π := Ideal.Quotient.mk I.asIdeal
  have h1 : π f = π j := by
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact TwoSidedIdeal.mem_asIdeal.mpr h
  have h3 : π f = 0 := (hf.map π).eq_zero_of_isNilpotent (h1 ▸ hj.map π)
  rw [Ideal.Quotient.eq_zero_iff_mem] at h3
  exact TwoSidedIdeal.mem_asIdeal.mp h3

/-- Elements of the Jacobson radical of a semiprimary ring are nilpotent. -/
theorem isNilpotent_of_mem_jacobson [IsSemiprimaryRing Q] {x : Q} (hx : x ∈ Ring.jacobson Q) :
    IsNilpotent x := by
  obtain ⟨k, hk⟩ : IsNilpotent (Ring.jacobson Q) := IsSemiprimaryRing.isNilpotent
  refine ⟨k, ?_⟩
  have := Ideal.pow_mem_pow hx k
  rwa [hk, Submodule.zero_eq_bot, Ideal.mem_bot] at this

/-- An idempotent `f` with `f - i ∈ J`, `i ∈ I`, lies in `I`. -/
theorem mem_of_isIdempotentElem_of_sub_mem_jacobson [IsSemiprimaryRing Q] {I : TwoSidedIdeal Q}
    {f i : Q} (hf : IsIdempotentElem f) (hi : i ∈ I) (h : f - i ∈ Ring.jacobson Q) : f ∈ I :=
  mem_of_isIdempotentElem_of_sub_mem hf (isNilpotent_of_mem_jacobson h) (by rwa [sub_sub_cancel])

end Idem

/-! ### Primitive idempotents with simple top -/

section Top

variable {Q : Type u} [Ring Q]

local notation "π" => Ideal.Quotient.mk (Ring.jacobson Q)

theorem not_mem_jacobson_of_isMaximal_topKernel {e : Q} (hmax : (topKernel Q e).IsMaximal) :
    e ∉ Ring.jacobson Q := fun h =>
  hmax.ne_top ((Ideal.eq_top_iff_one _).mpr (mem_topKernel.mpr (by rwa [one_mul])))

/-- If `topKernel Q e` is a maximal left ideal, `Q̄ ē` is a minimal left ideal of `Q̄ = Q ⧸ J`. -/
theorem isAtom_span_mk_of_isMaximal_topKernel {e : Q} (hmax : (topKernel Q e).IsMaximal) :
    IsAtom (Ideal.span {π e}) := by
  refine ⟨fun h => not_mem_jacobson_of_isMaximal_topKernel hmax ?_, fun K hK => ?_⟩
  · have : π e ∈ (⊥ : Ideal (Q ⧸ Ring.jacobson Q)) := h ▸ Ideal.subset_span rfl
    rwa [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
  · by_contra hK0
    obtain ⟨k, hkK, hk0⟩ := (Submodule.ne_bot_iff K).mp hK0
    obtain ⟨y', rfl⟩ := Ideal.mem_span_singleton'.mp (hK.le hkK)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
    have hy : y ∉ topKernel Q e := fun h => hk0 (by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact mem_topKernel.mp h)
    obtain ⟨z, i, hi, hzi⟩ := hmax.exists_inv hy
    have he : π e = π z * (π y * π e) := by
      calc π e = π ((z * y + i) * e) := by rw [hzi, one_mul]
        _ = π z * (π y * π e) := by
          rw [add_mul, map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr (mem_topKernel.mp hi),
            add_zero, map_mul, map_mul, mul_assoc]
    have hle : Ideal.span {π e} ≤ K := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, he]
      exact K.mul_mem_left _ hkK
    exact hK.not_ge hle

/-- For a central idempotent `h` of `Q̄` and `e` with simple top, `ē h ∈ {0, ē}`. -/
theorem mk_mul_eq_zero_or_eq {e : Q} (hmax : (topKernel Q e).IsMaximal)
    {h : Q ⧸ Ring.jacobson Q} (hc : ∀ x, h * x = x * h) (hh : IsIdempotentElem h) :
    π e * h = 0 ∨ π e * h = π e := by
  obtain ⟨h₀, rfl⟩ := Ideal.Quotient.mk_surjective h
  by_cases hk : h₀ ∈ topKernel Q e
  · left
    rw [← hc, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_topKernel.mp hk
  · right
    obtain ⟨z, i, hi, hzi⟩ := hmax.exists_inv hk
    have he : π e = π z * π h₀ * π e := by
      calc π e = π ((z * h₀ + i) * e) := by rw [hzi, one_mul]
        _ = π z * π h₀ * π e := by
          rw [add_mul, map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr (mem_topKernel.mp hi),
            add_zero, map_mul, map_mul]
    calc π e * π h₀ = π z * π h₀ * (π e * π h₀) := by
          conv_lhs => rw [he]
          simp only [mul_assoc]
      _ = π z * (π h₀ * π h₀) * π e := by rw [← hc (π e)]; simp only [mul_assoc]
      _ = π e := by rw [hh.eq, ← he]

/-- In a semiprimary ring, let `e` be an idempotent with simple top.  If `0 ≠ x ∈ Q e`,
`p ∈ e Q` and `x p = 0`, then `p ∈ J`.  (Otherwise `ē Q̄` is a minimal right ideal containing
`p̄ ≠ 0`, so `e = p q + j` with `j ∈ J`, and `x = x e = x j = x jᴺ = 0`.) -/
theorem mem_jacobson_of_mul_eq_zero [IsSemiprimaryRing Q] {e : Q} (he : IsIdempotentElem e)
    (hmax : (topKernel Q e).IsMaximal) {x p : Q} (hx : x * e = x) (hx0 : x ≠ 0)
    (hp : e * p = p) (hxp : x * p = 0) : p ∈ Ring.jacobson Q := by
  by_contra hpJ
  have hsemi : ∀ a : Q ⧸ Ring.jacobson Q, (∀ r, a * r * a = 0) → a = 0 := fun a ha =>
    eq_zero_of_forall_mul_mul_eq_zero (IsSemisimpleRing.jacobson_eq_bot _) ha
  have hA := FPFSemiArtinian.isAtom_span_singleton_op_of_semiprime hsemi (he.map π)
    (isAtom_span_mk_of_isMaximal_topKernel hmax)
  have hp0 : op (π p) ≠ 0 := by
    intro h
    rw [op_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem] at h
    exact hpJ h
  have hle : Ideal.span {op (π p)} ≤ Ideal.span {op (π e)} := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton']
    exact ⟨op (π p), by rw [← op_mul, ← map_mul, hp]⟩
  have heq := (hA.le_iff.mp hle).resolve_left (by
    intro h; exact hp0 (Ideal.span_singleton_eq_bot.mp h))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (heq ▸ Ideal.subset_span rfl :
    op (π e) ∈ Ideal.span {op (π p)})
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (unop c)
  set j := e - p * q with hj
  have hjJ : j ∈ Ring.jacobson Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hj, map_sub, map_mul, hq, sub_eq_zero]
    have := congrArg unop hc
    rw [unop_mul, unop_op, unop_op] at this
    exact this.symm
  have hxj : x * j = x := by rw [hj, mul_sub, ← mul_assoc, hxp, zero_mul, sub_zero, hx]
  have hpow : ∀ n : ℕ, x * j ^ n = x := fun n => by
    induction n with
    | zero => rw [pow_zero, mul_one]
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, hxj]
  obtain ⟨N, hN⟩ := isNilpotent_of_mem_jacobson hjJ
  exact hx0 (by rw [← hpow N, hN, mul_zero])

end Top

/-! ### Isomorphic tops -/

section Rel

variable {Q : Type u} [Ring Q] [IsSemiprimaryRing Q]

/-- If the tops `Q ⧸ topKernel Q a` and `Q ⧸ topKernel Q b` of idempotents `a`, `b` are
isomorphic, then `b ∈ Q a Q`.  (With `φ(1̄) = ȳ`: `a ȳ = ȳ` as `1̄ = ā`, and `1̄ = c ȳ` by
surjectivity, so `b ≡ c a y b` modulo `J`; then `mem_of_isIdempotentElem_of_sub_mem_jacobson`.) -/
theorem mem_span_of_nonempty_linearEquiv {a b : Q} (ha : IsIdempotentElem a)
    (hb : IsIdempotentElem b)
    (hrel : Nonempty ((Q ⧸ topKernel Q a) ≃ₗ[Q] (Q ⧸ topKernel Q b))) :
    b ∈ TwoSidedIdeal.span {a} := by
  obtain ⟨φ⟩ := hrel
  have h1a : (Submodule.Quotient.mk 1 : Q ⧸ topKernel Q a) = Submodule.Quotient.mk a := by
    rw [Submodule.Quotient.eq, mem_topKernel, sub_mul, one_mul, ha.eq, sub_self]
    exact Submodule.zero_mem _
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (φ (Submodule.Quotient.mk 1))
  obtain ⟨c', hc'⟩ := φ.surjective (Submodule.Quotient.mk 1)
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c'
  have hay : (Submodule.Quotient.mk (a * y) : Q ⧸ topKernel Q b) = Submodule.Quotient.mk y := by
    rw [← smul_eq_mul, Submodule.Quotient.mk_smul, hy, ← map_smul, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, mul_one, ← h1a]
  have hcy : (Submodule.Quotient.mk (c * y) : Q ⧸ topKernel Q b) = Submodule.Quotient.mk 1 := by
    rw [← hc', ← smul_eq_mul, Submodule.Quotient.mk_smul, hy, ← map_smul,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [Submodule.Quotient.eq, mem_topKernel] at hay hcy
  refine mem_of_isIdempotentElem_of_sub_mem_jacobson hb (i := c * a * (y * b))
    (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _
      (TwoSidedIdeal.subset_span rfl))) ?_
  have : b - c * a * (y * b) = -((c * y - 1) * b) - c * ((a * y - y) * b) := by noncomm_ring
  rw [this]
  exact sub_mem (neg_mem hcy) (Ideal.mul_mem_left _ _ hay)

/-- `Q a Q ⊆ ι(R)` and isomorphic tops give `Q b Q ⊆ ι(R)`. -/
theorem forall_mul_mem_range_of_nonempty_linearEquiv {R : Type v} [Ring R] {ι : R →+* Q}
    {a b : Q} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (hrel : Nonempty ((Q ⧸ topKernel Q a) ≃ₗ[Q] (Q ⧸ topKernel Q b)))
    (hA : ∀ p q, p * a * q ∈ Set.range ι) : ∀ p q, p * b * q ∈ Set.range ι :=
  forall_mul_mem_range_of_mem_span hA (mem_span_of_nonempty_linearEquiv ha hb hrel)

end Rel

end SemiprimaryTop

end DartLean
