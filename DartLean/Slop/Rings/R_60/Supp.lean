module

public import DartLean.Slop.Rings.R_60.Primes

@[expose] public section

/-! # Exponent bookkeeping for `RING_000060`

* `suppIdeal A`: for an exponent set `A` with `A + M ⊆ A`, the ideal of `k[M]` of elements
  supported in `A`; `mem_of_mS_mem_map`: if `Xᵃ` lies in its extension to `R`, then `a ∈ A`
  (clear the unit denominator `t` and read off the coefficient `t(0) ≠ 0` of `Xᵃ` in `Xᵃ t`).
* `exists_gen_add`: a nonzero `m ∈ M` is `1/(2ⁱpᵢ) + m'` with `m' ∈ M`.
* `JS n`: the ideal `(X^{g_0}, …, X^{g_n})` of `k[M]`; every element of `k[M]` minus its constant
  term lies in some `JS n` (`exists_sub_constTerm_mem_JS`). -/

namespace DartLean

namespace R_60

open R_60 AddMonoidAlgebra

variable {prm : Param}

/-- Elements of `k[M]` supported in `A`. -/
noncomputable def suppIdeal (prm : Param) (A : Set ℚ≥0)
    (hA : ∀ a ∈ A, ∀ m ∈ M prm, a + m ∈ A) : Ideal (S prm) where
  carrier := {s | ∀ a ∈ (s : Amb prm).coeff.support, a ∈ A}
  add_mem' := by
    intro x y hx hy a ha
    rcases Finset.mem_union.mp (Finsupp.support_add ha) with h | h
    · exact hx a h
    · exact hy a h
  zero_mem' := by intro a ha; simp at ha
  smul_mem' := by
    classical
    intro r x hx a ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp
      (support_coeff_mul_subset (r : Amb prm) (x : Amb prm) ha)
    rw [add_comm]
    exact hA c (hx c hc) b (mem_S_iff.mp r.property hb)

theorem mem_suppIdeal {A : Set ℚ≥0} {hA : ∀ a ∈ A, ∀ m ∈ M prm, a + m ∈ A} {s : S prm} :
    s ∈ suppIdeal prm A hA ↔ ∀ a ∈ (s : Amb prm).coeff.support, a ∈ A := Iff.rfl

theorem mS_mem_suppIdeal {A : Set ℚ≥0} {hA : ∀ a ∈ A, ∀ m ∈ M prm, a + m ∈ A} {a : ℚ≥0}
    (ha : a ∈ M prm) (haA : a ∈ A) : mS a ha ∈ suppIdeal prm A hA := by
  intro b hb
  change b ∈ (mono prm a).coeff.support at hb
  rw [R_60.mono_coeff_support, Finset.mem_singleton] at hb
  exact hb ▸ haA

theorem coeff_mono_mul (a : ℚ≥0) (t : Amb prm) : (mono prm a * t).coeff a = t.coeff 0 := by
  have h := congrArg (fun z : Amb prm => z.coeff 0) (of'_mul_divOf a t)
  simp only [coeff_divOf, add_zero] at h
  exact h

/-- **A monomial in the extension of `suppIdeal A` has its exponent in `A`.** -/
theorem mem_of_mS_mem_map {A : Set ℚ≥0} {hA : ∀ a ∈ A, ∀ m ∈ M prm, a + m ∈ A} {a : ℚ≥0}
    (ha : a ∈ M prm)
    (h : algebraMap (S prm) (R_60 prm) (mS a ha) ∈
      (suppIdeal prm A hA).map (algebraMap (S prm) (R_60 prm))) : a ∈ A := by
  obtain ⟨⟨⟨y, hy⟩, t⟩, hyt⟩ := (IsLocalization.mem_map_algebraMap_iff (T prm) (R_60 prm)).mp h
  have heq : mS a ha * (t : S prm) = y := by
    apply R_60.algebraMap_injective prm
    rw [map_mul]; exact hyt
  have ht : constTerm prm (t : S prm) ≠ 0 := t.property
  rw [constTerm_apply] at ht
  refine hy a (Finsupp.mem_support_iff.mpr ?_)
  rw [← heq]
  change (mono prm a * ((t : S prm) : Amb prm)).coeff a ≠ 0
  rw [coeff_mono_mul]
  exact ht

/-- A nonzero element of `M` is a generator plus an element of `M`. -/
theorem exists_gen_add {m : ℚ≥0} (hm : m ∈ M prm) (h0 : m ≠ 0) :
    ∃ i, ∃ m' ∈ M prm, m = gen prm i + m' := by
  induction hm using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨i, 0, (M prm).zero_mem, (add_zero _).symm⟩
  | zero => exact absurd rfl h0
  | add x y hx hy ihx ihy =>
    by_cases hx0 : x = 0
    · subst hx0
      obtain ⟨i, m', hm', he⟩ := ihy (by simpa using h0)
      exact ⟨i, m', hm', by rw [zero_add, he]⟩
    · obtain ⟨i, m', hm', he⟩ := ihx hx0
      exact ⟨i, m' + y, (M prm).add_mem hm' hy, by rw [he, add_assoc]⟩

/-- `(X^{g_0}, …, X^{g_n})` in `k[M]`. -/
noncomputable def JS (prm : Param) (n : ℕ) : Ideal (S prm) :=
  Ideal.span (Set.range fun i : Fin (n + 1) => mS (gen prm i) (gen_mem_M prm i))

theorem mS_gen_mem_JS {i n : ℕ} (h : i ≤ n) : mS (gen prm i) (gen_mem_M prm i) ∈ JS prm n :=
  Ideal.subset_span ⟨⟨i, Nat.lt_succ_of_le h⟩, rfl⟩

theorem JS_mono : Monotone (JS prm) := by
  intro m n hmn
  rw [JS, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact mS_gen_mem_JS (Nat.le_of_lt_succ (lt_of_lt_of_le i.isLt (Nat.succ_le_succ hmn)))

theorem exists_sub_constTerm_mem_JS (s : S prm) :
    ∃ n, s - algebraMap prm.k (S prm) (constTerm prm s) ∈ JS prm n := by
  obtain ⟨x, hx⟩ := s
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (⟨mono prm 0, mono_mem_S hm⟩ : S prm) = 1 := Subtype.ext (by simp)
      refine ⟨0, ?_⟩
      rw [h1, map_one, map_one, sub_self]
      exact Submodule.zero_mem _
    · have hc : constTerm prm ⟨mono prm m, mono_mem_S hm⟩ = 0 := constTerm_mS hm hm0
      rw [hc, map_zero, sub_zero]
      obtain ⟨i, m', hm', rfl⟩ := exists_gen_add hm hm0
      refine ⟨i, ?_⟩
      have : (⟨mono prm (gen prm i + m'), mono_mem_S hm⟩ : S prm) =
          mS (gen prm i) (gen_mem_M prm i) * mS m' hm' := Subtype.ext (mono_add _ _)
      rw [this]
      exact Ideal.mul_mem_right _ _ (mS_gen_mem_JS le_rfl)
  | algebraMap r =>
    refine ⟨0, ?_⟩
    have : (⟨algebraMap prm.k (Amb prm) r, Subalgebra.algebraMap_mem _ r⟩ : S prm) =
        algebraMap prm.k (S prm) r := rfl
    rw [this, show constTerm prm (algebraMap prm.k (S prm) r) = r by
      simp [constTerm], sub_self]
    exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    obtain ⟨n, hn⟩ := ihx
    obtain ⟨n', hn'⟩ := ihy
    refine ⟨max n n', ?_⟩
    have h : (⟨x + y, add_mem hx hy⟩ : S prm) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [h, map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ (JS_mono (le_max_left n n') hn) (JS_mono (le_max_right n n') hn')
  | mul x y hx hy ihx ihy =>
    obtain ⟨n, hn⟩ := ihx
    obtain ⟨n', hn'⟩ := ihy
    refine ⟨max n n', ?_⟩
    have h : (⟨x * y, mul_mem hx hy⟩ : S prm) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [h, map_mul, map_mul]
    have : (⟨x, hx⟩ : S prm) * ⟨y, hy⟩ - algebraMap prm.k (S prm) (constTerm prm ⟨x, hx⟩) *
        algebraMap prm.k (S prm) (constTerm prm ⟨y, hy⟩) =
        (⟨x, hx⟩ - algebraMap prm.k (S prm) (constTerm prm ⟨x, hx⟩)) * ⟨y, hy⟩ +
        algebraMap prm.k (S prm) (constTerm prm ⟨x, hx⟩) *
          (⟨y, hy⟩ - algebraMap prm.k (S prm) (constTerm prm ⟨y, hy⟩)) := by ring
    rw [this]
    exact Submodule.add_mem _ (Ideal.mul_mem_right _ _ (JS_mono (le_max_left n n') hn))
      (Ideal.mul_mem_left _ _ (JS_mono (le_max_right n n') hn'))

/-- An element of the maximal ideal of `R` is `s/t` with `constTerm s = 0`. -/
theorem exists_of_mem_maximalIdeal {x : R_60 prm} (hx : x ∈ IsLocalRing.maximalIdeal (R_60 prm)) :
    ∃ (s : S prm) (t : T prm), constTerm prm s = 0 ∧ IsLocalization.mk' (R_60 prm) s t = x := by
  obtain ⟨s, t, rfl⟩ := IsLocalization.exists_mk'_eq (T prm) x
  refine ⟨s, t, ?_, rfl⟩
  by_contra hc
  apply (IsLocalRing.mem_maximalIdeal _).mp hx
  have hspec := IsLocalization.mk'_spec (R_60 prm) s t
  have hu : IsUnit (IsLocalization.mk' (R_60 prm) s t * algebraMap (S prm) (R_60 prm) t) := by
    rw [hspec]; exact (DartLean.R_60.isUnit_algebraMap_iff prm s).mpr hc
  exact isUnit_of_mul_isUnit_left hu

end R_60

end DartLean
