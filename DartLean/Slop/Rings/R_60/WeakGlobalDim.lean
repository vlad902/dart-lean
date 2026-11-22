module

public import DartLean.Slop.Rings.R_60.Coherent
public import DartLean.Slop.Rings.R_60.Supp
public import DartLean.Slop.Rings.R_60.Properties
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.EReal.Inv

@[expose] public section

/-! # `RING_000060` has infinite weak global dimension

Write `p = p₀` (an odd prime), `a = X^{1/p}`, `b = X^{1/2}`.  Inside `M` sits the cusp-like
numerical monoid `M₁ = ⟨1/p, 1/2⟩` (`R_60.Mn prm 1`, a copy of `⟨2, p⟩`), and `M` is a free
`M₁`-set (`R_60.exists_decomp`, `R_60.eq_of_decomp`).  From this:

* **colon**: `(a) : b = (a, b)` in `R_60`.  On exponents: `m + 1/2 ∈ 1/p + M` forces
  `m ∈ (1/p + M) ∪ (1/2 + M)` (`colon_monoid`; the only bad case `m ∈ basis`, i.e. `α = 0`,
  would give `1/2 = α' + 1/p` in `M₁`, impossible as `p` is odd);
* **non-flatness**: neither of `a`, `b` divides the other (`1/2 - 1/p ∉ M` is the same
  computation, `1/p < 1/2`), so `(a, b)` is not flat over the local ring `R_60`
  (`ColonLoop.not_flat_span_pair_of_not_dvd`).

`ColonLoop.weakGlobalDim_eq_top_of_colon_pair` then gives `w.gl.dim R_60 = ∞`: the module
`R ⧸ (a, b)` has the periodic resolution `… → R →(a,−b)… ` of the cusp. -/

namespace DartLean

namespace R_60

open R_60 R_60 R_60 R_60 AddMonoidAlgebra

variable {prm : Param}

theorem gen0_eq : gen prm 0 = ((pr prm 0 : ℕ) : ℚ≥0)⁻¹ := by simp [gen, pr]

theorem dy1_eq : dy 1 = (2 : ℚ≥0)⁻¹ := by simp [dy]

/-- `1/2 ≠ c/p + s/2 + 1/p` (`p` odd). -/
theorem dy1_ne (c s : ℕ) : dy 1 ≠ c • gen prm 0 + s • dy 1 + gen prm 0 := by
  intro h
  obtain ⟨k, hk, -⟩ := R_60.exists_k (prm := prm)
  have hp : (0 : ℚ) < ((pr prm 0 : ℕ) : ℚ) := by exact_mod_cast pr_pos prm 0
  rw [gen0_eq, dy1_eq, nsmul_eq_mul, nsmul_eq_mul] at h
  have h' := congrArg (fun x : ℚ≥0 => (x : ℚ)) h
  push_cast at h'
  field_simp at h'
  have h'' : ((pr prm 0 : ℕ) : ℚ) = 2 * c + s * (pr prm 0 : ℕ) + 2 := by linarith
  have h3 : (pr prm 0 : ℕ) = 2 * c + s * pr prm 0 + 2 := by exact_mod_cast h''
  rcases s with _ | s
  · omega
  · nlinarith

theorem Mn1_form {a : ℚ≥0} (ha : a ∈ Mn prm 1) : ∃ c s : ℕ, a = c • gen prm 0 + s • dy 1 := by
  obtain ⟨c, hc, s, rfl⟩ := ha
  refine ⟨c 0, s, ?_⟩
  rw [ev_eq_sum_range prm hc, Finset.sum_range_one]

/-- **The colon on exponents.** -/
theorem colon_monoid {m m' : ℚ≥0} (hm : m ∈ M prm) (hm' : m' ∈ M prm)
    (h : m + dy 1 = gen prm 0 + m') :
    (∃ n ∈ M prm, m = gen prm 0 + n) ∨ (∃ n ∈ M prm, m = dy 1 + n) := by
  obtain ⟨α, hα, β, hβ, rfl⟩ := exists_decomp hm 1
  obtain ⟨α', hα', β', hβ', rfl⟩ := exists_decomp hm' 1
  have h1 : (α + dy 1) + β = (α' + gen prm 0) + β' := by
    rw [add_right_comm, h, ← add_assoc, add_comm (gen prm 0) α']
  have hbb := eq_of_decomp ((Mn prm 1).add_mem hα (dy_mem_Mn 1))
    ((Mn prm 1).add_mem hα' (gen_mem_Mn (by norm_num))) hβ hβ' h1
  subst hbb
  have h2 : α + dy 1 = α' + gen prm 0 := add_right_cancel h1
  obtain ⟨c, s, rfl⟩ := Mn1_form hα
  have hβM := hβ.mem_M
  rcases s with _ | s
  · rcases c with _ | c
    · obtain ⟨c', s', rfl⟩ := Mn1_form hα'
      exact absurd (by simpa using h2) (dy1_ne c' s')
    · left
      refine ⟨c • gen prm 0 + β, (M prm).add_mem ((M prm).nsmul_mem (gen_mem_M prm 0) _) hβM, ?_⟩
      rw [succ_nsmul]; simp only [zero_smul, add_zero]; rw [add_comm (c • gen prm 0)]; ring
  · right
    refine ⟨c • gen prm 0 + s • dy 1 + β, (M prm).add_mem ((M prm).add_mem
      ((M prm).nsmul_mem (gen_mem_M prm 0) _) ((M prm).nsmul_mem (dy_mem_M prm 1) _)) hβM, ?_⟩
    rw [succ_nsmul]; ring

/-- `1/2 ∉ 1/p + M`. -/
theorem dy1_notMem {n : ℚ≥0} (hn : n ∈ M prm) : dy 1 ≠ gen prm 0 + n := by
  intro h
  obtain ⟨α, hα, β, hβ, rfl⟩ := exists_decomp hn 1
  have h1 : (dy 1) + 0 = (α + gen prm 0) + β := by rw [add_zero, h]; ring
  have hβ0 : IsB prm 1 0 := ⟨0, fun i => by simp [pr_pos], by simp, 1, 0, le_rfl, by simp,
    by simp⟩
  have hbb := eq_of_decomp (dy_mem_Mn 1) ((Mn prm 1).add_mem hα (gen_mem_Mn (by norm_num)))
    hβ0 hβ h1
  subst hbb
  obtain ⟨c', s', rfl⟩ := Mn1_form hα
  exact dy1_ne c' s' (by simpa using h1)

/-- `1/p < 1/2`. -/
theorem gen0_lt : gen prm 0 < dy 1 := by
  obtain ⟨k, hk, hk1⟩ := R_60.exists_k (prm := prm)
  rw [gen0_eq, dy1_eq, hk]
  apply inv_strictAnti₀ (by norm_num)
  have : (2 : ℚ≥0) < ((2 * k + 1 : ℕ) : ℚ≥0) := by exact_mod_cast (by omega : 2 < 2 * k + 1)
  exact this

/-! ### Ring level -/

/-- `a = X^{1/p}` and `b = X^{1/2}` in `R_60`. -/
noncomputable def aR (prm : Param) : R_60 prm :=
  algebraMap (S prm) (R_60 prm) (mS (gen prm 0) (gen_mem_M prm 0))

noncomputable def bR (prm : Param) : R_60 prm :=
  algebraMap (S prm) (R_60 prm) (mS (dy 1) (dy_mem_M prm 1))

/-- `1/p + M`. -/
def Aset (prm : Param) : Set ℚ≥0 := {q | ∃ n ∈ M prm, q = gen prm 0 + n}

theorem Aset_add : ∀ a ∈ Aset prm, ∀ m ∈ M prm, a + m ∈ Aset prm := by
  rintro a ⟨n, hn, rfl⟩ m hm
  exact ⟨n + m, (M prm).add_mem hn hm, add_assoc _ _ _⟩

/-- `1/2 + M`. -/
def Bset (prm : Param) : Set ℚ≥0 := {q | ∃ n ∈ M prm, q = dy 1 + n}

theorem Bset_add : ∀ a ∈ Bset prm, ∀ m ∈ M prm, a + m ∈ Bset prm := by
  rintro a ⟨n, hn, rfl⟩ m hm
  exact ⟨n + m, (M prm).add_mem hn hm, add_assoc _ _ _⟩

theorem ABset_add : ∀ a ∈ Aset prm ∪ Bset prm, ∀ m ∈ M prm, a + m ∈ Aset prm ∪ Bset prm := by
  rintro a (h | h) m hm
  · exact Or.inl (Aset_add a h m hm)
  · exact Or.inr (Bset_add a h m hm)

theorem span_a_le : Ideal.span {aR prm} ≤
    (suppIdeal prm (Aset prm) Aset_add).map (algebraMap (S prm) (R_60 prm)) := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact Ideal.mem_map_of_mem _ (mS_mem_suppIdeal _ ⟨0, (M prm).zero_mem, (add_zero _).symm⟩)

theorem span_b_le : Ideal.span {bR prm} ≤
    (suppIdeal prm (Bset prm) Bset_add).map (algebraMap (S prm) (R_60 prm)) := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact Ideal.mem_map_of_mem _ (mS_mem_suppIdeal _ ⟨0, (M prm).zero_mem, (add_zero _).symm⟩)

theorem not_a_dvd_b : ¬ aR prm ∣ bR prm := by
  intro h
  have hm := mem_of_mS_mem_map (dy_mem_M prm 1)
    (span_a_le (Ideal.mem_span_singleton.mpr h))
  obtain ⟨n, hn, he⟩ := hm
  exact dy1_notMem hn he

theorem not_b_dvd_a : ¬ bR prm ∣ aR prm := by
  intro h
  have hm := mem_of_mS_mem_map (gen_mem_M prm 0)
    (span_b_le (Ideal.mem_span_singleton.mpr h))
  obtain ⟨n, hn, he⟩ := hm
  have : dy 1 ≤ gen prm 0 := he ▸ le_self_add
  exact absurd gen0_lt (not_lt.mpr this)

/-- Elements of `k[M]` supported in `(1/p + M) ∪ (1/2 + M)` lie in `(Xᵃ, Xᵇ)`. -/
theorem mem_span_of_support (x : Amb prm) (hxS : x ∈ S prm)
    (hx : ↑x.coeff.support ⊆ Aset prm ∪ Bset prm) :
    (⟨x, hxS⟩ : S prm) ∈ Ideal.span {mS (gen prm 0) (gen_mem_M prm 0),
      mS (dy 1) (dy_mem_M prm 1)} := by
  classical
  induction x using AddMonoidAlgebra.induction with
  | zero => exact Submodule.zero_mem _
  | single_add m r x hm hr ih =>
    have hxm : x.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
    have hmem : ∀ e ∈ x.coeff.support, e ∈ (single m r + x).coeff.support := by
      intro e he
      by_cases hem : e = m
      · exact absurd (hem ▸ he) hm
      · simp only [Finsupp.mem_support_iff] at he ⊢
        simpa [Finsupp.single_apply, Ne.symm hem] using he
    have hmS : m ∈ (single m r + x).coeff.support := by
      simp [Finsupp.mem_support_iff, hxm, hr]
    have hxS' : x ∈ S prm := mem_S_iff.mpr fun e he => mem_S_iff.mp hxS (hmem e he)
    have hx' : ↑x.coeff.support ⊆ Aset prm ∪ Bset prm := fun e he => hx (hmem e he)
    have hmAB : m ∈ Aset prm ∪ Bset prm := hx hmS
    have hsingle : single m r = algebraMap prm.k (Amb prm) r * mono prm m := by
      rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, mono, AddMonoidAlgebra.of',
        AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      rfl
    have hsS : single m r ∈ S prm := by
      rw [hsingle]; exact mul_mem (Subalgebra.algebraMap_mem _ r) (mono_mem_S (mem_S_iff.mp hxS hmS))
    have he : (⟨single m r + x, hxS⟩ : S prm) = ⟨single m r, hsS⟩ + ⟨x, hxS'⟩ := rfl
    rw [he]
    refine Submodule.add_mem _ ?_ (ih hxS' hx')
    rcases hmAB with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
    · have : (⟨single (gen prm 0 + n) r, hsS⟩ : S prm) =
          algebraMap prm.k (S prm) r * mS n hn * mS (gen prm 0) (gen_mem_M prm 0) :=
        Subtype.ext (by
          change single (gen prm 0 + n) r = algebraMap prm.k (Amb prm) r * mono prm n *
            mono prm (gen prm 0)
          rw [hsingle, mul_assoc, ← mono_add, add_comm])
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · have : (⟨single (dy 1 + n) r, hsS⟩ : S prm) =
          algebraMap prm.k (S prm) r * mS n hn * mS (dy 1) (dy_mem_M prm 1) :=
        Subtype.ext (by
          change single (dy 1 + n) r = algebraMap prm.k (Amb prm) r * mono prm n *
            mono prm (dy 1)
          rw [hsingle, mul_assoc, ← mono_add, add_comm])
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

theorem map_span_pair :
    (Ideal.span {mS (gen prm 0) (gen_mem_M prm 0), mS (dy 1) (dy_mem_M prm 1)}).map
      (algebraMap (S prm) (R_60 prm)) = Ideal.span {aR prm, bR prm} := by
  rw [Ideal.map_span, Set.image_pair]; rfl

/-- **`(a) : b = (a, b)` in `R_60`.** -/
theorem colon (r : R_60 prm) :
    r * bR prm ∈ Ideal.span {aR prm} ↔ r ∈ Ideal.span {aR prm, bR prm} := by
  constructor
  · intro h
    obtain ⟨s, t, rfl⟩ := IsLocalization.exists_mk'_eq (T prm) r
    -- `s · Xᵇ` lies in the extension of `suppIdeal (1/p + M)`.
    have h1 : algebraMap (S prm) (R_60 prm) (s * mS (dy 1) (dy_mem_M prm 1)) ∈
        (suppIdeal prm (Aset prm) Aset_add).map (algebraMap (S prm) (R_60 prm)) := by
      have : algebraMap (S prm) (R_60 prm) (s * mS (dy 1) (dy_mem_M prm 1)) =
          (IsLocalization.mk' (R_60 prm) s t * bR prm) * algebraMap (S prm) (R_60 prm) t := by
        rw [map_mul, bR, mul_right_comm, IsLocalization.mk'_spec]
      rw [this]
      exact Ideal.mul_mem_right _ _ (span_a_le h)
    obtain ⟨⟨⟨y, hy⟩, t'⟩, hyt⟩ := (IsLocalization.mem_map_algebraMap_iff (T prm) (R_60 prm)).mp h1
    have heq : s * mS (dy 1) (dy_mem_M prm 1) * (t' : S prm) = y := by
      apply R_60.algebraMap_injective prm
      rw [map_mul]; exact hyt
    -- so `s t'` is supported in `(1/p + M) ∪ (1/2 + M)`.
    have hsupp : ↑((s * (t' : S prm) : S prm) : Amb prm).coeff.support ⊆
        Aset prm ∪ Bset prm := by
      intro q hq
      have hqM : q ∈ M prm := mem_S_iff.mp (s * (t' : S prm)).property hq
      have hq' : q + dy 1 ∈ ((y : S prm) : Amb prm).coeff.support := by
        rw [← heq, Finsupp.mem_support_iff]
        change ((s : Amb prm) * mono prm (dy 1) * ((t' : S prm) : Amb prm)).coeff (q + dy 1) ≠ 0
        rw [mul_right_comm, coeff_mul_mono]
        simp only [le_add_self, ite_true, add_tsub_cancel_right]
        exact Finsupp.mem_support_iff.mp hq
      obtain ⟨n, hn, hqn⟩ := hy _ hq'
      rcases colon_monoid hqM hn hqn with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hst := mem_span_of_support _ (s * (t' : S prm)).property hsupp
    have hst' : algebraMap (S prm) (R_60 prm) (s * t') ∈ Ideal.span {aR prm, bR prm} := by
      rw [← map_span_pair]; exact Ideal.mem_map_of_mem _ hst
    have hr : IsLocalization.mk' (R_60 prm) s t =
        algebraMap (S prm) (R_60 prm) (s * t') *
          IsLocalization.mk' (R_60 prm) (1 : S prm) (t * t') := by
      rw [← IsLocalization.mk'_eq_mul_mk'_one, IsLocalization.mk'_eq_iff_eq]
      simp only [Submonoid.coe_mul, map_mul]
      ring
    rw [hr]
    exact Ideal.mul_mem_right _ _ hst'
  · intro h
    obtain ⟨s, t, rfl⟩ := Ideal.mem_span_pair.mp h
    -- `b² = X¹ = Xᵃ · X^{(p-1)/p}`.
    have hp1 : (pr prm 0 - 1) • gen prm 0 ∈ M prm := (M prm).nsmul_mem (gen_mem_M prm 0) _
    have hbb : bR prm * bR prm =
        aR prm * algebraMap (S prm) (R_60 prm) (mS _ hp1) := by
      simp only [bR, aR, ← map_mul]
      congr 1
      rw [← mS_add, ← mS_add]
      apply mS_eq
      have h2 := dy_add_self (i := 0)
      have hp : (pr prm 0) • gen prm 0 = 1 := by
        rw [gen0_eq, nsmul_eq_mul]
        exact mul_inv_cancel₀ (by exact_mod_cast (pr_pos prm 0).ne')
      rw [h2, ← succ_nsmul', Nat.sub_add_cancel (pr_pos prm 0)]
      simpa [dy] using hp.symm
    rw [Ideal.mem_span_singleton']
    refine ⟨s * bR prm + t * algebraMap (S prm) (R_60 prm) (mS _ hp1), ?_⟩
    linear_combination (-t) * hbb

theorem aR_ne_zero : aR prm ≠ 0 := by
  intro h
  have := mem_of_mS_mem_map (A := Bset prm) (hA := Bset_add) (gen_mem_M prm 0)
    (by rw [show algebraMap (S prm) (R_60 prm) (mS (gen prm 0) (gen_mem_M prm 0)) = 0 from h];
        exact Submodule.zero_mem _)
  obtain ⟨n, hn, he⟩ := this
  have : dy 1 ≤ gen prm 0 := he ▸ le_self_add
  exact absurd gen0_lt (not_lt.mpr this)

end R_60

end DartLean
