module

public import DartLean.RingProperties.P_13.Def
public import DartLean.Slop.Regular.StableRange
public import DartLean.Slop.Rings.R_173.Def
public import DartLean.Slop.Endomorphism.EndFinsuppTranspose

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # `RING_000173` is unit regular (`PROP_000013`)

`R_173 = ℚ·1 + FM_ω(ℚ)`.  Write `x = q·1 + f` with `f ∈ FM`, and pick `N` so large that every
nonzero entry of `f` sits inside `[0,N) × [0,N)`.  Let `ι : Mₙ(ℚ) → End ℚ (ℕ →₀ ℚ)` be the
"top-left corner" embedding (`R_173.emb`), a non-unital ring homomorphism whose image is the
set of matrices supported in `[0,N)²`, and put `Q = 1 - ι 1` (the complementary "tail" idempotent).
Then

* `ι A * Q = Q * ι A = 0` for every `A`, and `Q * Q = Q`;
* `x = ι M + q·Q` where `M = q·1 + F` and `F` is the `N × N` block of `f`.

Now `Mₙ(ℚ)` is unit regular (`isUnitRegular_matrix_divisionRing`), so `M = M U M` for a unit `U`
of `Mₙ(ℚ)`.  Setting `c = q⁻¹` (or `c = 1` when `q = 0`), so that `q c q = q` and `c ≠ 0`, the
element `u = ι U + c·Q` is a unit of `R_173` with inverse `ι U⁻¹ + c⁻¹·Q`, and
`x u x = ι (M U M) + (q c q)·Q = ι M + q·Q = x`.

This is DART's own recipe ("use square block diagonal to capture off-diagonal elements"). -/

namespace R_173

variable (N : ℕ)

/-- Restriction of a finitely supported vector to its first `N` coordinates. -/
noncomputable def res : (ℕ →₀ ℚ) →ₗ[ℚ] (Fin N → ℚ) :=
  LinearMap.pi fun i : Fin N => Finsupp.lapply (i : ℕ)

/-- Inclusion of `ℚ^N` as the first `N` coordinates. -/
noncomputable def inc : (Fin N → ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) :=
  ∑ i : Fin N, (Finsupp.lsingle (i : ℕ)).comp (LinearMap.proj i)

@[simp] theorem res_apply (v : ℕ →₀ ℚ) (i : Fin N) : res N v i = v (i : ℕ) := rfl

theorem inc_apply (w : Fin N → ℚ) :
    inc N w = ∑ i : Fin N, Finsupp.single (i : ℕ) (w i) := by
  simp [inc, LinearMap.sum_apply]

@[simp] theorem res_inc (w : Fin N → ℚ) : res N (inc N w) = w := by
  funext j
  rw [res_apply, inc_apply]
  rw [Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    exact Finsupp.single_eq_of_ne (fun h => hb (Fin.val_injective h.symm))
  · simp

/-- The top-left `N × N` corner embedding `Mₙ(ℚ) → End ℚ (ℕ →₀ ℚ)`. -/
noncomputable def emb (M : Matrix (Fin N) (Fin N) ℚ) : Module.End ℚ (ℕ →₀ ℚ) :=
  (inc N).comp ((Matrix.mulVecLin M).comp (res N))

theorem emb_apply (M : Matrix (Fin N) (Fin N) ℚ) (v : ℕ →₀ ℚ) :
    emb N M v = inc N (M.mulVec (res N v)) := rfl

theorem emb_mul (A B : Matrix (Fin N) (Fin N) ℚ) : emb N A * emb N B = emb N (A * B) := by
  refine LinearMap.ext fun v => ?_
  simp only [mul_apply_eq_comp, emb_apply, res_inc, Matrix.mulVec_mulVec]

theorem emb_add (A B : Matrix (Fin N) (Fin N) ℚ) : emb N (A + B) = emb N A + emb N B := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.add_apply, emb_apply, Matrix.add_mulVec, map_add]

theorem emb_smul (c : ℚ) (A : Matrix (Fin N) (Fin N) ℚ) : emb N (c • A) = c • emb N A := by
  simp only [emb, map_smul, LinearMap.smul_comp, LinearMap.comp_smul]

/-- On a basis vector `e_j` with `j < N`, the corner embedding reads off column `j`. -/
theorem emb_single_of_lt (M : Matrix (Fin N) (Fin N) ℚ) {j : ℕ} (hj : j < N) :
    emb N M (Finsupp.single j (1 : ℚ)) =
      ∑ i : Fin N, Finsupp.single (i : ℕ) (M i ⟨j, hj⟩) := by
  have hres : res N (Finsupp.single j (1 : ℚ)) = Pi.single (⟨j, hj⟩ : Fin N) 1 := by
    funext i
    rw [res_apply]
    by_cases h : (i : ℕ) = j
    · have : i = (⟨j, hj⟩ : Fin N) := Fin.ext h
      subst this
      simp
    · rw [Finsupp.single_apply, Pi.single_apply, ite_eq_right (Ne.symm h),
        ite_eq_right (show ¬ i = (⟨j, hj⟩ : Fin N) from fun hc => h (congrArg Fin.val hc))]
  rw [emb_apply, hres, Matrix.mulVec_single, inc_apply]
  simp

/-- Columns of `ι M` beyond `N` vanish. -/
theorem emb_single_of_le (M : Matrix (Fin N) (Fin N) ℚ) {j : ℕ} (hj : N ≤ j) :
    emb N M (Finsupp.single j (1 : ℚ)) = 0 := by
  have : res N (Finsupp.single j (1 : ℚ)) = 0 := by
    funext i
    rw [res_apply]
    exact Finsupp.single_eq_of_ne (fun h => absurd (h ▸ i.isLt) (Nat.not_lt.mpr hj))
  rw [emb_apply, this, Matrix.mulVec_zero, map_zero]

/-- `ι M ∈ FM`. -/
theorem emb_mem_FM (M : Matrix (Fin N) (Fin N) ℚ) : emb N M ∈ R_173FM := by
  refine Set.Finite.subset (Set.finite_Iio N) ?_
  intro j hj
  by_contra hle
  exact hj (emb_single_of_le N M (Nat.not_lt.mp hle))

theorem emb_mem_R_173Sub (M : Matrix (Fin N) (Fin N) ℚ) : emb N M ∈ R_173Sub :=
  R_173FM_le_R_173Sub (emb_mem_FM N M)

theorem emb_sub (A B : Matrix (Fin N) (Fin N) ℚ) : emb N (A - B) = emb N A - emb N B := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.sub_apply, emb_apply, Matrix.sub_mulVec, map_sub]

/-- The complementary idempotent `Q = 1 - ι 1` (projection onto coordinates `≥ N`). -/
noncomputable def tail : Module.End ℚ (ℕ →₀ ℚ) := 1 - emb N 1

theorem emb_mul_tail (A : Matrix (Fin N) (Fin N) ℚ) : emb N A * tail N = 0 := by
  rw [tail, mul_sub, mul_one, emb_mul, mul_one, sub_self]

theorem tail_mul_emb (A : Matrix (Fin N) (Fin N) ℚ) : tail N * emb N A = 0 := by
  rw [tail, sub_mul, one_mul, emb_mul, one_mul, sub_self]

theorem tail_mul_tail : tail N * tail N = tail N := by
  have h : emb N 1 * emb N 1 = emb N 1 := by rw [emb_mul, mul_one]
  simp only [tail, sub_mul, mul_sub, one_mul, mul_one, h]
  abel

theorem emb_one_add_tail : emb N 1 + tail N = 1 := by
  rw [tail]; abel

/-- The "corner ⊕ scalar tail" elements multiply blockwise. -/
theorem block_mul (A B : Matrix (Fin N) (Fin N) ℚ) (a b : ℚ) :
    (emb N A + a • tail N) * (emb N B + b • tail N) = emb N (A * B) + (a * b) • tail N := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, emb_mul, emb_mul_tail,
    tail_mul_emb, tail_mul_tail, smul_zero, smul_smul, add_zero, zero_add]
  rw [mul_comm b a]

/-- Every "corner ⊕ scalar tail" element lies in `R_173 = ℚ·1 + FM`. -/
theorem block_mem (A : Matrix (Fin N) (Fin N) ℚ) (c : ℚ) :
    emb N A + c • tail N ∈ R_173Sub := by
  refine ⟨c, ?_⟩
  have h : emb N A + c • tail N - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) c
      = emb N (A - c • 1) := by
    rw [emb_sub, emb_smul, tail, smul_sub, Algebra.algebraMap_eq_smul_one]
    abel
  rw [h]
  exact emb_mem_FM N _

end R_173

open R_173 in
/-- Any `f ∈ FM` is the corner embedding of its own `N × N` block, for `N` large enough. -/
theorem R_173FM_eq_emb {f : Module.End ℚ (ℕ →₀ ℚ)} (hf : f ∈ R_173FM) :
    ∃ (N : ℕ) (F : Matrix (Fin N) (Fin N) ℚ), f = emb N F := by
  obtain hfin := mem_R_173FM_iff_entries.mp hf
  -- choose `N` beyond every nonzero entry's row and column index
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ p : ℕ × ℕ, entry f p.1 p.2 ≠ 0 → p.1 < N ∧ p.2 < N := by
    classical
    obtain ⟨s, hs⟩ := hfin.exists_finset
    refine ⟨(s.image Prod.fst ∪ s.image Prod.snd).sup id + 1, fun p hp => ?_⟩
    have hps : p ∈ s := (hs p).mpr hp
    constructor
    · exact Nat.lt_succ_of_le
        (Finset.le_sup (f := id) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hps)))
    · exact Nat.lt_succ_of_le
        (Finset.le_sup (f := id) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hps)))
  refine ⟨N, Matrix.of fun i j => entry f (i : ℕ) (j : ℕ), ?_⟩
  refine EndFinsupp.ext_of_single fun j => ?_
  by_cases hj : j < N
  · rw [emb_single_of_lt N _ hj]
    refine Finsupp.ext fun m => ?_
    rw [Finsupp.finsetSum_apply]
    by_cases hm : m < N
    · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin N)]
      · simp [entry_def]
      · intro b _ hb
        exact Finsupp.single_eq_of_ne (fun h => hb (Fin.ext h.symm))
      · simp
    · have hzero : f (Finsupp.single j (1 : ℚ)) m = 0 := by
        by_contra hne
        exact hm (hN (m, j) (by rwa [entry_def])).1
      rw [hzero]
      refine (Finset.sum_eq_zero fun b _ => ?_).symm
      exact Finsupp.single_eq_of_ne (fun h => hm (h ▸ b.isLt))
  · have hcol : f (Finsupp.single j (1 : ℚ)) = 0 := by
      refine Finsupp.ext fun i => ?_
      by_contra hne
      exact hj (hN (i, j) (by rwa [entry_def])).2
    rw [hcol, emb_single_of_le N _ (Nat.not_lt.mp hj)]

open R_173 in
/-- **`RING_000173 = ℚ + FM_ω(ℚ)` is unit regular** (`PROP_000013`, `true`).

DART's own recipe: capture the finitely many off-diagonal entries in a square block. -/
@[dart_ring_property]
theorem P_13_R_173 : P_13 R_173 := by
  intro x
  obtain ⟨q, hq⟩ := x.property
  have hq' : R_173.toEnd x - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q ∈ R_173FM := hq
  obtain ⟨N, F, hF⟩ := R_173FM_eq_emb hq'
  -- `x = ι M + q · Q` with `M = q·1 + F`
  have hxval : R_173.toEnd x = emb N (q • 1 + F) + q • tail N := by
    rw [sub_eq_iff_eq_add.mp hF, emb_add, emb_smul, tail, smul_sub,
      Algebra.algebraMap_eq_smul_one]
    abel
  obtain ⟨U, hU⟩ := isUnitRegular_matrix_divisionRing ℚ N (q • 1 + F)
  classical
  set c : ℚ := if q = 0 then 1 else q⁻¹ with hc
  have hcne : c ≠ 0 := by
    rw [hc]; split
    · exact one_ne_zero
    · exact inv_ne_zero (by assumption)
  have hqcq : q * c * q = q := by
    rw [hc]; split
    · simp_all
    · field_simp
  refine ⟨⟨⟨emb N (U : Matrix (Fin N) (Fin N) ℚ) + c • tail N, block_mem N _ c⟩,
      ⟨emb N ((U⁻¹ : (Matrix (Fin N) (Fin N) ℚ)ˣ) : Matrix (Fin N) (Fin N) ℚ) + c⁻¹ • tail N,
        block_mem N _ c⁻¹⟩, ?_, ?_⟩, ?_⟩
  · refine R_173.toEnd_injective ?_
    rw [map_mul, map_one]
    change (emb N _ + c • tail N) * (emb N _ + c⁻¹ • tail N) = 1
    rw [block_mul, U.mul_inv, mul_inv_cancel₀ hcne, one_smul, emb_one_add_tail]
  · refine R_173.toEnd_injective ?_
    rw [map_mul, map_one]
    change (emb N _ + c⁻¹ • tail N) * (emb N _ + c • tail N) = 1
    rw [block_mul, U.inv_mul, inv_mul_cancel₀ hcne, one_smul, emb_one_add_tail]
  · refine R_173.toEnd_injective ?_
    rw [map_mul, map_mul]
    change R_173.toEnd x = R_173.toEnd x * (emb N _ + c • tail N) * R_173.toEnd x
    rw [hxval, block_mul, block_mul, hqcq, ← hU]

end DartLean
