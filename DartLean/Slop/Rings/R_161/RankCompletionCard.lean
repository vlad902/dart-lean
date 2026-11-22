module

public import DartLean.Slop.Rings.R_161.RankCompletionRegular

@[expose] public section

/-!
# The cardinality of the rank-metric completion `RC k E`

For a division ring `E` and block multiplicities `k v ≥ 2`, the rank-metric completion
`RC k E` of `lim→ M_{n_v}(E)` (`DartLean/Slop/Regular/RankCompletion.lean`) has cardinality `#E ^ ℵ₀`.

* `≤`: every point of the completion is the limit of a sequence from the dense subring
  `lim→ M_{n_v}(E)` (and limits are unique), and `#(lim→ M_{n_v}(E)) ≤ ℵ₀ · #E ^ ℵ₀ = #E ^ ℵ₀`.
* `≥`: with `z_v ∈ Idx k v` the all-zero index and `p_v = E_{z_v z_v} ∈ M_{n_v}(E)`, the `p_v`
  form a decreasing chain of idempotents with `N(p_v) ≤ 1 / n_v ≤ 2⁻ᵛ`, and the
  `q_v = p_v - p_{v+1}` are nonzero orthogonal idempotents commuting with the scalars `ĉ(d)`.
  For `d : ℕ → E` the series `L(d) = Σ_v ĉ(d_v) q_v` converges, and `q_v L(d) q_v = ĉ(d_v) q_v`
  recovers `d_v`, so `d ↦ L(d)` is injective.
-/

namespace DartLean

namespace RankCompletion

universe u

open Matrix Cardinal

noncomputable section

variable (k : ℕ → ℕ) (E : Type u) [DivisionRing E]

/-! ## The all-zero index and the idempotents `p_v` -/

/-- The index `(…((⋆, 0), 0)…, 0) ∈ Idx k v`. -/
def zIdx (hk : ∀ v, 0 < k v) : ∀ v, Idx k v
  | 0 => PUnit.unit
  | v + 1 => (zIdx hk v, ⟨0, hk v⟩)

variable [hk : Fact (∀ v, 0 < k v)]

/-- `E_{z z} ∈ M_{n_v}(E)` for the all-zero index `z`. -/
def Pm (v : ℕ) : Mat k E v := Matrix.single (zIdx k hk.out v) (zIdx k hk.out v) 1

/-- The idempotent `p_v = E_{z_v z_v}` of `lim→ M_{n_v}(E)`. -/
def pL (v : ℕ) : Lim k E := ιL k E v (Pm k E v)

omit hk in
theorem trans_succ_eq_step (v : ℕ) (A : Mat k E v) :
    trans k E v (v + 1) v.le_succ A = step k E v A := by
  rw [show trans k E v (v + 1) v.le_succ = (step k E v).comp (trans k E v v le_rfl) from
    BlockDoubling.tower_succ (step k E) v v le_rfl _]
  simp

omit hk in
theorem ιL_step (v : ℕ) (A : Mat k E v) : ιL k E (v + 1) (step k E v A) = ιL k E v A := by
  rw [← trans_succ_eq_step, ιL_trans]

omit hk in
theorem single_mul_blockDiagonal_single {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (z : m) (o : n) :
    single (z, o) (z, o) (1 : E) * blockDiagonal (fun _ : n => single z z (1 : E)) =
      single (z, o) (z, o) 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h : (a, i) = (z, o)
  · rw [h, single_mul_apply_same, one_mul, blockDiagonal_apply]
    simp only [Matrix.single_apply, Prod.mk.injEq]
    split_ifs <;> tauto
  · rw [single_mul_apply_of_ne (h := h), Matrix.single_apply, ite_eq_right (by tauto)]

omit hk in
theorem blockDiagonal_single_mul_single {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (z : m) (o : n) :
    blockDiagonal (fun _ : n => single z z (1 : E)) * single (z, o) (z, o) (1 : E) =
      single (z, o) (z, o) 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h : (b, j) = (z, o)
  · rw [h, mul_single_apply_same, mul_one, blockDiagonal_apply]
    simp only [Matrix.single_apply, Prod.mk.injEq]
    split_ifs <;> tauto
  · rw [mul_single_apply_of_ne (hbj := h), Matrix.single_apply, ite_eq_right (by tauto)]

theorem Pm_succ_mul_step (v : ℕ) : Pm k E (v + 1) * step k E v (Pm k E v) = Pm k E (v + 1) :=
  single_mul_blockDiagonal_single E (zIdx k hk.out v) (⟨0, hk.out v⟩ : Fin (k v))

theorem step_mul_Pm_succ (v : ℕ) : step k E v (Pm k E v) * Pm k E (v + 1) = Pm k E (v + 1) :=
  blockDiagonal_single_mul_single E (zIdx k hk.out v) (⟨0, hk.out v⟩ : Fin (k v))

theorem pL_succ_mul (v : ℕ) : pL k E (v + 1) * pL k E v = pL k E (v + 1) := by
  rw [pL, pL, ← ιL_step k E v, ← map_mul, Pm_succ_mul_step]

theorem mul_pL_succ (v : ℕ) : pL k E v * pL k E (v + 1) = pL k E (v + 1) := by
  rw [pL, pL, ← ιL_step k E v, ← map_mul, step_mul_Pm_succ]

theorem pL_mul_of_le {a b : ℕ} (h : a ≤ b) :
    pL k E b * pL k E a = pL k E b ∧ pL k E a * pL k E b = pL k E b := by
  induction b, h using Nat.le_induction with
  | base => exact ⟨by rw [pL, ← map_mul, Pm, single_mul_single_same, mul_one],
      by rw [pL, ← map_mul, Pm, single_mul_single_same, mul_one]⟩
  | succ b _ ih =>
      refine ⟨?_, ?_⟩
      · rw [← pL_succ_mul k E b, mul_assoc, ih.1]
      · rw [← mul_pL_succ k E b, ← mul_assoc, ih.2]

/-- `q_v = p_v - p_{v+1}`. -/
def qL (v : ℕ) : Lim k E := pL k E v - pL k E (v + 1)

theorem qL_mul_qL_mul_qL (i j : ℕ) :
    qL k E j * qL k E i * qL k E j = if i = j then qL k E j else 0 := by
  have key : ∀ a b, pL k E a * pL k E b = pL k E (max a b) := by
    intro a b
    rcases le_total a b with h | h
    · rw [max_eq_right h, (pL_mul_of_le k E h).2]
    · rw [max_eq_left h, (pL_mul_of_le k E h).1]
  have hq : ∀ a b, qL k E a * qL k E b = if a = b then qL k E a else 0 := by
    intro a b
    simp only [qL, sub_mul, mul_sub, key]
    split_ifs with hab
    · subst hab; simp
    · rcases lt_or_gt_of_ne hab with h | h
      · rw [max_eq_right h.le, max_eq_right (Nat.succ_le_of_lt h), max_eq_right (by omega),
          max_eq_right (by omega)]
        abel
      · rw [max_eq_left h.le, max_eq_left (by omega), max_eq_left (Nat.succ_le_of_lt h),
          max_eq_left (by omega)]
        abel
  rw [hq j i]
  by_cases h : i = j
  · subst h; simp [hq]
  · simp [Ne.symm h, h]

/-- The scalars `ĉ : E →+* lim→ M_{n_v}(E)`. -/
def cL : E →+* Lim k E := (ιL k E 0).comp (Matrix.scalar (Idx k 0))

omit hk in
theorem trans_zero_scalar (d : E) :
    ∀ v, trans k E 0 v (Nat.zero_le v) (Matrix.scalar (Idx k 0) d) = Matrix.scalar (Idx k v) d
  | 0 => by simp
  | v + 1 => by
      rw [show trans k E 0 (v + 1) (Nat.zero_le _) = (step k E v).comp (trans k E 0 v
        (Nat.zero_le v)) from BlockDoubling.tower_succ (step k E) 0 v (Nat.zero_le v) _,
        RingHom.comp_apply, trans_zero_scalar d v, step_eq]
      ext ⟨a, i⟩ ⟨b, j⟩
      simp only [blockDiagonal_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Prod.mk.injEq]
      split_ifs <;> tauto

omit hk in
theorem cL_eq (d : E) (v : ℕ) : cL k E d = ιL k E v (Matrix.scalar (Idx k v) d) := by
  rw [← trans_zero_scalar k E d v, ιL_trans]; rfl

theorem commute_cL_pL (d : E) (v : ℕ) : Commute (cL k E d) (pL k E v) := by
  rw [cL_eq k E d v, pL, Commute, SemiconjBy, ← map_mul, ← map_mul]
  congr 1
  ext a b
  simp [Pm, Matrix.scalar_apply, Matrix.single_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem commute_cL_qL (d : E) (v : ℕ) : Commute (cL k E d) (qL k E v) :=
  (commute_cL_pL k E d v).sub_right (commute_cL_pL k E d (v + 1))

omit hk in
theorem rk_single_le_one {m : Type*} [Fintype m] [DecidableEq m] (a b : m) (c : E) :
    rk (single a b c) ≤ 1 := by
  unfold rk
  have : LinearMap.range (single a b c).vecMulLinear ≤ E ∙ (Pi.single b 1 : m → E) := by
    rintro _ ⟨x, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨x a * c, ?_⟩
    ext j
    by_cases h : j = b <;>
      simp [h, Matrix.vecMul, dotProduct, Matrix.single_apply, Finset.sum_ite_eq, Ne.symm]
  exact (Submodule.finrank_mono this).trans
    ((finrank_span_le_card ({(Pi.single b 1 : m → E)} : Set (m → E))).trans (by simp))

theorem Nlim_pL_le (v : ℕ) : Nlim k E (pL k E v) ≤ 1 / nv k v := by
  rw [pL, Nlim_ιL, Nm, Pm]
  gcongr
  exact_mod_cast rk_single_le_one (E := E) (zIdx k hk.out v) (zIdx k hk.out v) (1 : E)

omit hk in
theorem two_pow_le_nv (hk2 : ∀ v, 2 ≤ k v) (v : ℕ) : 2 ^ v ≤ nv k v := by
  simpa [nv] using Finset.pow_card_le_prod (Finset.range v) k 2 fun i _ => hk2 i

theorem pL_mul_qL (v : ℕ) : pL k E v * qL k E v = qL k E v := by
  rw [qL, mul_sub, (pL_mul_of_le k E le_rfl).1, (pL_mul_of_le k E v.le_succ).2]

theorem Nlim_cL_mul_qL_le (hk2 : ∀ v, 2 ≤ k v) (d : E) (v : ℕ) :
    Nlim k E (cL k E d * qL k E v) ≤ 1 / 2 ^ v := by
  calc Nlim k E (cL k E d * qL k E v) ≤ Nlim k E (qL k E v) := Nlim_mul_le_right k E _ _
    _ = Nlim k E (pL k E v * qL k E v) := by rw [pL_mul_qL]
    _ ≤ Nlim k E (pL k E v) := Nlim_mul_le_left k E _ _
    _ ≤ 1 / nv k v := Nlim_pL_le k E v
    _ ≤ 1 / 2 ^ v := by
        gcongr
        exact_mod_cast two_pow_le_nv k hk2 v

theorem qL_ne_zero (hk2 : ∀ v, 2 ≤ k v) (v : ℕ) : qL k E v ≠ 0 := by
  have hq : qL k E v = ιL k E (v + 1) (step k E v (Pm k E v) - Pm k E (v + 1)) := by
    rw [map_sub, ιL_step, qL, pL, pL]
  rw [hq, ← map_zero (ιL k E (v + 1))]
  intro h
  have h' := congrFun (congrFun (ιL_injective k E (v + 1) h)
    ((zIdx k hk.out v, ⟨1, hk2 v⟩) : Idx k (v + 1))) ((zIdx k hk.out v, ⟨1, hk2 v⟩) : Idx k (v + 1))
  rw [Matrix.sub_apply, step_apply] at h'
  simp [Pm, zIdx] at h'

/-- The partial sums `Σ_{i < N} ĉ(d_i) q_i`. -/
def sL (d : ℕ → E) (N : ℕ) : Lim k E := ∑ i ∈ Finset.range N, cL k E (d i) * qL k E i

theorem qL_mul_sL_mul_qL (d : ℕ → E) (j N : ℕ) :
    qL k E j * sL k E d N * qL k E j = if j < N then cL k E (d j) * qL k E j else 0 := by
  rw [sL, Finset.mul_sum, Finset.sum_mul]
  have hterm : ∀ i, qL k E j * (cL k E (d i) * qL k E i) * qL k E j =
      if i = j then cL k E (d j) * qL k E j else 0 := by
    intro i
    rw [← mul_assoc, (commute_cL_qL k E (d i) j).eq.symm, mul_assoc, mul_assoc,
      ← mul_assoc (qL k E j), qL_mul_qL_mul_qL]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' (Finset.range N) j]
  simp

theorem cauchySeq_sL (hk2 : ∀ v, 2 ≤ k v) (d : ℕ → E) :
    CauchySeq (fun N ↦ (sL k E d N : RC k E)) := by
  refine cauchySeq_of_le_geometric_two (C := 2) fun N ↦ ?_
  rw [UniformSpace.Completion.dist_eq, dist_eq]
  simp only [sL, Finset.sum_range_succ, sub_add_cancel_left, Nlim_neg]
  calc _ ≤ 1 / 2 ^ N := Nlim_cL_mul_qL_le k E hk2 _ _
    _ = 2 / 2 / 2 ^ N := by norm_num

/-- `L(d) = Σ_v ĉ(d_v) q_v ∈ RC k E`. -/
def LC (d : ℕ → E) : RC k E := Filter.limUnder Filter.atTop (fun N ↦ (sL k E d N : RC k E))

theorem qL_mul_LC_mul_qL (hk2 : ∀ v, 2 ≤ k v) (d : ℕ → E) (j : ℕ) :
    (qL k E j : RC k E) * LC k E d * qL k E j = ((cL k E (d j) * qL k E j : Lim k E) : RC k E) := by
  have h1 : Filter.Tendsto (fun N ↦ (qL k E j : RC k E) * sL k E d N * qL k E j) Filter.atTop
      (nhds ((qL k E j : RC k E) * LC k E d * qL k E j)) :=
    (tendsto_const_nhds.mul (cauchySeq_sL k E hk2 d).tendsto_limUnder).mul tendsto_const_nhds
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.eventually_gt_atTop j] with N hN
  rw [← UniformSpace.Completion.coe_mul, ← UniformSpace.Completion.coe_mul,
    qL_mul_sL_mul_qL, ite_eq_left hN]

theorem LC_injective (hk2 : ∀ v, 2 ≤ k v) : Function.Injective (LC k E) := by
  intro d d' h
  funext j
  by_contra hne
  have h1 := qL_mul_LC_mul_qL k E hk2 d j
  rw [h, qL_mul_LC_mul_qL k E hk2 d' j] at h1
  have h2 := (UniformSpace.Completion.coe_injective (Lim k E) h1)
  have h3 : cL k E (d' j - d j) * qL k E j = 0 := by rw [map_sub, sub_mul, h2, sub_self]
  exact qL_ne_zero k E hk2 j ((((sub_ne_zero.mpr (Ne.symm hne)).isUnit).map
    (cL k E)).mul_right_eq_zero.mp h3)

/-! ## Cardinality -/

omit hk in
theorem mk_Lim_le : #(Lim k E) ≤ #E ^ ℵ₀ := by
  have hE : ℵ₀ ≤ #E ^ ℵ₀ :=
    (cantor ℵ₀).le.trans (power_le_power_right (two_le_iff.mpr ⟨0, 1, zero_ne_one⟩))
  calc #(Lim k E) ≤ #(Σ v, Mat k E v) := by
        refine mk_le_of_surjective (f := fun x : Σ v, Mat k E v ↦ ιL k E x.1 x.2) fun z ↦ ?_
        obtain ⟨v, A, rfl⟩ := exists_ιL k E z
        exact ⟨⟨v, A⟩, rfl⟩
    _ = sum fun v ↦ #(Mat k E v) := mk_sigma _
    _ ≤ sum fun _ : ℕ ↦ #E ^ ℵ₀ := sum_le_sum _ _ fun v ↦ by
        rw [Mat, Matrix, mk_congr (Equiv.curry _ _ _).symm, mk_arrow, lift_uzero]
        exact power_le_power_left (mk_ne_zero E) (lift_le_aleph0.mpr mk_le_aleph0)
    _ = #E ^ ℵ₀ := by rw [sum_const, mk_nat, lift_aleph0, lift_uzero, aleph0_mul_eq hE]

theorem mk_RC_le : #(RC k E) ≤ #E ^ ℵ₀ := by
  choose a ha using fun x : RC k E ↦ exists_seq_tendsto_coe k E x
  calc #(RC k E) ≤ #(ℕ → Lim k E) :=
        mk_le_of_injective (f := a) fun x y hxy ↦ tendsto_nhds_unique (ha x) (hxy ▸ ha y)
    _ = #(Lim k E) ^ ℵ₀ := by simp
    _ ≤ (#E ^ ℵ₀) ^ ℵ₀ := power_le_power_right (mk_Lim_le k E)
    _ = #E ^ ℵ₀ := by rw [← power_mul, aleph0_mul_aleph0]

/-- **`#(RC k E) = #E ^ ℵ₀`** when every block multiplicity is at least `2`. -/
theorem mk_RC (hk2 : ∀ v, 2 ≤ k v) : #(RC k E) = #E ^ ℵ₀ := by
  refine le_antisymm (mk_RC_le k E) ?_
  calc #E ^ ℵ₀ = #(ℕ → E) := by simp
    _ ≤ #(RC k E) := mk_le_of_injective (LC_injective k E hk2)

end

end RankCompletion

end DartLean
