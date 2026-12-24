module

public import DartLean.Slop.Rings.R_161.Def
public import DartLean.Slop.Rings.R_161.RankCompletionCard
public import DartLean.Slop.Socle.MaxRingCyclicBlocks
public import DartLean.Slop.LinearAlgebra.EventuallyIndependentRows
public import Mathlib.SetTheory.Cardinal.Continuum
public import DartLean.Slop.Socle.MaxRingOrthogonalIdempotents

/-! # The rank completion is Max on neither side

The nested idempotents of the matrix system give two orthogonal partitions in
the completion. Its rank controls the tails and implies that the partitions
detect every element. Matrix units link the partitions and realize exact
extraction of every finite collection of coded rows in a cyclic quotient.

Binary rows handle finite coefficient division rings. Rows indexed by
coefficient streams handle infinite ones. The same construction in the
opposite completion gives the other handedness.
-/

public section

namespace DartLean.R_161.MaxBlocks

open RankCompletion Matrix
open scoped BigOperators

universe u

variable (prm : Param.{u})

local notation "RC₀" => RC prm.k prm.D
local notation "ι₀" => RankCompletion.ι prm.k prm.D
local notation "z₀" => zIdx prm.k prm.factPos.out

private noncomputable def cut (n : ℕ) : RC₀ := UniformSpace.Completion.coeRingHom (pL prm.k prm.D n)

private theorem cut_mul (i j : ℕ) :
    cut prm i * cut prm j = cut prm (max i j) := by
  change UniformSpace.Completion.coeRingHom (pL prm.k prm.D i) *
    UniformSpace.Completion.coeRingHom (pL prm.k prm.D j) = _
  rw [← map_mul]
  congr 1
  rcases le_total i j with hij | hji
  · rw [max_eq_right hij, (pL_mul_of_le prm.k prm.D hij).2]
  · rw [max_eq_left hji, (pL_mul_of_le prm.k prm.D hji).1]

private theorem cut_zero : cut prm 0 = 1 := by
  change ι₀ 0 (Pm prm.k prm.D 0) = 1
  rw [show Pm prm.k prm.D 0 = 1 by ext i j; cases i; cases j; simp [Pm, zIdx], map_one]

private noncomputable def diff (i j : ℕ) : RC₀ := cut prm i - cut prm j

private theorem diff_mul_cut_of_le {i j k : ℕ} (hki : k ≤ i) (hij : i ≤ j) :
    diff prm i j * cut prm k = diff prm i j := by
  rw [diff, sub_mul, cut_mul, cut_mul, max_eq_left hki, max_eq_left (hki.trans hij)]

private theorem diff_mul_cut_of_ge {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    diff prm i j * cut prm k = 0 := by
  rw [diff, sub_mul, cut_mul, cut_mul, max_eq_right (hij.trans hjk), max_eq_right hjk, sub_self]

private theorem commute_cut (i j : ℕ) : Commute (cut prm i) (cut prm j) := by
  change cut prm i * cut prm j = cut prm j * cut prm i
  rw [cut_mul, cut_mul, max_comm]

private theorem diff_idem {i j : ℕ} (hij : i ≤ j) : IsIdempotentElem (diff prm i j) := by
  change diff prm i j * diff prm i j = _
  rw [show diff prm i j * diff prm i j = diff prm i j * cut prm i -
    diff prm i j * cut prm j from mul_sub ..]
  rw [diff_mul_cut_of_le prm le_rfl hij, diff_mul_cut_of_ge prm hij le_rfl, sub_zero]

private theorem diff_ortho {i j k l : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
    diff prm i j * diff prm k l = 0 := by
  rw [show diff prm i j * diff prm k l = diff prm i j * cut prm k -
    diff prm i j * cut prm l from mul_sub ..]
  rw [diff_mul_cut_of_ge prm hij hjk, diff_mul_cut_of_ge prm hij (hjk.trans hkl), sub_zero]

private theorem commute_diff (i j k l : ℕ) : Commute (diff prm i j) (diff prm k l) :=
  ((commute_cut prm i k).sub_right (commute_cut prm i l)).sub_left
    ((commute_cut prm j k).sub_right (commute_cut prm j l))

private theorem diff_orthogonal {v : ℕ → ℕ} (hv : StrictMono v) :
    OrthogonalIdempotents (fun n => diff prm (v n) (v (n + 1))) := by
  refine ⟨fun n => diff_idem prm (hv.monotone n.le_succ), fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact diff_ortho prm (hv.monotone i.le_succ) (hv.monotone h) (hv.monotone j.le_succ)
  · rw [(commute_diff prm _ _ _ _).eq]
    exact diff_ortho prm (hv.monotone j.le_succ) (hv.monotone h) (hv.monotone i.le_succ)

private theorem sum_diff (v : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, diff prm (v i) (v (i + 1)) = cut prm (v 0) - cut prm (v n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, diff]; abel

private theorem cut_rank_le (n : ℕ) : NC prm.k prm.D (cut prm n) ≤ (1 / 2 : ℝ) ^ n := by
  change NC prm.k prm.D ((pL prm.k prm.D n : Lim prm.k prm.D) : RC₀) ≤ _
  rw [NC_coe]
  refine (Nlim_pL_le prm.k prm.D n).trans ?_
  rw [div_pow, one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast two_pow_le_nv prm.k prm.hk n

private theorem zero_of_cut_rank_le {v : ℕ → ℕ} (hv : ∀ n, n ≤ v n) (x : RC₀)
    (hx : ∀ n, NC prm.k prm.D x ≤ NC prm.k prm.D (cut prm (v n))) : x = 0 := by
  apply (NC_eq_zero_iff prm.k prm.D x).mp
  have ht : Filter.Tendsto v Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hv Filter.tendsto_id
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (by norm_num)).comp ht
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
    (fun n => (hx n).trans (cut_rank_le prm (v n)))) (NC_nonneg prm.k prm.D _)

private theorem zero_of_diff_mul_zero {v : ℕ → ℕ} (hv₀ : v 0 = 0) (hv : ∀ n, n ≤ v n)
    (x : RC₀) (hx : ∀ n, diff prm (v n) (v (n + 1)) * x = 0) : x = 0 := by
  apply zero_of_cut_rank_le prm hv x
  intro n
  have hh : (1 - cut prm (v n)) * x = 0 := by
    rw [← cut_zero prm, ← hv₀, ← sum_diff prm v n, Finset.sum_mul]
    simp [hx]
  have he : x = cut prm (v n) * x := by rwa [sub_mul, one_mul, sub_eq_zero] at hh
  exact (congrArg (NC prm.k prm.D) he).le.trans (NC_mul_le_left prm.k prm.D _ _)

private theorem zero_of_mul_diff_zero {v : ℕ → ℕ} (hv₀ : v 0 = 0) (hv : ∀ n, n ≤ v n)
    (x : RC₀) (hx : ∀ n, x * diff prm (v n) (v (n + 1)) = 0) : x = 0 := by
  apply zero_of_cut_rank_le prm hv x
  intro n
  have hh : x * (1 - cut prm (v n)) = 0 := by
    rw [← cut_zero prm, ← hv₀, ← sum_diff prm v n, Finset.mul_sum]
    simp [hx]
  have he : x = x * cut prm (v n) := by rwa [mul_sub, mul_one, sub_eq_zero] at hh
  exact (congrArg (NC prm.k prm.D) he).le.trans (NC_mul_le_right prm.k prm.D _ _)

private noncomputable def eMax (n : ℕ) : RC₀ := diff prm n (n + 1)
private noncomputable def HMax (n : ℕ) : RC₀ := diff prm (2 * n) (2 * (n + 1))

private theorem HMax_eq (n : ℕ) : HMax prm n = eMax prm (2 * n) + eMax prm (2 * n + 1) := by
  simp only [HMax, eMax, diff, show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
  abel

private theorem eCoveredMax (n : ℕ) : eMax prm n * HMax prm (n / 2) = eMax prm n := by
  have h₀ : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  have he : OrthogonalIdempotents (eMax prm) := diff_orthogonal prm (v := id) strictMono_id
  rw [HMax_eq, mul_add]
  rcases h₀ with h | h
  · rw [← h, (he.idem n).eq, he.ortho (show n ≠ n + 1 by omega), add_zero]
  · have hne : n ≠ 2 * (n / 2) := by omega
    rw [he.ortho hne, ← h, (he.idem n).eq, zero_add]

private theorem H_tail (n N : ℕ) :
    HMax prm (n + 1) * cut prm (2 * (N + 1)) =
      if N ≤ n then HMax prm (n + 1) else 0 := by
  by_cases h : N ≤ n
  · rw [ite_eq_left h, HMax, diff_mul_cut_of_le prm (by omega) (by omega)]
  · rw [ite_eq_right h, HMax, diff_mul_cut_of_ge prm (by omega) (by omega)]

private noncomputable def σMax : prm.D →+* RC₀ :=
  UniformSpace.Completion.coeRingHom.comp (cL prm.k prm.D)

private theorem σ_stage (v : ℕ) (c : prm.D) :
    σMax prm c = ι₀ v (Matrix.scalar (Idx prm.k v) c) := by
  change UniformSpace.Completion.coeRingHom (cL prm.k prm.D c) = _
  rw [cL_eq prm.k prm.D c v]
  rfl

private theorem σ_commute_cut (i : ℕ) (c : prm.D) : Commute (σMax prm c) (cut prm i) :=
  (commute_cL_pL prm.k prm.D c i).map UniformSpace.Completion.coeRingHom

private theorem σ_commute_diff (i j : ℕ) (c : prm.D) :
    Commute (σMax prm c) (diff prm i j) :=
  (σ_commute_cut prm i c).sub_right (σ_commute_cut prm j c)

private theorem scalar_commute_single (v : ℕ) (c : prm.D) (x y : Idx prm.k v) :
    Commute (Matrix.scalar (Idx prm.k v) c) (Matrix.single x y (1 : prm.D)) := by
  ext i j
  rw [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : i = x ∧ j = y
  · rcases h with ⟨rfl, rfl⟩
    simp
  · simp [Matrix.single_apply]

private def digit (n : ℕ) (b : Bool) : Fin (prm.k n) := ⟨b.toNat, by
  cases b
  · exact prm.factPos.out n
  · exact prm.hk n⟩

private theorem digit_injective (n : ℕ) : Function.Injective (digit prm n) := by
  intro b c h
  have hh := congrArg Fin.val h
  cases b <;> cases c <;> simp_all [digit]

private def selected (n : ℕ) : (m : ℕ) → (Fin m → Bool) → Idx prm.k (n + 1 + m)
  | 0, _ => (z₀ n, digit prm n true)
  | m + 1, b => (selected n m (Fin.init b), digit prm (n + 1 + m) (b (Fin.last m)))

private theorem selected_injective (n m : ℕ) : Function.Injective (selected prm n m) := by
  induction m with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ m ih =>
    intro x y he
    change (_, _) = (_, _) at he
    have hh := Prod.mk.inj he
    funext j
    refine Fin.lastCases (digit_injective prm _ hh.2) (fun i => congrFun (ih hh.1) i) j

private noncomputable def eStage (n : ℕ) :
    (m : ℕ) → Mat prm.k prm.D (n + 1 + m)
  | 0 => step prm.k prm.D n (Pm prm.k prm.D n) - Pm prm.k prm.D (n + 1)
  | m + 1 => step prm.k prm.D (n + 1 + m) (eStage n m)

private theorem eStage_map (n m : ℕ) :
    ι₀ (n + 1 + m) (eStage prm n m) = eMax prm n := by
  have stepMap (v : ℕ) (A : Mat prm.k prm.D v) :
      ι₀ (v + 1) (step prm.k prm.D v A) = ι₀ v A := by
    rw [← trans_succ_eq_step, ι_trans]
  induction m with
  | zero => rw [eStage, map_sub, stepMap]; rfl
  | succ m ih => exact (stepMap (n + 1 + m) _).trans ih

private theorem eStage_axes (n m : ℕ) (b : Fin m → Bool) (x : Idx prm.k (n + 1 + m)) :
    eStage prm n m x (selected prm n m b) = (if x = selected prm n m b then 1 else 0) ∧
    eStage prm n m (selected prm n m b) x = (if x = selected prm n m b then 1 else 0) := by
  classical
  induction m with
  | zero =>
    rcases x with ⟨x, i⟩
    have hne : digit prm n true ≠ (⟨0, prm.factPos.out n⟩ : Fin (prm.k n)) := by
      intro h
      have := congrArg Fin.val h
      simp [digit] at this
    change ((step prm.k prm.D n (Pm prm.k prm.D n) - Pm prm.k prm.D (n + 1))
      (x, i) (z₀ n, digit prm n true) = _) ∧
      ((step prm.k prm.D n (Pm prm.k prm.D n) - Pm prm.k prm.D (n + 1))
      (z₀ n, digit prm n true) (x, i) = _)
    rw [Matrix.sub_apply, Matrix.sub_apply, step_apply, step_apply]
    by_cases h₁ : x = z₀ n <;> by_cases h₂ : i = digit prm n true <;>
      simp [selected, Pm, zIdx, h₁, h₂, eq_comm, hne]
  | succ m ih =>
    rcases x with ⟨x, i⟩
    let j := digit prm (n + 1 + m) (b (Fin.last m))
    let y := selected prm n m (Fin.init b)
    have h := ih (Fin.init b) x
    change (step prm.k prm.D (n + 1 + m) (eStage prm n m) (x, i) (y, j) =
      (if (x, i) = (y, j) then 1 else 0)) ∧
      (step prm.k prm.D (n + 1 + m) (eStage prm n m) (y, j) (x, i) =
      (if (x, i) = (y, j) then 1 else 0))
    rw [step_apply, step_apply]
    by_cases he : i = j
    · simpa [he, y] using h
    · simp [he, Ne.symm he]

private noncomputable def selCode (n : ℕ) : Fin (2 ^ (n + 1)) ≃ (Fin (n + 1) → Bool) :=
  Fintype.equivOfCardEq (by simp)

private noncomputable def sel (n : ℕ) (i : Fin (2 ^ (n + 1))) : Idx prm.k (n + 1 + (n + 1)) :=
  selected prm n (n + 1) (selCode n i)

private theorem sel_injective (n : ℕ) : Function.Injective (sel prm n) :=
  (selected_injective prm n (n + 1)).comp (Equiv.injective _)

private noncomputable def wMax (n : ℕ) (i : Fin (2 ^ (n + 1))) : RC₀ :=
  ι₀ _ (Matrix.single (sel prm n i) (z₀ _) 1)

private noncomputable def dMax (n : ℕ) (i : Fin (2 ^ (n + 1))) : RC₀ :=
  ι₀ _ (Matrix.single (z₀ _) (sel prm n i) 1)

private theorem e_wMax (n : ℕ) (i : Fin (2 ^ (n + 1))) :
    eMax prm n * wMax prm n i = wMax prm n i := by
  rw [← eStage_map prm n (n + 1), wMax, ← map_mul]
  congr 1
  ext x y
  by_cases hy : y = z₀ _
  · subst y
    rw [Matrix.mul_single_apply_same, mul_one]
    simpa [Matrix.single_apply, eq_comm, sel] using (eStage_axes prm n (n + 1) (selCode n i) x).1
  · rw [Matrix.mul_single_apply_of_ne (hbj := hy), Matrix.single_apply]
    simp [Ne.symm hy]

private theorem d_eMax (n : ℕ) (i : Fin (2 ^ (n + 1))) :
    dMax prm n i * eMax prm n = dMax prm n i := by
  rw [← eStage_map prm n (n + 1), dMax, ← map_mul]
  congr 1
  ext x y
  by_cases hx : x = z₀ _
  · subst x
    rw [Matrix.single_mul_apply_same, one_mul]
    simpa [Matrix.single_apply, eq_comm, sel] using (eStage_axes prm n (n + 1) (selCode n i) y).2
  · rw [Matrix.single_mul_apply_of_ne (h := hx), Matrix.single_apply]
    simp [Ne.symm hx]

private theorem d_wMax (n : ℕ) (i j : Fin (2 ^ (n + 1))) :
    dMax prm n i * wMax prm n j = if i = j then cut prm (2 * (n + 1)) else 0 := by
  rw [dMax, wMax, ← map_mul]
  split_ifs with h
  · subst j
    rw [Matrix.single_mul_single_same, mul_one,
      show 2 * (n + 1) = n + 1 + (n + 1) by omega]
    rfl
  · rw [Matrix.single_mul_single_of_ne (1 : prm.D) (z₀ _) (sel prm n i) (sel prm n j)
      (fun hij => h (sel_injective prm n hij)) 1, map_zero]

private noncomputable def aBlock (n : ℕ) (i : Fin (2 ^ (n + 1))) : RC₀ :=
  wMax prm n i * HMax prm (n + 1)

private noncomputable def dBlock (n : ℕ) (i : Fin (2 ^ (n + 1))) : RC₀ :=
  HMax prm (n + 1) * dMax prm n i

private theorem d_aBlock (n : ℕ) (i j : Fin (2 ^ (n + 1))) :
    dBlock prm n i * aBlock prm n j = if i = j then HMax prm (n + 1) else 0 := by
  rw [dBlock, aBlock, mul_assoc, ← mul_assoc (dMax prm n i), d_wMax]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h, ← mul_assoc, H_tail, ite_eq_left le_rfl,
      show HMax prm (n + 1) * HMax prm (n + 1) = HMax prm (n + 1) from
        (diff_idem prm (show 2 * (n + 1) ≤ 2 * (n + 1 + 1) by omega)).eq]
  · simp [h]

private theorem aBlock_comm (n : ℕ) (i : Fin (2 ^ (n + 1))) (c : prm.D) :
    Commute (σMax prm c) (aBlock prm n i) := by
  apply Commute.mul_right _ (σ_commute_diff prm _ _ c)
  rw [σ_stage prm (n + 1 + (n + 1)), wMax]
  exact (scalar_commute_single prm _ c _ _).map _

private theorem dBlock_comm (n : ℕ) (i : Fin (2 ^ (n + 1))) (c : prm.D) :
    Commute (σMax prm c) (dBlock prm n i) := by
  apply Commute.mul_right (σ_commute_diff prm _ _ c)
  rw [σ_stage prm (n + 1 + (n + 1)), dMax]
  exact (scalar_commute_single prm _ c _ _).map _

private theorem tail_mem_max (n : ℕ) :
    1 - cut prm n ∈ SelfInjOrth.orthSpan (eMax prm) := by
  have h : ∑ i ∈ Finset.range n, eMax prm i = 1 - cut prm n := by
    have he := sum_diff prm id n
    simpa only [eMax, id_eq, cut_zero] using he
  rw [← h]
  exact Submodule.sum_mem _ (fun i _ => SelfInjOrth.self_mem_orthSpan i)

private theorem eMax_nonzero (n : ℕ) : eMax prm n ≠ 0 := by
  rw [eMax, diff, cut, cut, ← map_sub]
  change UniformSpace.Completion.coeRingHom (qL prm.k prm.D n) ≠ 0
  intro h
  exact qL_ne_zero prm.k prm.D prm.hk n
    (UniformSpace.Completion.coe_injective _ (h.trans UniformSpace.Completion.coe_zero.symm))

private theorem HOrthMax : OrthogonalIdempotents (HMax prm) :=
  diff_orthogonal prm (v := fun n => 2 * n) (fun a b h => show 2 * a < 2 * b by omega)

/-- The all-zero matrix-unit chain produces exact blocks in the rank completion. -/
noncomputable def maxBlockFrame : MaxRingIND.BlockFrame RC₀ prm.D where
  e := eMax prm
  H := HMax prm
  w n := 2 ^ (n + 1)
  p n := cut prm (2 * (n + 1))
  σ := σMax prm
  a := aBlock prm
  d := dBlock prm
  eOrth := diff_orthogonal prm (v := id) strictMono_id
  HOrth := HOrthMax prm
  eNonzero := eMax_nonzero prm
  eUnique := zero_of_diff_mul_zero prm (v := id) rfl (fun _ => le_rfl)
  HUnique := zero_of_diff_mul_zero prm (v := fun n => 2 * n) rfl (fun _ => by omega)
  eCovered n := ⟨n / 2, eCoveredMax prm n⟩
  Hmem n := HMax_eq prm n ▸ add_mem (SelfInjOrth.self_mem_orthSpan _) (SelfInjOrth.self_mem_orthSpan _)
  tailMem n := tail_mem_max prm _
  H₀tail n := diff_mul_cut_of_ge prm (by omega) (by omega)
  Htail := H_tail prm
  aLeft n i := by rw [aBlock, ← mul_assoc, e_wMax]
  aRight n i := by rw [aBlock, mul_assoc, ((HOrthMax prm).idem (n + 1)).eq]
  dLeft n i := by rw [dBlock, ← mul_assoc, ((HOrthMax prm).idem (n + 1)).eq]
  dRight n i := by rw [dBlock, mul_assoc, d_eMax]
  da := d_aBlock prm
  aComm := aBlock_comm prm
  dComm := dBlock_comm prm
  HComm n := σ_commute_diff prm _ _

open MulOpposite in
/-- The same blocks in the opposite ring, with the two matrix units exchanged. -/
noncomputable def maxBlockFrameOp : MaxRingIND.BlockFrame RC₀ᵐᵒᵖ prm.Dᵐᵒᵖ where
  e n := op (eMax prm n)
  H n := op (HMax prm n)
  w n := 2 ^ (n + 1)
  p n := op (cut prm (2 * (n + 1)))
  σ := (σMax prm).op
  a n i := op (dBlock prm n i)
  d n i := op (aBlock prm n i)
  eOrth := MaxRingIND.orthogonalIdempotents_op (maxBlockFrame prm).eOrth
  HOrth := MaxRingIND.orthogonalIdempotents_op (maxBlockFrame prm).HOrth
  eNonzero n h := eMax_nonzero prm n (op_injective h)
  eUnique x h := unop_injective (zero_of_mul_diff_zero prm (v := id) rfl (fun _ => le_rfl)
    (unop x) (fun n => congrArg unop (h n)))
  HUnique x h := unop_injective (zero_of_mul_diff_zero prm (v := fun n => 2 * n) rfl
    (fun n => show n ≤ 2 * n by omega) (unop x) (fun n => congrArg unop (h n)))
  eCovered n := ⟨n / 2, unop_injective (by
    change HMax prm (n / 2) * eMax prm n = eMax prm n
    exact (commute_diff prm (2 * (n / 2)) (2 * (n / 2 + 1)) n (n + 1)).eq.trans
      (eCoveredMax prm n))⟩
  Hmem n := by
    rw [HMax_eq, op_add]
    exact add_mem (SelfInjOrth.self_mem_orthSpan _) (SelfInjOrth.self_mem_orthSpan _)
  tailMem n := by
    have hh := congrArg op (sum_diff prm id (2 * (n + 1)))
    change opAddEquiv (∑ j ∈ Finset.range (2 * (n + 1)), eMax prm j) = _ at hh
    rw [map_sum] at hh
    simp only [id_eq, cut_zero, op_sub, op_one] at hh
    rw [← hh]
    exact Submodule.sum_mem _ (fun j _ => SelfInjOrth.self_mem_orthSpan j)
  H₀tail n := unop_injective (by
    change cut prm (2 * (n + 1)) * HMax prm 0 = 0
    calc
      _ = HMax prm 0 * cut prm (2 * (n + 1)) :=
        ((commute_cut prm (2 * (n + 1)) 0).sub_right
          (commute_cut prm (2 * (n + 1)) 2)).eq
      _ = 0 := (maxBlockFrame prm).H₀tail n)
  Htail n N := unop_injective (by
    rw [unop_mul, unop_op, unop_op, apply_ite unop, unop_op, unop_zero]
    calc
      _ = HMax prm (n + 1) * cut prm (2 * (N + 1)) :=
        ((commute_cut prm (2 * (N + 1)) (2 * (n + 1))).sub_right
          (commute_cut prm (2 * (N + 1)) (2 * (n + 1 + 1)))).eq
      _ = _ := H_tail prm n N)
  aLeft n i := congrArg op ((maxBlockFrame prm).dRight n i)
  aRight n i := congrArg op ((maxBlockFrame prm).dLeft n i)
  dLeft n i := congrArg op ((maxBlockFrame prm).aRight n i)
  dRight n i := congrArg op ((maxBlockFrame prm).aLeft n i)
  da n i j := unop_injective (by
    rw [unop_mul, unop_op, unop_op, apply_ite unop, unop_op, unop_zero, d_aBlock]
    by_cases h : i = j
    · subst j; rfl
    · simp [h, Ne.symm h])
  aComm n i c := (dBlock_comm prm n i c.unop).op
  dComm n i c := (aBlock_comm prm n i c.unop).op
  HComm n c := (σ_commute_diff prm _ _ c.unop).op

theorem maxBlockFrame_width : (maxBlockFrame prm).w = fun n => 2 ^ (n + 1) := by
  unfold maxBlockFrame
  rfl

theorem maxBlockFrameOp_width : (maxBlockFrameOp prm).w = fun n => 2 ^ (n + 1) := by
  unfold maxBlockFrameOp
  rfl

end DartLean.R_161.MaxBlocks

end

@[expose] public section

namespace DartLean

open Cardinal RankCompletion R_161.MaxBlocks

universe u

private theorem not_max_of_frame {R D : Type u} [Ring R] [DivisionRing D]
    (B : MaxRingIND.BlockFrame R D) (hw : B.w = fun n => 2 ^ (n + 1))
    (hinj : Module.Injective R R) (hcard : #R ≤ #D ^ ℵ₀) :
    ¬ P_148.left R := by
  classical
  have applyCodes {I : Type u} [DecidableEq I] (hI : #R ≤ #I)
      (c : I → (n : ℕ) → Fin (2 ^ (n + 1)) → D)
      (hc : ∀ (s : Finset I) (l : I), l ∈ s → ∃ N, ∀ n ≥ N,
        ∃ coeff : Fin (2 ^ (n + 1)) → D,
          ∀ x ∈ s, ∑ i, c x n i * coeff i = if x = l then 1 else 0) : ¬ P_148.left R := by
    refine B.not_P_148_left hinj (by simpa only [lift_id] using hI)
      (fun x => cast (congrArg (fun w => ∀ n : ℕ, Fin (w n) → D) hw.symm) (c x)) ?_
    generalize B.w = w at hw ⊢
    subst w
    exact hc
  cases finite_or_infinite D with
  | inl hfin =>
    obtain ⟨c, hc⟩ := exists_binary_coefficient_rows (D := D)
    let e : (ℕ → Bool) ≃ ULift.{u} (ℕ → Bool) := Equiv.ulift.symm
    have hcard' : #R ≤ #(ULift.{u} (ℕ → Bool)) := by
      rw [mk_uLift, mk_arrow, Cardinal.mk_nat, Cardinal.mk_bool, lift_id, lift_id,
        lift_power, lift_aleph0, lift_ofNat, two_power_aleph0]
      exact hcard.trans ((power_le_power_right mk_le_aleph0).trans_eq aleph0_power_aleph0)
    refine applyCodes hcard' (fun x => c x.down) (fun s l hl => ?_)
    obtain ⟨N, hN⟩ := hc (s.map e.symm.toEmbedding) l.down
      (Finset.mem_map.mpr ⟨l, hl, rfl⟩)
    exact ⟨N, fun n hn => by
      obtain ⟨coeff, hcoeff⟩ := hN n hn
      refine ⟨coeff, fun x hx => ?_⟩
      have h := hcoeff x.down (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      simpa only [ULift.down_inj] using h⟩
  | inr hinf =>
    obtain ⟨c, hc⟩ := exists_stream_coefficient_rows (D := D)
    have hcard' : #R ≤ #(ℕ → D) := by
      rw [mk_arrow, Cardinal.lift_uzero, Cardinal.mk_nat, lift_aleph0]
      exact hcard
    exact applyCodes hcard' c hc

/-- The left Max condition fails for every parameter of RING_161. -/
@[dart_ring_property]
theorem not_P_148_left_R_161 (prm : R_161.Param.{u}) : ¬ P_148.left (R_161 prm) := by
  apply not_max_of_frame (maxBlockFrameOp prm) (maxBlockFrameOp_width prm) (injective_RC_op prm.k prm.D)
  rw [mk_congr (MulOpposite.opEquiv (α := RC prm.k prm.D)).symm,
    mk_congr (MulOpposite.opEquiv (α := prm.D)).symm]
  exact mk_RC_le prm.k prm.D

/-- The right Max condition fails for every parameter of RING_161. -/
@[dart_ring_property]
theorem not_P_148_right_R_161 (prm : R_161.Param.{u}) : ¬ P_148.right (R_161 prm) := by
  intro h
  exact not_max_of_frame (maxBlockFrame prm) (maxBlockFrame_width prm) (injective_RC prm.k prm.D) (mk_RC_le prm.k prm.D)
    (P_148.well_defined (RingEquiv.opOp _).symm h)

end DartLean
