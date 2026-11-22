module

public import DartLean.Slop.Rings.R_161.Def
public import DartLean.Slop.Rings.R_161.RankCompletionRegular
public import DartLean.Slop.Regular.RankNilpotentSum
public import Mathlib.Logic.Equiv.PartialEquiv

@[expose] public section

/-! # `RING_000161` is not strongly π-regular (`PROP_000045`)

We apply `RankNilpotentSum.not_P_45_of_blocks` in `RC k D` (then pass to `R_161 = (RC k D)ᵐᵒᵖ`).

Write a point of `Idx k w` through its digits `x₀, …, x_{w-1}` (`xₘ ∈ Fin (k m)`).

* **Blocks.** `e j` is the diagonal idempotent of the points with `x₀ = ⋯ = x_{j-1} = 0` and
  `x_j = 1`; as a predicate on digits `< j + 1` it is compatible with the block-diagonal
  embeddings (`ι_Dg`), and the `e j` are pairwise orthogonal.
* **Nilpotents.** At level `2j + 3`, the points `c t` (`t ≤ j + 1`) with digit `j` and digit
  `j + 1 + t` equal to `1` (all others `0`) are distinct and lie in `e j`; the shift
  `b j = Σ_{t ≤ j} E_{c t, c (t+1)}` satisfies `b j ^ (j+1) ≠ 0 = b j ^ (j+2)`.

The rank function `NC` is complete (`dist_eq_NC`), so the generic lemma applies. -/

namespace DartLean

universe u

open RankCompletion Matrix RankNilpotentSum

namespace R_161

variable (prm : R_161.Param.{u})

/-- The `m`-th digit of a point of `Idx k w` (`0` for `m ≥ w`). -/
def digit : ∀ w, Idx prm.k w → ℕ → ℕ
  | 0, _, _ => 0
  | w + 1, x, m => if m = w then ((x : Idx prm.k w × Fin (prm.k w)).2 : ℕ)
      else digit w (x : Idx prm.k w × Fin (prm.k w)).1 m

/-- The point of `Idx k w` with digits `f m % k m`. -/
def mkIdx : ∀ w, (ℕ → ℕ) → Idx prm.k w
  | 0, _ => PUnit.unit
  | w + 1, f => show Idx prm.k w × Fin (prm.k w) from
      (mkIdx w f, ⟨f w % prm.k w, Nat.mod_lt _ (zero_lt_k prm w)⟩)

theorem digit_succ_of_lt {w m : ℕ} (x : Idx prm.k (w + 1)) (hm : m < w) :
    digit prm (w + 1) x m = digit prm w (x : Idx prm.k w × Fin (prm.k w)).1 m := by
  simp only [digit]; rw [ite_eq_right (by omega)]

theorem digit_mkIdx (f : ℕ → ℕ) : ∀ w m, m < w → digit prm w (mkIdx prm w f) m = f m % prm.k m
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | w + 1, m, h => by
    simp only [digit, mkIdx]
    by_cases hm : m = w
    · subst hm; rw [ite_eq_left rfl]
    · rw [ite_eq_right hm, digit_mkIdx f w m (by omega)]

open Classical in
/-- The diagonal idempotent of the points whose digit sequence satisfies `p`. -/
noncomputable def Dg (w : ℕ) (p : (ℕ → ℕ) → Prop) : Mat prm.k prm.D w :=
  diagonal fun x ↦ if p (digit prm w x) then 1 else 0

open Classical in
theorem Dg_apply (w : ℕ) (p : (ℕ → ℕ) → Prop) (x : Idx prm.k w) :
    Dg prm w p x x = if p (digit prm w x) then 1 else 0 := by
  simp only [Dg, diagonal_apply_eq]

theorem Dg_apply_ne (w : ℕ) (p : (ℕ → ℕ) → Prop) {x y : Idx prm.k w} (h : x ≠ y) :
    Dg prm w p x y = 0 := by
  simp only [Dg, diagonal_apply_ne _ h]

/-- `p` only depends on the digits `< v`. -/
def Local (v : ℕ) (p : (ℕ → ℕ) → Prop) : Prop :=
  ∀ f g : ℕ → ℕ, (∀ m < v, f m = g m) → (p f ↔ p g)

theorem step_Dg {w : ℕ} {p : (ℕ → ℕ) → Prop} (hp : Local w p) :
    step prm.k prm.D w (Dg prm w p) = Dg prm (w + 1) p := by
  have hdig : ∀ x : Idx prm.k (w + 1),
      (p (digit prm (w + 1) x) ↔ p (digit prm w (x : Idx prm.k w × Fin (prm.k w)).1)) :=
    fun x ↦ hp _ _ fun m hm ↦ digit_succ_of_lt prm x hm
  funext x y
  rw [step_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, Dg_apply, Dg_apply]
    by_cases h : p (digit prm w (x : Idx prm.k w × Fin (prm.k w)).1)
    · rw [ite_eq_left h, ite_eq_left ((hdig x).mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h ((hdig x).mp h'))]
  · rw [Dg_apply_ne prm _ _ hxy]
    by_cases h2 : (x : Idx prm.k w × Fin (prm.k w)).2 = (y : Idx prm.k w × Fin (prm.k w)).2
    · rw [ite_eq_left h2, Dg_apply_ne]
      intro h1; exact hxy (Prod.ext h1 h2)
    · rw [ite_eq_right h2]

theorem ι_step (v : ℕ) (A : Mat prm.k prm.D v) :
    RankCompletion.ι prm.k prm.D (v + 1) (step prm.k prm.D v A) =
      RankCompletion.ι prm.k prm.D v A := by
  rw [← trans_succ, ι_trans]

theorem Local.mono {v w : ℕ} {p : (ℕ → ℕ) → Prop} (hp : Local v p) (h : v ≤ w) : Local w p :=
  fun f g hfg ↦ hp f g fun m hm ↦ hfg m (by omega)

theorem ι_Dg {v w : ℕ} (h : v ≤ w) {p : (ℕ → ℕ) → Prop} (hp : Local v p) :
    RankCompletion.ι prm.k prm.D w (Dg prm w p) = RankCompletion.ι prm.k prm.D v (Dg prm v p) := by
  induction w, h using Nat.le_induction with
  | base => rfl
  | succ w hvw ih => rw [← step_Dg prm (hp.mono hvw), ι_step, ih]

theorem Dg_mul (w : ℕ) (p q : (ℕ → ℕ) → Prop) :
    Dg prm w p * Dg prm w q = Dg prm w (fun f ↦ p f ∧ q f) := by
  classical
  simp only [Dg, diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases hp : p (digit prm w x) <;> by_cases hq : q (digit prm w x) <;> simp [hp, hq]

theorem Dg_false (w : ℕ) : Dg prm w (fun _ ↦ False) = 0 := by
  classical
  simp [Dg]

theorem Dg_mul_single (w : ℕ) (p : (ℕ → ℕ) → Prop) {x y : Idx prm.k w}
    (hx : p (digit prm w x)) : Dg prm w p * single x y (1 : prm.D) = single x y 1 := by
  classical
  simp only [Dg]
  ext a b
  rw [diagonal_mul]
  by_cases ha : a = x
  · subst ha; simp [hx]
  · simp [Ne.symm ha]

theorem single_mul_Dg (w : ℕ) (p : (ℕ → ℕ) → Prop) {x y : Idx prm.k w}
    (hy : p (digit prm w y)) : single x y (1 : prm.D) * Dg prm w p = single x y 1 := by
  classical
  simp only [Dg]
  ext a b
  rw [mul_diagonal]
  by_cases hb : b = y
  · subst hb; simp [hy]
  · simp [Ne.symm hb]

/-! ### The blocks -/

/-- The digit predicate of the `j`-th block: digits `< j` vanish and digit `j` is `1`. -/
def P (j : ℕ) (f : ℕ → ℕ) : Prop := (∀ m < j, f m = 0) ∧ f j = 1

theorem local_P (j : ℕ) : Local (j + 1) (P j) := by
  intro f g hfg
  simp only [P]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun m hm ↦ (hfg m (by omega)).symm.trans (h1 m hm), (hfg j (by omega)).symm.trans h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun m hm ↦ (hfg m (by omega)).trans (h1 m hm), (hfg j (by omega)).trans h2⟩

theorem P_disjoint {i j : ℕ} (hij : i ≠ j) (f : ℕ → ℕ) : ¬ (P i f ∧ P j f) := by
  rintro ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
  rcases lt_or_gt_of_ne hij with h | h
  · rw [hj1 i h] at hi2; exact zero_ne_one hi2
  · rw [hi1 j h] at hj2; exact zero_ne_one hj2

/-- The block idempotents `e j ∈ RC k D`. -/
noncomputable def eBlk (j : ℕ) : RC prm.k prm.D :=
  RankCompletion.ι prm.k prm.D (j + 1) (Dg prm (j + 1) (P j))

theorem eBlk_eq {j w : ℕ} (h : j + 1 ≤ w) :
    eBlk prm j = RankCompletion.ι prm.k prm.D w (Dg prm w (P j)) :=
  (ι_Dg prm h (local_P j)).symm

theorem eBlk_idem (j : ℕ) : eBlk prm j * eBlk prm j = eBlk prm j := by
  rw [eBlk, ← map_mul, Dg_mul]
  congr 2
  funext f
  exact propext and_self_iff

theorem eBlk_orth {i j : ℕ} (hij : i ≠ j) : eBlk prm i * eBlk prm j = 0 := by
  rw [eBlk_eq prm (show i + 1 ≤ i + j + 1 by omega), eBlk_eq prm (show j + 1 ≤ i + j + 1 by omega),
    ← map_mul, Dg_mul]
  have : (fun f ↦ P i f ∧ P j f) = fun _ ↦ False := funext fun f ↦ propext
    ⟨fun h ↦ P_disjoint hij f h, False.elim⟩
  rw [this, Dg_false, map_zero]

/-! ### The chains -/

/-- The digit pattern of the `t`-th chain point of block `j`. -/
def pat (j t : ℕ) (m : ℕ) : ℕ := if m = j ∨ m = j + 1 + t then 1 else 0

/-- The `t`-th chain point of block `j`, at level `2j + 3`. -/
def cPt (j t : ℕ) : Idx prm.k (2 * j + 3) := mkIdx prm (2 * j + 3) (pat j t)

theorem digit_cPt (j t m : ℕ) (hm : m < 2 * j + 3) :
    digit prm (2 * j + 3) (cPt prm j t) m = pat j t m := by
  rw [cPt, digit_mkIdx prm _ _ _ hm, pat]
  split_ifs
  · exact Nat.mod_eq_of_lt (prm.hk m)
  · exact Nat.zero_mod _

theorem P_cPt (j t : ℕ) : P j (digit prm (2 * j + 3) (cPt prm j t)) := by
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · rw [digit_cPt prm j t m (by omega), pat, ite_eq_right (by omega)]
  · rw [digit_cPt prm j t j (by omega), pat, ite_eq_left (Or.inl rfl)]

theorem cPt_inj {j s t : ℕ} (ht : t ≤ j + 1) (h : cPt prm j s = cPt prm j t) : s = t := by
  have h1 : digit prm (2 * j + 3) (cPt prm j s) (j + 1 + t) =
      digit prm (2 * j + 3) (cPt prm j t) (j + 1 + t) := by rw [h]
  rw [digit_cPt prm j s _ (by omega), digit_cPt prm j t _ (by omega), pat, pat,
    ite_eq_left (Or.inr rfl)] at h1
  by_contra hst
  rw [ite_eq_right (by omega)] at h1
  exact zero_ne_one h1

/-- Diagonal matrix units along the chain. -/
noncomputable def pU (j t : ℕ) : Mat prm.k prm.D (2 * j + 3) :=
  single (cPt prm j t) (cPt prm j t) 1

/-- Shift matrix units along the chain. -/
noncomputable def wU (j t : ℕ) : Mat prm.k prm.D (2 * j + 3) :=
  single (cPt prm j t) (cPt prm j (t + 1)) 1

theorem pU_mul_wU (j : ℕ) (s t : ℕ) (ht : t < j + 1) :
    pU prm j s * wU prm j t = if s = t then wU prm j t else 0 := by
  rw [pU, wU]
  by_cases hst : s = t
  · subst hst; rw [ite_eq_left rfl, single_mul_single_same, mul_one]
  · rw [ite_eq_right hst, single_mul_single_of_ne]
    exact fun h ↦ hst (cPt_inj prm (by omega) h)

theorem wU_mul_pU (j t : ℕ) : wU prm j t * pU prm j (t + 1) = wU prm j t := by
  rw [pU, wU, single_mul_single_same, mul_one]

theorem chainProd_wU (j : ℕ) : ∀ n, chainProd (wU prm j) 0 (n + 1) =
    single (cPt prm j 0) (cPt prm j (n + 1)) 1
  | 0 => by simp [chainProd, wU]
  | n + 1 => by
    rw [chainProd, chainProd_wU j n, wU, zero_add, single_mul_single_same, mul_one]

/-- The nilpotent of block `j` at matrix level. -/
noncomputable def BMat (j : ℕ) : Mat prm.k prm.D (2 * j + 3) :=
  ∑ t ∈ Finset.range (j + 1), wU prm j t

/-- The nilpotent of block `j` in `RC k D`. -/
noncomputable def bBlk (j : ℕ) : RC prm.k prm.D := RankCompletion.ι prm.k prm.D (2 * j + 3) (BMat prm j)

theorem eBlk_mul_bBlk (j : ℕ) : eBlk prm j * bBlk prm j = bBlk prm j := by
  rw [eBlk_eq prm (show j + 1 ≤ 2 * j + 3 by omega), bBlk, ← map_mul, BMat,
    chain_mul_sum_of_forall fun t _ ↦ by rw [wU]; exact Dg_mul_single prm _ _ (P_cPt prm j t)]

theorem bBlk_mul_eBlk (j : ℕ) : bBlk prm j * eBlk prm j = bBlk prm j := by
  rw [eBlk_eq prm (show j + 1 ≤ 2 * j + 3 by omega), bBlk, ← map_mul, BMat,
    chain_sum_mul_of_forall fun t _ ↦ by rw [wU]; exact single_mul_Dg prm _ _ (P_cPt prm j (t + 1))]

theorem bBlk_isNilpotent (j : ℕ) : IsNilpotent (bBlk prm j) :=
  (chain_isNilpotent (pU_mul_wU prm j) (fun t _ ↦ wU_mul_pU prm j t)).map _

theorem bBlk_pow_ne_zero (j : ℕ) : bBlk prm j ^ j ≠ 0 := by
  have hne : BMat prm j ^ (j + 1) ≠ 0 := by
    refine chain_pow_ne_zero (pU_mul_wU prm j) (fun t _ ↦ wU_mul_pU prm j t) (by omega) ?_
    rw [chainProd_wU]
    intro h
    have := congrFun (congrFun h (cPt prm j 0)) (cPt prm j (j + 1))
    simp at this
  intro h
  apply pow_ne_zero_of_le hne (Nat.le_succ j)
  apply RankCompletion.ι_injective prm.k prm.D (2 * j + 3)
  rw [map_pow, map_zero]
  exact h

/-- `RC k D` is not strongly π-regular. -/
theorem not_P_45_RC : ¬ P_45 (RC prm.k prm.D) :=
  not_P_45_of_blocks (NCRank prm.k prm.D) (NCRank_isRankFunction prm.k prm.D)
    ((NCRank prm.k prm.D).isNComplete_of_completeSpace (dist_eq_NC prm.k prm.D))
    (eBlk_idem prm) (fun _ _ h ↦ eBlk_orth prm h) (eBlk_mul_bBlk prm) (bBlk_mul_eBlk prm)
    (bBlk_isNilpotent prm) fun n ↦ ⟨n, bBlk_pow_ne_zero prm n⟩

end R_161

/-- `PROP_000045` (strongly π-regular) fails for `RING_000161`. -/
@[dart_ring_property]
theorem not_P_45_R_161 (prm : R_161.Param.{u}) : ¬ P_45 (R_161 prm) := fun h ↦
  R_161.not_P_45_RC prm
    (P_45.well_defined (RingEquiv.opOp (RC prm.k prm.D)).symm (P_45.symmetric h))

end DartLean
