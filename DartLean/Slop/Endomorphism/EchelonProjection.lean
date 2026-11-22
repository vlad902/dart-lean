module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Finset.Attr
public import Mathlib.Tactic.Ring.RingNF

@[expose] public section

namespace DartLean

/-! # Lower-triangular projections onto closed subspaces of `ℕ → K`

Equip `ℕ → K` (all sequences over a field `K`) with the product topology.  The *continuous* linear
functionals are those that read only finitely many coordinates, and a subspace `W` is closed when
it is cut out by the continuous functionals vanishing on it.

For **any** subspace `W`, this file builds a linear projection `π` of `ℕ → K` that

* is **lower triangular**: `(π x) k` only depends on `x 0, …, x k` (`EchelonProj.proj_apply_eq_zero`),
  so in particular each row reads finitely many coordinates;
* fixes `W` pointwise (`EchelonProj.proj_of_mem`);
* lands in the joint kernel of all finitary functionals vanishing on `W`
  (`EchelonProj.apply_proj_eq_zero`), which is `W` itself when `W` is closed.

The construction is the echelon (Gauss) recursion: call `k` a *pivot* when some finitary functional
`λ_k` vanishing on `W` reads only the coordinates `≤ k` and has leading coefficient `λ_k(e_k) = 1`.
Then `(π x)_k = x_k` off the pivots, and at a pivot `(π x)_k` is solved from `λ_k(π x) = 0`
in terms of the earlier coordinates of `π x`.  The key step is that the `λ_k` "span" all finitary
functionals vanishing on `W`, by induction on the number of coordinates read.
-/

namespace EchelonProj

variable {K : Type*} [Field K]

/-- `l` reads only the coordinates `< n`. -/
def ReadsBelow (n : ℕ) (l : (ℕ → K) →ₗ[K] K) : Prop :=
  ∀ x : ℕ → K, (∀ j < n, x j = 0) → l x = 0

/-- Truncation: keep the coordinates `< k`. -/
def trunc (k : ℕ) (y : ℕ → K) : ℕ → K := fun j => if j < k then y j else 0

theorem ReadsBelow.mono {n m : ℕ} {l : (ℕ → K) →ₗ[K] K} (h : ReadsBelow n l) (hnm : n ≤ m) :
    ReadsBelow m l := fun x hx => h x fun j hj => hx j (lt_of_lt_of_le hj hnm)

theorem readsBelow_zero_apply {l : (ℕ → K) →ₗ[K] K} (h : ReadsBelow 0 l) (x : ℕ → K) :
    l x = 0 := h x fun _ hj => absurd hj (Nat.not_lt_zero _)

/-- Expanding the last coordinate read. -/
theorem apply_eq_trunc_add {n : ℕ} {l : (ℕ → K) →ₗ[K] K} (h : ReadsBelow (n + 1) l)
    (y : ℕ → K) : l y = l (trunc n y) + y n * l (Pi.single n 1) := by
  classical
  have h0 : l (y - trunc n y - y n • Pi.single n 1) = 0 := by
    refine h _ fun j hj => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · simp [trunc, hj, Nat.ne_of_lt hj]
    · simp [trunc]
  rw [map_sub, map_sub, map_smul, smul_eq_mul] at h0
  linear_combination h0

theorem readsBelow_of_single {n : ℕ} {l : (ℕ → K) →ₗ[K] K} (h : ReadsBelow (n + 1) l)
    (hn : l (Pi.single n 1) = 0) : ReadsBelow n l := by
  intro x hx
  have ht : trunc n x = 0 := funext fun j => by
    by_cases hj : j < n
    · simp [trunc, hj, hx j hj]
    · simp [trunc, hj]
  rw [apply_eq_trunc_add h, ht, hn, map_zero, mul_zero, add_zero]

variable (W : Submodule K (ℕ → K))

/-- `k` is a pivot: some functional vanishing on `W` reads only the coordinates `≤ k` and has
leading coefficient `1` at `k`. -/
def IsPivot (k : ℕ) : Prop :=
  ∃ l : (ℕ → K) →ₗ[K] K, (∀ w ∈ W, l w = 0) ∧ ReadsBelow (k + 1) l ∧ l (Pi.single k 1) = 1

open Classical in
/-- The chosen pivot functional at `k` (zero off the pivots). -/
noncomputable def lam (k : ℕ) : (ℕ → K) →ₗ[K] K :=
  if h : IsPivot W k then h.choose else 0

theorem lam_spec {k : ℕ} (h : IsPivot W k) :
    (∀ w ∈ W, lam W k w = 0) ∧ ReadsBelow (k + 1) (lam W k) ∧ lam W k (Pi.single k 1) = 1 := by
  classical
  have : lam W k = h.choose := by simp only [lam, h, ↓reduceDIte]
  rw [this]
  exact h.choose_spec

open Classical in
/-- The echelon recursion. -/
noncomputable def projFun (x : ℕ → K) : ℕ → K
  | k => if IsPivot W k then
      -(lam W k (fun j => if j < k then projFun x j else 0)) else x k

theorem projFun_eq (x : ℕ → K) (k : ℕ) [Decidable (IsPivot W k)] :
    projFun W x k = if IsPivot W k then -(lam W k (trunc k (projFun W x))) else x k := by
  rw [projFun]
  by_cases h : IsPivot W k
  · simp only [h, ite_true]; rfl
  · simp [h]

theorem projFun_add (x y : ℕ → K) : projFun W (x + y) = projFun W x + projFun W y := by
  classical
  funext k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have ht : trunc k (projFun W (x + y)) = trunc k (projFun W x) + trunc k (projFun W y) :=
      funext fun j => by
        by_cases hj : j < k
        · simp [trunc, hj, ih j hj]
        · simp [trunc, hj]
    rw [Pi.add_apply, projFun_eq, projFun_eq, projFun_eq, ht]
    split_ifs
    · rw [map_add, neg_add]
    · rfl

theorem projFun_smul (c : K) (x : ℕ → K) : projFun W (c • x) = c • projFun W x := by
  classical
  funext k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have ht : trunc k (projFun W (c • x)) = c • trunc k (projFun W x) :=
      funext fun j => by
        by_cases hj : j < k
        · simp [trunc, hj, ih j hj]
        · simp [trunc, hj]
    rw [Pi.smul_apply, projFun_eq, projFun_eq, ht]
    split_ifs
    · rw [map_smul, smul_eq_mul, smul_eq_mul, mul_neg]
    · rfl

/-- The echelon projection as a linear map. -/
noncomputable def proj : (ℕ → K) →ₗ[K] (ℕ → K) where
  toFun := projFun W
  map_add' := projFun_add W
  map_smul' := projFun_smul W

theorem proj_apply (x : ℕ → K) : proj W x = projFun W x := rfl

/-- **Lower triangularity**: `(π x) k` only reads `x 0, …, x k`. -/
theorem proj_apply_eq_zero (x : ℕ → K) (k : ℕ) (hx : ∀ j ≤ k, x j = 0) : proj W x k = 0 := by
  classical
  rw [proj_apply]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have ht : trunc k (projFun W x) = 0 := funext fun j => by
      by_cases hj : j < k
      · simp [trunc, hj, ih j hj fun i hi => hx i (le_trans hi hj.le)]
      · simp [trunc, hj]
    rw [projFun_eq, ht]
    split_ifs
    · simp
    · exact hx k le_rfl

/-- **`π` fixes `W` pointwise.** -/
theorem proj_of_mem {w : ℕ → K} (hw : w ∈ W) : proj W w = w := by
  classical
  funext k
  rw [proj_apply]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have ht : trunc k (projFun W w) = trunc k w := funext fun j => by
      by_cases hj : j < k
      · simp [trunc, hj, ih j hj]
      · simp [trunc, hj]
    rw [projFun_eq, ht]
    split_ifs with hp
    · obtain ⟨hW, hR, h1⟩ := lam_spec W hp
      have := apply_eq_trunc_add hR w
      rw [hW w hw, h1, mul_one] at this
      linear_combination this
    · rfl

/-- At a pivot, the pivot functional kills `π x`. -/
theorem lam_proj {k : ℕ} (hp : IsPivot W k) (x : ℕ → K) : lam W k (proj W x) = 0 := by
  classical
  obtain ⟨-, hR, h1⟩ := lam_spec W hp
  rw [apply_eq_trunc_add hR, h1, mul_one, proj_apply, projFun_eq]
  simp only [hp, ↓reduceIte]
  ring

/-- **`π` lands in the closure of `W`**: every finitary functional vanishing on `W` kills `π x`. -/
theorem apply_proj_eq_zero (x : ℕ → K) :
    ∀ (n : ℕ) (l : (ℕ → K) →ₗ[K] K), (∀ w ∈ W, l w = 0) → ReadsBelow n l → l (proj W x) = 0 := by
  intro n
  induction n with
  | zero => intro l _ hR; exact readsBelow_zero_apply hR _
  | succ n ih =>
    intro l hW hR
    by_cases hc : l (Pi.single n 1) = 0
    · exact ih l hW (readsBelow_of_single hR hc)
    · set c := l (Pi.single n 1)
      have hp : IsPivot W n := by
        refine ⟨c⁻¹ • l, fun w hw => ?_, fun y hy => ?_, ?_⟩
        · simp [hW w hw]
        · simp [hR y hy]
        · simp [c, inv_mul_cancel₀ hc]
      obtain ⟨hW', hR', h1'⟩ := lam_spec W hp
      have hl' : (l - c • lam W n) (proj W x) = 0 := by
        refine ih _ (fun w hw => by simp [hW w hw, hW' w hw]) (readsBelow_of_single ?_ ?_)
        · intro y hy
          simp [hR y hy, hR' y hy]
        · simp [h1', c]
      have hlam := lam_proj W hp x
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, hlam, smul_zero, sub_zero] at hl'
      exact hl'

end EchelonProj

end DartLean
