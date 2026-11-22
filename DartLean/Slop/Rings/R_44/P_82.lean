module

public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.Rings.R_44.MatrixUnits
public import DartLean.Slop.Rings.R_44.Properties

@[expose] public section

namespace DartLean

open Module (End)

/-! # `PROP_000082` (perfect) for `RING_000044` — right but not left

Lam, *A First Course in Noncommutative Rings*, Example (23.22), pp. 345–346, records
`R_44 = ℚ·1 + S` (with `S` the strictly *upper* triangular finitely-supported infinite matrices)
as a **local, right perfect** ring that is not left perfect.

In this repo's convention `P_82.left` is `IsArtinianRing (R ⧸ J) ∧ (products in index order
`f 0 * f 1 * ⋯ * f n` eventually vanish)`, and `P_82.right` is the same read in `Rᵐᵒᵖ`, where the
product reverses.  Both halves are decided by one observation about `S`: an element of `S` sends
`Vₖ = ⟨e₀, …, e_{k-1}⟩` into `V_{k-1}` and kills all but finitely many `eⱼ`.

* **Not left.** The matrix units `f i = E_{i,i+1}` satisfy `f 0 · f 1 ⋯ f n = E_{0,n+1} ≠ 0`, so
  the index-order products never vanish.
* **Right.** For a sequence `a₀, a₁, …` in `S`, the *rightmost* factor of `aₙ ⋯ a₁ a₀` is fixed:
  `a₀` has image inside some `V_N`, and each further factor drops the index by one, so
  `a_{N+1} ⋯ a₀ = 0`.

The semilocal half is `R_44` being local: `R ⧸ J` has no ideals but `⊥` and `⊤`, since every
element outside `J` is a unit (`R_44.isUnit_iff`).
-/

namespace R_44

/-- The "reverse" product `a_{m+n} · a_{m+n-1} ⋯ a_{m+1} · a_m`, recursion on the length `n`. -/
def revProd {M : Type*} [Mul M] (a : ℕ → M) : ℕ → ℕ → M
  | 0, m => a m
  | (n + 1), m => revProd a n (m + 1) * a m

theorem revProd_zero {M : Type*} [Mul M] (a : ℕ → M) (m : ℕ) : revProd a 0 m = a m := rfl

theorem revProd_succ {M : Type*} [Mul M] (a : ℕ → M) (n m : ℕ) :
    revProd a (n + 1) m = revProd a n (m + 1) * a m := rfl

/-- In `Mᵐᵒᵖ` the index-order product of `op ∘ a` is the `op` of the reverse product. -/
theorem prod_op_eq {M : Type*} [Monoid M] (a : ℕ → M) (n m : ℕ) :
    (List.ofFn (fun i : Fin (n + 1) => MulOpposite.op (a (m + (i : ℕ))))).prod
      = MulOpposite.op (revProd a n m) := by
  induction n generalizing m with
  | zero => simp [revProd_zero]
  | succ n ih =>
    rw [List.ofFn_succ]
    have hshift : (fun i : Fin (n + 1) =>
        MulOpposite.op (a (m + ((i.succ : Fin (n + 2)) : ℕ))))
        = fun i : Fin (n + 1) => MulOpposite.op (a ((m + 1) + (i : ℕ))) := by
      funext i
      have hi : m + ((i.succ : Fin (n + 2)) : ℕ) = (m + 1) + (i : ℕ) := by
        simp only [Fin.val_succ]; omega
      rw [hi]
    rw [List.prod_cons, hshift, ih (m + 1), revProd_succ]
    simp

/-! ### The right half: reverse products in `S` vanish -/

/-- A reverse product of `n + 1` strictly upper triangular maps sends `Vₖ` into `V_{k-(n+1)}`. -/
theorem revProd_map_le {g : ℕ → End ℚ V_44} (hg : ∀ i j, g i (ev44 j) ∈ Vlt j) :
    ∀ (n m k : ℕ), (Vlt k).map (revProd g n m) ≤ Vlt (k - (n + 1)) := by
  intro n
  induction n with
  | zero => intro m k; exact map_Vlt_le_pred (hg m) k
  | succ n ih =>
    intro m k
    have hcomp : revProd g (n + 1) m = (revProd g n (m + 1)).comp (g m) := by
      rw [revProd_succ, Module.End.mul_eq_comp]
    rw [hcomp, Submodule.map_comp]
    have h1 : ((Vlt k).map (g m)).map (revProd g n (m + 1))
        ≤ (Vlt (k - 1)).map (revProd g n (m + 1)) :=
      Submodule.map_mono (map_Vlt_le_pred (hg m) k)
    have h2 : (Vlt (k - 1)).map (revProd g n (m + 1)) ≤ Vlt ((k - 1) - (n + 1)) :=
      ih (m + 1) (k - 1)
    have h3 : (k - 1) - (n + 1) = k - (n + 1 + 1) := by omega
    rw [h3] at h2
    exact h1.trans h2

/-- **The right T-nilpotence of `S`**: once the length exceeds the column bound of the *first*
factor, the reverse product is zero. -/
theorem revProd_eq_zero {g : ℕ → End ℚ V_44} (hg : ∀ i j, g i (ev44 j) ∈ Vlt j)
    {N : ℕ} (hN : ∀ j, N ≤ j → g 0 (ev44 j) = 0) : revProd g (N + 1) 0 = 0 := by
  have hcomp : revProd g (N + 1) 0 = (revProd g N 1).comp (g 0) := by
    rw [revProd_succ, Module.End.mul_eq_comp]
  have hr : LinearMap.range (revProd g (N + 1) 0) ≤ Vlt 0 := by
    rw [hcomp, LinearMap.range_comp]
    have h1 : (LinearMap.range (g 0)).map (revProd g N 1)
        ≤ (Vlt N).map (revProd g N 1) := Submodule.map_mono (range_le_Vlt (hg 0) hN)
    have h2 : (Vlt N).map (revProd g N 1) ≤ Vlt (N - (N + 1)) := revProd_map_le hg N 1 N
    have h3 : N - (N + 1) = 0 := by omega
    rw [h3] at h2
    exact h1.trans h2
  rw [Vlt_zero, le_bot_iff, LinearMap.range_eq_bot] at hr
  exact hr

/-- The coercion `R_44 → End ℚ V_44` commutes with `revProd`. -/
theorem coe_revProd (a : ℕ → R_44) (n m : ℕ) :
    ((revProd a n m : R_44) : End ℚ V_44) = revProd (fun i => ((a i : R_44) : End ℚ V_44)) n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => rw [revProd_succ, revProd_succ, Subalgebra.coe_mul, ih (m + 1)]

end R_44

namespace R_44

/-! ### `R_44` is **not** left perfect -/

/-- `E_{m,m+1} · E_{m+1,m+2} ⋯ E_{m+n,m+n+1} = E_{m,m+n+1}`. -/
theorem prod_E (m n : ℕ) :
    (List.ofFn (fun i : Fin (n + 1) => (E (m + (i : ℕ)) (m + (i : ℕ) + 1) : R_44))).prod
      = E m (m + n + 1) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ]
    have hshift : (fun i : Fin (n + 1) =>
        (E (m + ((i.succ : Fin (n + 2)) : ℕ)) (m + ((i.succ : Fin (n + 2)) : ℕ) + 1) : R_44))
        = fun i : Fin (n + 1) => (E ((m + 1) + (i : ℕ)) ((m + 1) + (i : ℕ) + 1) : R_44) := by
      funext i
      have hi : m + ((i.succ : Fin (n + 2)) : ℕ) = (m + 1) + (i : ℕ) := by
        simp only [Fin.val_succ]; omega
      rw [hi]
    rw [List.prod_cons, hshift, ih (m + 1)]
    have h : (E (m + 0) (m + 0 + 1) : R_44) * E (m + 1) (m + 1 + n + 1) = E m (m + (n + 1) + 1) := by
      have := E_mul_E (i := m) (j := m + 1) (l := m + 1 + n + 1) (by omega) (by omega)
      simpa [show m + (n + 1) + 1 = m + 1 + n + 1 by omega] using this
    exact h

theorem E_mem_jacobson (i : ℕ) : (E i (i + 1) : R_44) ∈ Ring.jacobson R_44 := by
  rw [← SetLike.mem_coe, R_44_jacobson_eq]
  change ((E i (i + 1) : R_44) : End ℚ V_44) ∈ S_44
  rw [coe_E (by omega)]
  exact muMat_mem_S_44 (by omega)

/-- **`PROP_000082` (perfect) FAILS on the left for `RING_000044`.** -/
@[dart_ring_property]
theorem not_P_82_left_R_44 : ¬ P_82.left R_44 := by
  rintro ⟨-, hT⟩
  obtain ⟨n, hn⟩ := hT (fun i => (E i (i + 1) : R_44)) E_mem_jacobson
  have hp := prod_E 0 n
  simp only [Nat.zero_add] at hp
  rw [hp] at hn
  exact E_ne_zero (by omega) hn

/-! ### `R_44` **is** right perfect -/

/-- **`PROP_000082` (perfect) HOLDS on the right for `RING_000044`.** -/
@[dart_ring_property]
theorem P_82_right_R_44 : P_82.right R_44 := by
  refine ⟨P_24.symmetric P_24_R_44, ?_⟩
  intro f hf
  set a : ℕ → R_44 := fun i => (f i).unop with ha
  have haJ : ∀ i, ((a i : R_44) : End ℚ V_44) ∈ S_44 := by
    intro i
    have h1 : a i ∈ Ring.jacobson R_44 :=
      TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp (hf i)
    have h2 : a i ∈ R_44.J := by rw [← R_44_jacobson_eq]; exact h1
    exact h2
  obtain ⟨-, N, hN⟩ := haJ 0
  refine ⟨N + 1, ?_⟩
  have hfop : ∀ i : ℕ, f i = MulOpposite.op (a (0 + i)) := by
    intro i; simp [ha]
  have hlist : (List.ofFn (fun i : Fin (N + 1 + 1) => f (i : ℕ))).prod
      = MulOpposite.op (R_44.revProd a (N + 1) 0) := by
    have heq : (fun i : Fin (N + 1 + 1) => f (i : ℕ))
        = (fun i : Fin (N + 1 + 1) => MulOpposite.op (a (0 + (i : ℕ)))) := by
      funext i; exact hfop i
    rw [heq]
    exact R_44.prod_op_eq a (N + 1) 0
  rw [hlist]
  have hg : ∀ i j, ((a i : R_44) : End ℚ V_44) (ev44 j) ∈ Vlt j := fun i => (haJ i).1
  have hzero : R_44.revProd a (N + 1) 0 = 0 := by
    refine R_44_coe_injective ?_
    change ((R_44.revProd a (N + 1) 0 : R_44) : End ℚ V_44) = ((0 : R_44) : End ℚ V_44)
    rw [R_44.coe_revProd, R_44.revProd_eq_zero hg hN]
    rfl
  rw [hzero]
  simp

end R_44

end DartLean
