module

public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_89.Def

@[expose] public section

universe u

namespace DartLean.FPFSocle

/-! # Chain conditions rule out infinite independent families in left FPF rings

Let `R` be left FPF and `(I j)_{j ∈ ℕ}` an independent family of nonzero two-sided ideals. The
projections `b_E` of `exists_proj` (`x b_E = x` on `I j`, `j ∈ E`, and `= 0` otherwise) build
strictly monotone chains, so each of the following fails:

* `not_P_89_right_of_indep` — ACC on right annihilators (`P_89.right`): the right annihilators
  `r(⋃_{j ≥ n} I j)` strictly ascend (`b_{{n}}` is in the `n+1`-st, not the `n`-th).
* `not_P_89_left_of_indep` — ACC on left annihilators (`P_89.left`): the left annihilators
  `l(r(⋃_{j ≤ n} I j))` strictly ascend (`I (n+1)` is in the `n+1`-st; `b_{{n+1}}` shows it is
  not in the `n`-th).
* `not_P_88_right_of_indep` — ACC on principal right ideals (`P_88.right`): with `0 ≠ x j ∈ I j`
  and `y n = x 0 + ⋯ + x n`, `y n = y (n+1) b_{[0,n]}` and `y (n+1) ∉ y n R`.

Combined with `fg_socle` each gives a f.g. left socle (`fg_socle_of_P_89_right`,
`fg_socle_of_P_89_left`, `fg_socle_of_P_88_right`).
-/

variable {R : Type u} [Ring R]

/-- Left FPF ∧ ACC on right annihilators: no infinite independent family of nonzero two-sided
ideals. -/
theorem not_P_89_right_of_indep (hfpf : P_79.left R) {I : ℕ → Ideal R}
    (hrc : ∀ n, RightClosed (I n)) (h0 : ∀ n, I n ≠ ⊥) (hind : iSupIndep I)
    (hacc : P_89.right R) : False := by
  choose b hb using exists_proj hfpf hrc hind
  let X : ℕ → Set Rᵐᵒᵖ := fun n => {z | ∃ j, n ≤ j ∧ z.unop ∈ I j}
  let f : ℕ → Set Rᵐᵒᵖ := fun n => {a | ∀ z ∈ X n, a * z = 0}
  obtain ⟨n, hn⟩ := hacc f (fun n => ⟨X n, rfl⟩) fun n a ha z ⟨j, hj, hz⟩ =>
    ha z ⟨j, by omega, hz⟩
  have hmem : MulOpposite.op (b {n}) ∈ f (n + 1) := by
    rintro z ⟨j, hj, hz⟩
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero]
    exact (hb {n} j _ hz).2 (by simp; omega)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h0 n)
  have := congrArg MulOpposite.unop (hn hmem (MulOpposite.op x) ⟨n, le_rfl, hx⟩)
  rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op, MulOpposite.unop_zero,
    (hb {n} n x hx).1 rfl] at this
  exact hx0 this

/-- Left FPF ∧ ACC on left annihilators: no infinite independent family of nonzero two-sided
ideals. -/
theorem not_P_89_left_of_indep (hfpf : P_79.left R) {I : ℕ → Ideal R}
    (hrc : ∀ n, RightClosed (I n)) (h0 : ∀ n, I n ≠ ⊥) (hind : iSupIndep I)
    (hacc : P_89.left R) : False := by
  choose b hb using exists_proj hfpf hrc hind
  let X : ℕ → Set R := fun n => {y | ∀ j ≤ n, ∀ x ∈ I j, x * y = 0}
  let f : ℕ → Set R := fun n => {a | ∀ y ∈ X n, a * y = 0}
  obtain ⟨n, hn⟩ := hacc f (fun n => ⟨X n, rfl⟩) fun n a ha y hy =>
    ha y fun j hj x hx => hy j (by omega) x hx
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h0 (n + 1))
  have hxf : x ∈ f (n + 1) := fun y hy => hy (n + 1) le_rfl x hx
  have hbX : b {n + 1} ∈ X n := fun j hj z hz => (hb {n + 1} j z hz).2 (by simp; omega)
  have := hn hxf _ hbX
  rw [(hb {n + 1} (n + 1) x hx).1 rfl] at this
  exact hx0 this

/-- Left FPF ∧ ACC on principal right ideals: no infinite independent family of nonzero
two-sided ideals. -/
theorem not_P_88_right_of_indep (hfpf : P_79.left R) {I : ℕ → Ideal R}
    (hrc : ∀ n, RightClosed (I n)) (h0 : ∀ n, I n ≠ ⊥) (hind : iSupIndep I)
    (hacc : P_88.right R) : False := by
  classical
  choose b hb using exists_proj hfpf hrc hind
  choose x hx hx0 using fun n => Submodule.exists_mem_ne_zero_of_ne_bot (h0 n)
  let y : ℕ → R := fun n => ∑ k ∈ Finset.range (n + 1), x k
  have hy : ∀ n, y (n + 1) = y n + x (n + 1) := fun n => Finset.sum_range_succ _ _
  -- `y n = y (n+1) * b_{[0,n]}`
  have hstep : ∀ n, y (n + 1) * b {k | k ≤ n} = y n := by
    intro n
    simp only [y, Finset.sum_mul]
    rw [Finset.sum_range_succ, (hb _ (n + 1) _ (hx _)).2 (by simp), add_zero]
    exact Finset.sum_congr rfl fun k hk =>
      (hb _ k _ (hx k)).1 (by simp at hk ⊢; omega)
  let a : ℕ → {J : Ideal Rᵐᵒᵖ // J.IsPrincipal} := fun n =>
    ⟨Ideal.span {MulOpposite.op (y n)}, ⟨⟨_, rfl⟩⟩⟩
  have hmono : Monotone a := by
    refine monotone_nat_of_le_succ fun n => ?_
    change Ideal.span {MulOpposite.op (y n)} ≤ Ideal.span {MulOpposite.op (y (n + 1))}
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton']
    exact ⟨MulOpposite.op (b {k | k ≤ n}), by
      rw [← MulOpposite.op_mul, hstep]⟩
  obtain ⟨n, hn⟩ := (wellFoundedGT_iff_monotone_chain_condition.mp hacc) ⟨a, hmono⟩
  have heq : a n = a (n + 1) := hn (n + 1) (by omega)
  have hmem : MulOpposite.op (y (n + 1)) ∈ Ideal.span {MulOpposite.op (y n)} := by
    rw [show Ideal.span {MulOpposite.op (y n)} = (a n).val from rfl, heq]
    exact Ideal.subset_span rfl
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
  have hr' : y n * r.unop = y (n + 1) := by
    simpa using congrArg MulOpposite.unop hr
  -- `x (n+1) = y n * r - y n` lies in `⨆ j ≠ n+1, I j`
  have hU : RightClosed (⨆ j, ⨆ (_ : j ≠ n + 1), I j) :=
    rightClosed_iSup fun j => rightClosed_iSup fun _ => hrc j
  have hyU : y n ∈ ⨆ j, ⨆ (_ : j ≠ n + 1), I j :=
    Submodule.sum_mem _ fun k hk => Submodule.mem_iSup_of_mem k
      (Submodule.mem_iSup_of_mem (by simp at hk; omega) (hx k))
  have hxU : x (n + 1) ∈ ⨆ j, ⨆ (_ : j ≠ n + 1), I j := by
    have : x (n + 1) = y n * r.unop - y n := by rw [hr', hy]; abel
    rw [this]
    exact sub_mem (hU _ hyU _) hyU
  have := (hind (n + 1)).le_bot ⟨hx (n + 1), hxU⟩
  exact hx0 (n + 1) this

/-- Left FPF ∧ ACC on right annihilators ⟹ f.g. left socle. -/
theorem fg_socle_of_P_89_right (hfpf : P_79.left R) (hacc : P_89.right R) :
    (Ring.socle R).FG :=
  fg_socle hfpf fun _ hI hind =>
    not_P_89_right_of_indep hfpf (fun n => (hI n).2.1) (fun n => (hI n).2.2.1) hind hacc

/-- Left FPF ∧ ACC on left annihilators ⟹ f.g. left socle. -/
theorem fg_socle_of_P_89_left (hfpf : P_79.left R) (hacc : P_89.left R) :
    (Ring.socle R).FG :=
  fg_socle hfpf fun _ hI hind =>
    not_P_89_left_of_indep hfpf (fun n => (hI n).2.1) (fun n => (hI n).2.2.1) hind hacc

/-- Left FPF ∧ ACC on principal right ideals ⟹ f.g. left socle. -/
theorem fg_socle_of_P_88_right (hfpf : P_79.left R) (hacc : P_88.right R) :
    (Ring.socle R).FG :=
  fg_socle hfpf fun _ hI hind =>
    not_P_88_right_of_indep hfpf (fun n => (hI n).2.1) (fun n => (hI n).2.2.1) hind hacc

end DartLean.FPFSocle
