module

public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingTheorems.T_100075
public import TauCeti.RingTheory.Nilpotent.Annihilator

@[expose] public section

universe u

namespace DartLean

/-! # Nil subrings under chain conditions (Fisher; Herstein–Small; Lanski)

A. W. Chatters and C. R. Hajarnavis, *Rings with Chain Conditions*, Pitman Research Notes in
Mathematics 44 (1980), §1 "Nil subrings", following J. W. Fisher:

* **Lemma 1.32** (`FisherNil.exists_seq`): with ACC on (here: *left*) annihilators, a nil
  multiplicatively closed set `N` that is not (left) T-nilpotent yields `a₀, a₁, … ≠ 0` and
  `y₀, y₁, … ∈ N` with `aₙ yᵢ = 0` for `i ≤ n`, `aₙ yₙ₊₁ = aₙ₊₁`, and all `l(aₙ)` equal.  From
  this: the left ideals `R aₙ` form an infinite direct sum (`FisherNil.iSupIndep_span`) and the
  right annihilators `r({aⱼ : j ≥ n})` strictly increase (`FisherNil.not_P_89_right`).
* **Lemma 1.33** (`FisherNil.isNilpotent_of_isLeftTNilpotent`): with ACC on left annihilators a
  left T-nilpotent two-sided ideal is nilpotent (the argument of `T_100075`, for any ideal).
* **Theorem 1.34** (Herstein–Small, `FisherNil.isNilpotent_of_acc_both`): ACC on left and right
  annihilators ⟹ every nil (left) ideal that is two-sided is nilpotent.
* **Theorem 1.35** (Lanski, `FisherNil.isNilpotent_of_goldie`): a (left) Goldie ring — `P_86.left`
  — has every nil two-sided ideal nilpotent.

Everything is mirrored to this repo's left-handed convention: C–H's `x_k ⋯ x_1` chains and right
annihilators `r(y)` become `x_1 ⋯ x_k` and left annihilators `l(y)`.  The book's construction is
started at `y = 1` (the chain `1, x₁, x₁x₂, …` witnesses non-T-nilpotence directly). -/

namespace FisherNil

variable {R : Type u} [Ring R]

/-- `pp x n = x 0 * x 1 * ⋯ * x (n - 1)`. -/
def pp (x : ℕ → R) (n : ℕ) : R := ((List.range n).map x).prod

@[simp] theorem pp_zero (x : ℕ → R) : pp x 0 = 1 := by simp [pp]

theorem pp_succ (x : ℕ → R) (n : ℕ) : pp x (n + 1) = pp x n * x n := by
  simp [pp, List.range_succ]

theorem pp_add (x : ℕ → R) (a b : ℕ) :
    pp x (a + b) = pp x a * pp (fun k => x (a + k)) b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← add_assoc, pp_succ, ih, pp_succ, mul_assoc]

theorem pp_succ' (x : ℕ → R) (n : ℕ) : pp x (n + 1) = x 0 * pp (fun k => x (k + 1)) n := by
  rw [add_comm, pp_add]
  simp [pp_succ, add_comm]

theorem pp_eq_ofFn (x : ℕ → R) (n : ℕ) :
    pp x (n + 1) = (List.ofFn (fun i : Fin (n + 1) => x i)).prod := by
  induction n with
  | zero => simp [pp]
  | succ n ih =>
    conv_rhs => rw [List.ofFn_succ', List.prod_concat]
    rw [pp_succ, ih]
    rfl

theorem pp_mem {N : Set R} (hmul : ∀ a ∈ N, ∀ b ∈ N, a * b ∈ N) {x : ℕ → R}
    (hx : ∀ k, x k ∈ N) (n : ℕ) : pp x (n + 1) ∈ N := by
  induction n with
  | zero => simpa [pp_succ] using hx 0
  | succ n ih => rw [pp_succ]; exact hmul _ ih _ (hx _)

/-- `w` *has an infinite `N`-chain*: some sequence `x` in `N` with `w * x 0 * ⋯ * x (n-1) ≠ 0`
for every `n` (C–H 1.32, mirrored). -/
def HasChain (N : Set R) (w : R) : Prop :=
  ∃ x : ℕ → R, (∀ k, x k ∈ N) ∧ ∀ n, w * pp x n ≠ 0

theorem HasChain.ne_zero {N : Set R} {w : R} (h : HasChain N w) : w ≠ 0 := by
  obtain ⟨x, -, hx⟩ := h
  simpa using hx 0

/-- `HasChain N 1` is the negation of Tau Ceti's left T-nilpotence of the subset `N`. -/
theorem hasChain_one_iff_not_isLeftTNilpotent {N : Set R} :
    HasChain N 1 ↔ ¬ TauCeti.IsLeftTNilpotent N := by
  simp [HasChain, pp, TauCeti.isLeftTNilpotent_iff, not_forall]

theorem HasChain.exists_mul {N : Set R} {w : R} (h : HasChain N w) :
    ∃ z ∈ N, HasChain N (w * z) := by
  obtain ⟨x, hxN, hx⟩ := h
  refine ⟨x 0, hxN 0, fun k => x (k + 1), fun k => hxN _, fun n => ?_⟩
  rw [mul_assoc, ← pp_succ']
  exact hx _

/-- One step of Fisher's construction: among the `z ∈ N` for which `w * z` still has an infinite
chain, pick one whose left annihilator `l(z)` is maximal (ACC on left annihilators). -/
theorem exists_step (hacc : WellFoundedGT (LeftAnnihilatorPoset R)) {N : Set R} {w : R}
    (h : HasChain N w) :
    ∃ z ∈ N, HasChain N (w * z) ∧ ∀ x ∈ N, HasChain N (w * x) →
      (∀ r, r * z = 0 → r * x = 0) → ∀ r, r * x = 0 → r * z = 0 := by
  let S : Set (LeftAnnihilatorPoset R) :=
    {I | ∃ x ∈ N, HasChain N (w * x) ∧ I.val = leftAnnihilator {x}}
  obtain ⟨z, hzN, hz⟩ := h.exists_mul
  obtain ⟨I, ⟨y, hyN, hy, hIy⟩, hmax⟩ :=
    wellFounded_gt.has_min S ⟨⟨leftAnnihilator {z}, {z}, rfl⟩, z, hzN, hz, rfl⟩
  refine ⟨y, hyN, hy, fun x hxN hx hle r hr => ?_⟩
  have hle' : I ≤ ⟨leftAnnihilator {x}, {x}, rfl⟩ := by
    change I.val ≤ leftAnnihilator {x}
    rw [hIy]
    intro s hs
    simpa using hle s (by simpa using hs)
  by_contra hrz
  refine hmax _ ⟨x, hxN, hx, rfl⟩ (lt_of_le_of_ne hle' fun heq => hrz ?_)
  have : r ∈ I.val := by rw [heq]; simpa using hr
  rw [hIy] at this
  simpa using this

/-- **Fisher's sequence** (C–H Lemma 1.32, construction): `y n ∈ N`, every `y 0 ⋯ y n` has an
infinite chain, and `l(y n)` is maximal among `l(x)`, `x ∈ N` with `y 0 ⋯ y (n-1) x` having an
infinite chain. -/
theorem exists_seq (hacc : WellFoundedGT (LeftAnnihilatorPoset R)) {N : Set R}
    (h1 : HasChain N 1) :
    ∃ y : ℕ → R, (∀ n, y n ∈ N) ∧ (∀ n, HasChain N (pp y (n + 1))) ∧
      ∀ n, ∀ x ∈ N, HasChain N (pp y n * x) →
        (∀ r, r * y n = 0 → r * x = 0) → ∀ r, r * x = 0 → r * y n = 0 := by
  classical
  have hstep : ∀ w : R, ∃ z : R, HasChain N w → (z ∈ N ∧ HasChain N (w * z) ∧
      ∀ x ∈ N, HasChain N (w * x) →
        (∀ r, r * z = 0 → r * x = 0) → ∀ r, r * x = 0 → r * z = 0) := by
    intro w
    by_cases hw : HasChain N w
    · obtain ⟨z, hz⟩ := exists_step hacc hw
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose next hnext using hstep
  let P : ℕ → R := fun n => Nat.rec (motive := fun _ => R) 1 (fun _ p => p * next p) n
  have hPs : ∀ n, P (n + 1) = P n * next (P n) := fun n => rfl
  have hpp : ∀ n, pp (fun k => next (P k)) n = P n := by
    intro n
    induction n with
    | zero => simp [P]
    | succ n ih => rw [pp_succ, ih, hPs]
  have hch : ∀ n, HasChain N (P n) := by
    intro n
    induction n with
    | zero => exact h1
    | succ n ih => rw [hPs]; exact (hnext _ ih).2.1
  refine ⟨fun k => next (P k), fun n => (hnext _ (hch n)).1, fun n => ?_, fun n => ?_⟩
  · rw [hpp]; exact hch (n + 1)
  · rw [hpp]; exact (hnext _ (hch n)).2.2

/-- If `l(v * b) ⊆ l(b)` and `v` is nilpotent then `b = 0`. -/
theorem eq_zero_of_leftAnn {v b : R} (hv : IsNilpotent v)
    (h : ∀ r, r * (v * b) = 0 → r * b = 0) : b = 0 := by
  obtain ⟨m, hm⟩ := hv
  have key : ∀ k, v ^ k * b = 0 → b = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      exact ih (h _ (by rw [← mul_assoc, ← pow_succ, hk]))
  exact key m (by rw [hm, zero_mul])

/-- **C–H Lemma 1.32, mirrored.**  ACC on left annihilators, `N` multiplicatively closed and nil,
and `N` not left T-nilpotent (`HasChain N 1`) give `a, y : ℕ → R` with `a n ≠ 0`,
`a n * y i = 0` for `i ≤ n`, `a n * y (n + 1) = a (n + 1)` and `l(a n) = l(a 0)`. -/
theorem exists_fisher (hacc : WellFoundedGT (LeftAnnihilatorPoset R)) {N : Set R}
    (hmul : ∀ a ∈ N, ∀ b ∈ N, a * b ∈ N) (hnil : ∀ a ∈ N, IsNilpotent a) (h1 : HasChain N 1) :
    ∃ a y : ℕ → R, (∀ n, a n ≠ 0) ∧ (∀ i n, i ≤ n → a n * y i = 0) ∧
      (∀ n, a n * y (n + 1) = a (n + 1)) ∧ ∀ n r, r * a n = 0 ↔ r * a 0 = 0 := by
  obtain ⟨y, hyN, hych, hymax⟩ := exists_seq hacc h1
  -- `Q i j = y i * ⋯ * y (i + j)`
  let Q : ℕ → ℕ → R := fun i j => pp (fun k => y (i + k)) (j + 1)
  have hQ1 : ∀ i j, pp y i * Q i j = pp y (i + j + 1) := fun i j => (pp_add y i (j + 1)).symm
  have hQN : ∀ i j, Q i j ∈ N := fun i j => pp_mem hmul (fun k => hyN _) j
  have hQhead : ∀ i j, Q i j = y i * pp (fun k => y (i + 1 + k)) j := by
    intro i j
    simp only [Q, pp_succ', add_zero]
    congr 2
    funext k
    congr 1
    omega
  -- `l(y i) = l(Q i j)`
  have hF4 : ∀ i j r, r * Q i j = 0 → r * y i = 0 := by
    intro i j
    refine hymax i (Q i j) (hQN i j) (by rw [hQ1]; exact hych _) fun r hr => ?_
    rw [hQhead, ← mul_assoc, hr, zero_mul]
  -- `y 0 ⋯ y (i + j) * y i = 0`
  have hF5 : ∀ i j, pp y (i + j + 1) * y i = 0 := by
    intro i j
    by_contra hne
    have hchain : HasChain N (pp y i * (Q i j * y i)) := by
      refine ⟨fun k => y (i + 1 + k), fun k => hyN _, fun m hm => hne ?_⟩
      rw [← mul_assoc, hQ1, mul_assoc, ← hQhead] at hm
      exact hF4 i m _ hm
    have hann := hymax i _ (hmul _ (hQN i j) _ (hyN i)) hchain fun r hr => by
      rw [hQhead, ← mul_assoc, ← mul_assoc, hr, zero_mul, zero_mul]
    have hy0 : y i = 0 := eq_zero_of_leftAnn (hnil _ (hQN i j)) hann
    exact (hych i).ne_zero (by rw [pp_succ, hy0, mul_zero])
  have ha0 : pp y 1 = y 0 := by simp [pp]
  refine ⟨fun n => pp y (n + 1), y, fun n => (hych n).ne_zero, fun i n hin => ?_,
    fun n => (pp_succ y (n + 1)).symm, fun n r => ?_⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hin
    exact hF5 i d
  · have hQ0 : pp y (n + 1) = Q 0 n := by simp [Q]
    simp only [ha0]
    constructor
    · intro hr
      rw [hQ0] at hr
      exact hF4 0 n r hr
    · intro hr
      rw [pp_succ', ← mul_assoc, hr, zero_mul]

/-! ### Consequences of Fisher's sequence -/

section Consequences

variable {a y : ℕ → R} (hya : ∀ i n, i ≤ n → a n * y i = 0)
  (hsucc : ∀ n, a n * y (n + 1) = a (n + 1)) (hann : ∀ n r, r * a n = 0 ↔ r * a 0 = 0)
include hya hsucc hann

/-- The sum `∑ R aₙ` is direct, elementwise. -/
theorem eq_zero_of_sum_eq_zero {s : Finset ℕ} {g : ℕ → R} (hg : ∀ j, ∃ c, g j = c * a j)
    (hs : ∑ j ∈ s, g j = 0) : ∀ k ∈ s, g k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hmul : ∑ j ∈ s, g j * y (k + 1) = 0 := by rw [← Finset.sum_mul, hs, zero_mul]
    rw [Finset.sum_eq_single_of_mem k hk fun j hj hjk => ?_] at hmul
    · obtain ⟨c, hc⟩ := hg k
      rw [hc, mul_assoc, hsucc, hann, ← hann k] at hmul
      rw [hc, hmul]
    · rcases lt_or_gt_of_ne hjk with hlt | hgt
      · rw [ih j hlt hj, zero_mul]
      · obtain ⟨c, hc⟩ := hg j
        rw [hc, mul_assoc, hya _ _ hgt, mul_zero]

/-- **The left ideals `R aₙ` are independent** (C–H 1.32(i), mirrored). -/
theorem iSupIndep_span : iSupIndep (fun n => (Submodule.span R {a n} : Submodule R R)) := by
  classical
  refine iSupIndep_nat_of_disjoint_sup_range _ fun n => ?_
  rw [Submodule.disjoint_def]
  intro x hx hxs
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [Finset.sup_eq_iSup, Submodule.mem_iSup_finset_iff_exists_sum] at hxs
  obtain ⟨μ, hμ⟩ := hxs
  let g : ℕ → R := fun j => if j = n then -(c • a n) else (μ j : R)
  have hg : ∀ j, ∃ d, g j = d * a j := by
    intro j
    by_cases hj : j = n
    · subst hj
      exact ⟨-c, by simp [g, smul_eq_mul]⟩
    · obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (μ j).property
      exact ⟨d, by simp [g, hj, ← hd, smul_eq_mul]⟩
  have hnot : n ∉ Finset.range n := by simp
  have hsum : ∑ j ∈ insert n (Finset.range n), g j = 0 := by
    rw [Finset.sum_insert hnot, Finset.sum_congr rfl fun j hj =>
      (by simp [g, show j ≠ n by rintro rfl; exact hnot hj] : g j = (μ j : R)), hμ]
    simp [g]
  have := eq_zero_of_sum_eq_zero hya hsucc hann hg hsum n (Finset.mem_insert_self _ _)
  simpa [g] using this

omit hann in
/-- **The right annihilators `r({aⱼ : j ≥ n})` strictly increase** (C–H 1.32(ii), mirrored), so
there is no ACC on right annihilators. -/
theorem not_P_89_right (ha : ∀ n, a n ≠ 0) : ¬ P_89.right R := by
  intro h
  obtain ⟨n, hn⟩ := h (fun n => {b : Rᵐᵒᵖ | ∀ j, n ≤ j → a j * b.unop = 0})
    (fun n => ⟨{x | ∃ j, n ≤ j ∧ x = MulOpposite.op (a j)}, by
      ext b
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro hb x ⟨j, hj, rfl⟩
        exact MulOpposite.unop_injective (by simpa using hb j hj)
      · intro hb j hj
        simpa using congrArg MulOpposite.unop (hb _ ⟨j, hj, rfl⟩)⟩)
    (fun n b hb j hj => hb j (by omega))
  have hmem := hn (show MulOpposite.op (y (n + 1)) ∈ _ from fun j hj => hya _ _ hj) n le_rfl
  simp only [MulOpposite.unop_op, hsucc] at hmem
  exact ha _ hmem

end Consequences

/-! ### Lemma 1.33 and the two theorems -/

open scoped Pointwise in
/-- **C–H Lemma 1.33 (contrapositive), for ideals**: ACC on left annihilators and a left
T-nilpotent two-sided ideal `I` ⟹ `I` nilpotent.  This is Fisher's Proposition 1.5
(`TauCeti.IsLeftTNilpotent.exists_prod_eq_zero`) converted from pointwise products to `I ^ n`.
-/
theorem isNilpotent_of_isLeftTNilpotent (hacc : P_89.left R) (I : Ideal R) [I.IsTwoSided]
    (hT : IsLeftTNilpotent I) : IsNilpotent I := by
  have : WellFoundedGT (Set.range (Set.leftAnnihilator (S := R))) := by
    refine wellFoundedGT_of_forall_exists_succ_le fun a => ?_
    let X : ℕ → Set R := fun n => Classical.choose (a n).property
    have hX : ∀ n, (a n : Set R) = Set.leftAnnihilator (X n) := fun n =>
      (Classical.choose_spec (a n).property).symm
    obtain ⟨n, hn⟩ := hacc (fun n => (a n : Set R))
      (fun n => by
        refine ⟨X n, ?_⟩
        ext r
        rw [hX n]
        simp [Set.mem_leftAnnihilator])
      (fun n => a.monotone (Nat.le_succ n))
    exact ⟨n, hn⟩
  obtain ⟨n, hn⟩ :=
    TauCeti.IsLeftTNilpotent.exists_prod_eq_zero (S := R) (I := (I : Set R)) hT
  have hn1 : ∀ g : Fin (n + 1) → R, (∀ i, g i ∈ I) → (List.ofFn g).prod = 0 := by
    intro g hg
    rw [List.ofFn_succ', List.prod_concat]
    have hprefix : (List.ofFn fun i : Fin n => g i.castSucc).prod = 0 :=
      hn (fun i => g i.castSucc) (fun i => hg _)
    rw [hprefix, zero_mul]
  have hpow : ∀ k : ℕ, I ^ (k + 1) = Ideal.span (((I : Set R) ^ (k + 1))) := by
    intro k
    induction k with
    | zero =>
      rw [zero_add, Submodule.pow_one, pow_one]
      exact (Ideal.span_eq I).symm
    | succ k ih =>
      have : (Ideal.span (I : Set R)).IsTwoSided := by
        rw [Ideal.span_eq]; infer_instance
      rw [Ideal.IsTwoSided.pow_succ, ih]
      conv_lhs => arg 1; rw [← Ideal.span_eq I]
      rw [Ideal.span_mul_span]
      congr 1
      exact (pow_succ' (I : Set R) (k + 1)).symm
  refine ⟨n + 1, ?_⟩
  rw [hpow n, Submodule.zero_eq_bot, Submodule.span_eq_bot]
  intro x hx
  rw [Set.mem_pow] at hx
  obtain ⟨f, rfl⟩ := hx
  exact hn1 _ (fun i => (f i).property)

/-- A nil left ideal that is not left T-nilpotent has an infinite chain starting at `1`. -/
theorem hasChain_one_of_not (I : Ideal R) (hT : ¬ IsLeftTNilpotent I) :
    HasChain (I : Set R) 1 := by
  rw [isLeftTNilpotent_iff_old] at hT
  push Not at hT
  obtain ⟨f, hfI, hf⟩ := hT
  refine ⟨f, hfI, fun n => ?_⟩
  rw [one_mul]
  cases n with
  | zero =>
    intro h1
    rw [pp_zero] at h1
    apply hf 0
    rw [← pp_eq_ofFn, pp_succ, pp_zero, ← one_mul (f 0), h1, zero_mul]
  | succ n => rw [pp_eq_ofFn]; exact hf n

/-- Fisher's sequence for a nil left ideal that is not left T-nilpotent. -/
theorem exists_fisher_ideal (hacc : WellFoundedGT (LeftAnnihilatorPoset R)) (I : Ideal R)
    (hnil : ∀ x ∈ I, IsNilpotent x) (hT : ¬ IsLeftTNilpotent I) :
    ∃ a y : ℕ → R, (∀ n, a n ≠ 0) ∧ (∀ i n, i ≤ n → a n * y i = 0) ∧
      (∀ n, a n * y (n + 1) = a (n + 1)) ∧ ∀ n r, r * a n = 0 ↔ r * a 0 = 0 :=
  exists_fisher hacc (fun a _ _ hb => I.mul_mem_left a hb) hnil (hasChain_one_of_not I hT)

/-- **Herstein–Small** (C–H Theorem 1.34), for nil two-sided ideals: ACC on left and on right
annihilators ⟹ every nil two-sided ideal is nilpotent. -/
theorem isNilpotent_of_acc_both (hl : P_89.left R) (hr : P_89.right R) (I : Ideal R)
    [I.IsTwoSided] (hnil : ∀ x ∈ I, IsNilpotent x) : IsNilpotent I := by
  by_cases hT : IsLeftTNilpotent I
  · exact isNilpotent_of_isLeftTNilpotent hl I hT
  · obtain ⟨a, y, ha, hya, hsucc, hann⟩ :=
      exists_fisher_ideal (wellFoundedGT_leftAnnihilatorPoset hl) I hnil hT
    exact absurd hr (not_P_89_right hya hsucc ha)

/-- **Lanski** (C–H Theorem 1.35), for nil two-sided ideals, left-handed: in a left Goldie ring
(`P_86.left`: finite left uniform dimension and ACC on left annihilators) every nil two-sided
ideal is nilpotent. -/
theorem isNilpotent_of_goldie (h : P_86.left R) (I : Ideal R) [I.IsTwoSided]
    (hnil : ∀ x ∈ I, IsNilpotent x) : IsNilpotent I := by
  obtain ⟨hudim, hacc⟩ := h
  by_cases hT : IsLeftTNilpotent I
  · exact isNilpotent_of_isLeftTNilpotent (P_89_left_of_wellFoundedGT hacc) I hT
  · obtain ⟨a, y, ha, hya, hsucc, hann⟩ := exists_fisher_ideal hacc I hnil hT
    refine (hudim ⟨fun n => Submodule.span R {a n}, fun n hn => ha n ?_,
      iSupIndep_span hya hsucc hann⟩).elim
    simpa using hn

end FisherNil

end DartLean
