module

public import DartLean.Slop.Matrix.BlockDoublingLimit
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Colimit.DirectLimit

@[expose] public section

/-!
# A simple locally matricial `ℚ`-algebra with "tower" idempotents

A Bratteli-diagram direct limit `B` of `Lvl n = ∏_{s=0}^{n} M_{D n}(ℚ)` (summand `0` is the
*reservoir*, summands `1..n` are *towers*), used to refute that products of fully idempotent
rings are fully idempotent (MP_6 for P_16).  With `C n = L n + n + 1`, `L n = (n+1)·2^(n+5)`,
the one-step embedding `step n` is block-diagonal with `C n` blocks:

* reservoir: `L n` copies of the reservoir, then one copy of each summand `0..n`;
* tower `1 ≤ s ≤ n`: `L n` copies of itself, then `n + 1` copies of the reservoir;
* new tower `n+1`: `C n` copies of the reservoir.

## Main results

* `B`, `of n : Lvl n →+* B` (`of_injective`, `of_lift`, `of_step`, `exists_level`),
  `Algebra ℚ B`, and `IsSimpleRing B`.
* Orthogonal idempotents `q J : B` (`q 0 = 0`): `isIdempotentElem_q`, `q_mul_q_of_ne`, with
  canonical level-`n` representatives `q_eq : q J = of n (dg (T J (J+1) n))`.  `q (k+1)` sits
  in the new tower `k+1` on the first half of the blocks, where the reservoir of all earlier
  idempotents vanishes.
* `rank_certificate`: for every `m` there is `j₀` with `m · rank(∑_{j₀ ≤ j < J} q_j) <
  rank(q_J)` in tower `J` at every level `n ≥ J`.  The proof tracks normalized ranks: the
  reservoir weight of all idempotents stays `≤ 1/16`, the tail's weight (reservoir and tower `J`)
  stays `≤ δ m = 2^{-(m+4)}`, and `q_J` keeps weight `≥ 465/1024 - 1/32` in tower `J`.
-/

namespace DartLean
namespace R_100255

open Matrix

/-- Multiplicity of a summand inside itself at the next level. -/
abbrev L (n : ℕ) : ℕ := (n + 1) * 2 ^ (n + 5)

/-- Number of diagonal blocks at step `n → n+1`. -/
abbrev C (n : ℕ) : ℕ := L n + (n + 1)

/-- Index type of the matrix summands at level `n`. -/
@[reducible] def Idx (n : ℕ) : Type := Nat.rec (Fin 1) (fun k J ↦ J × Fin (C k)) n

instance instDecEqIdx : ∀ n, DecidableEq (Idx n)
  | 0 => inferInstanceAs (DecidableEq (Fin 1))
  | n + 1 => letI := instDecEqIdx n; inferInstanceAs (DecidableEq (Idx n × Fin (C n)))

instance instFintypeIdx : ∀ n, Fintype (Idx n)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | n + 1 => letI := instFintypeIdx n; inferInstanceAs (Fintype (Idx n × Fin (C n)))

/-- Level-`n` algebra: `n+1` copies of `M_{D n}(ℚ)`; summand `0` is the reservoir. -/
abbrev Lvl (n : ℕ) : Type := Fin (n + 1) → Matrix (Idx n) (Idx n) ℚ

/-- The summand of level `n` that the non-extra blocks of summand `s'` of level `n+1` copy. -/
def towerOf (n : ℕ) (s' : Fin (n + 2)) : Fin (n + 1) :=
  if h : s' = Fin.last (n + 1) then 0 else s'.castPred h

/-- The source summand of block `b` of summand `s'` of level `n+1`. -/
def src (n : ℕ) (s' : Fin (n + 2)) : Fin (C n) → Fin (n + 1) :=
  Fin.addCases (m := L n) (n := n + 1) (fun _ ↦ towerOf n s') (fun i ↦ if s' = 0 then i else 0)

/-- The one-step embedding. -/
def step (n : ℕ) : Lvl n →+* Lvl (n + 1) :=
  RingHom.pi fun s' ↦ (blockDiagonalRingHom (Idx n) (Fin (C n)) ℚ).comp
    (RingHom.pi fun b ↦ Pi.evalRingHom _ (src n s' b))

theorem step_apply (n : ℕ) (x : Lvl n) (s' : Fin (n + 2)) :
    step n x s' = blockDiagonal (fun b ↦ x (src n s' b)) := rfl


@[simp] theorem src_natAdd_zero (n : ℕ) (i : Fin (n + 1)) : src n 0 (Fin.natAdd (L n) i) = i := by
  simp [src]

theorem step_injective (n : ℕ) : Function.Injective (step n) := by
  intro x y h
  funext s i j
  have := congrFun (congrFun (congrFun h 0) (i, Fin.natAdd (L n) s)) (j, Fin.natAdd (L n) s)
  simpa [step_apply, blockDiagonal_apply_eq] using this

/-! ## The direct limit -/

/-- The composite structure map `Lvl n →+* Lvl m`. -/
abbrev lift (n m : ℕ) (h : n ≤ m) : Lvl n →+* Lvl m := BlockDoubling.tower step n m h

instance : DirectedSystem Lvl (fun i j h ↦ lift i j h) := BlockDoubling.towerDirectedSystem step

theorem lift_injective (n m : ℕ) (h : n ≤ m) : Function.Injective (lift n m h) :=
  BlockDoubling.tower_injective step step_injective n m h

theorem lift_self (n : ℕ) (x : Lvl n) : lift n n le_rfl x = x := by
  simp [lift]

theorem lift_succ (n m : ℕ) (h : n ≤ m) (x : Lvl n) :
    lift n (m + 1) (h.trans m.le_succ) x = step m (lift n m h x) := by
  simp only [lift, BlockDoubling.tower_succ step n m h, RingHom.comp_apply]

/-- The simple locally matricial `ℚ`-algebra. -/
abbrev B : Type := _root_.DirectLimit Lvl (fun i j h ↦ lift i j h)

/-- The canonical map from level `n`. -/
noncomputable def of (n : ℕ) : Lvl n →+* B := DirectLimit.Ring.of Lvl (fun i j h ↦ lift i j h) n

theorem of_lift (n m : ℕ) (h : n ≤ m) (x : Lvl n) : of m (lift n m h x) = of n x :=
  DirectLimit.Ring.of_f h x

theorem of_step (n : ℕ) (x : Lvl n) : of (n + 1) (step n x) = of n x := by
  rw [← of_lift n (n + 1) n.le_succ x, lift_succ n n le_rfl, lift_self]

theorem of_injective (n : ℕ) : Function.Injective (of n) :=
  DirectLimit.mk_injective _ lift_injective n

theorem exists_of (x : B) : ∃ n y, of n y = x := by
  obtain ⟨n, y, rfl⟩ := DirectLimit.exists_eq_mk _ x
  exact ⟨n, y, rfl⟩

/-- Every finite subset of `B` comes from a single level. -/
theorem exists_level (s : Finset B) : ∃ n, ∀ x ∈ s, ∃ y, of n y = x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨k, y, rfl⟩ := exists_of a
    refine ⟨max n k, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨lift k _ (le_max_right n k) y, of_lift _ _ _ _⟩
    · obtain ⟨z, rfl⟩ := hn x hx
      exact ⟨lift n _ (le_max_left n k) z, of_lift _ _ _ _⟩

/-- `B` is a `ℚ`-algebra (scalars enter through level `0`). -/
noncomputable instance : Algebra ℚ B :=
  RingHom.toAlgebra' ((of 0).comp (algebraMap ℚ (Lvl 0))) fun c x ↦ by
    obtain ⟨n, y, rfl⟩ := exists_of x
    simp only [RingHom.comp_apply]
    rw [← of_lift 0 n (Nat.zero_le n), RingHom.map_rat_algebraMap, ← map_mul, ← map_mul,
      Algebra.commutes]

instance : Nontrivial B := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have : (0 : Lvl 0) = 1 := of_injective 0 (by simpa using h)
  exact zero_ne_one (congrFun (congrFun (congrFun this 0) (0 : Fin 1)) (0 : Fin 1))


/-! ## Simplicity -/

theorem step_ne_zero_of (n : ℕ) (x : Lvl n) (s' : Fin (n + 2)) (b : Fin (C n))
    (h : x (src n s' b) ≠ 0) : step n x s' ≠ 0 := by
  intro h0
  apply h
  ext i j
  have := congrFun (congrFun h0 (i, b)) (j, b)
  simpa [step_apply, blockDiagonal_apply_eq] using this

@[simp] theorem src_natAdd_zero' (n : ℕ) (s' : Fin (n + 2)) :
    src n s' (Fin.natAdd (L n) 0) = 0 := by
  simp [src]

/-- Two steps up, a nonzero element is nonzero in every summand. -/
theorem step_step_ne_zero (n : ℕ) (x : Lvl n) (hx : x ≠ 0) (s : Fin (n + 3)) :
    step (n + 1) (step n x) s ≠ 0 := by
  obtain ⟨t, ht⟩ : ∃ t, x t ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  refine step_ne_zero_of _ _ s (Fin.natAdd (L (n + 1)) 0) ?_
  rw [src_natAdd_zero']
  refine step_ne_zero_of _ _ 0 (Fin.natAdd (L n) t) ?_
  rwa [src_natAdd_zero]

/-- In a finite product of full matrix algebras over `ℚ`, an element that is nonzero in every
summand generates the unit ideal, explicitly. -/
theorem exists_sum_eq_one (m : ℕ) (z : Lvl m) (hz : ∀ s, z s ≠ 0) :
    ∃ a b : Fin (m + 1) × Idx m → Lvl m, ∑ p, a p * z * b p = 1 := by
  have hkl : ∀ s, ∃ k l, z s k l ≠ 0 := by
    intro s
    by_contra h
    push Not at h
    exact hz s (Matrix.ext h)
  choose k l hkl using hkl
  refine ⟨fun p ↦ Pi.single p.1 (single p.2 (k p.1) (z p.1 (k p.1) (l p.1))⁻¹),
    fun p ↦ Pi.single p.1 (single (l p.1) p.2 1), ?_⟩
  have key : ∀ p : Fin (m + 1) × Idx m,
      Pi.single p.1 (single p.2 (k p.1) (z p.1 (k p.1) (l p.1))⁻¹) * z *
        Pi.single p.1 (single (l p.1) p.2 1) = (Pi.single p.1 (single p.2 p.2 1) : Lvl m) := by
    rintro ⟨s, i⟩
    funext t
    by_cases h : t = s
    · subst h
      simp [single_mul_mul_single, inv_mul_cancel₀ (hkl t)]
    · simp [h]
  simp only [key]
  funext t
  rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single t]
  · simp only [Pi.single_eq_same]
    rw [sum_single_eq_diagonal]
    rfl
  · intro u _ hu
    simp [Ne.symm hu]
  · simp

instance : IsSimpleRing B := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ ?_
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra h
    push Not at h
    exact hI (by ext y; simp only [TwoSidedIdeal.mem_bot]; exact ⟨h y, fun hy ↦ hy ▸ I.zero_mem⟩)
  obtain ⟨n, y, rfl⟩ := exists_of x
  have hy : y ≠ 0 := by rintro rfl; exact hx0 (map_zero _)
  obtain ⟨a, b, hab⟩ := exists_sum_eq_one (n + 2) _ (step_step_ne_zero n y hy)
  rw [← TwoSidedIdeal.one_mem_iff, ← map_one (of (n + 2)), ← hab, map_sum]
  refine _root_.sum_mem fun p _ ↦ ?_
  rw [map_mul, map_mul, of_step, of_step]
  exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hxI)


/-! ## Diagonal `0/1` elements, given by sets of positions -/

/-- Diagonal positions at level `n`: a summand and an index. -/
abbrev Pos (n : ℕ) : Type := Fin (n + 1) × Idx n

/-- Where a diagonal position of level `n+1` comes from at level `n`. -/
def π (n : ℕ) (p : Pos (n + 1)) : Pos n := (src n p.1 p.2.2, p.2.1)

/-- The diagonal `0/1` element of `Lvl n` supported on the positions `S`. -/
noncomputable def dg {n : ℕ} (S : Set (Pos n)) : Lvl n :=
  fun s ↦ diagonal fun i ↦ S.indicator 1 (s, i)

theorem step_dg (n : ℕ) (S : Set (Pos n)) : step n (dg S) = dg (π n ⁻¹' S) := by
  funext s'
  rw [step_apply]
  simp only [dg]
  rw [blockDiagonal_diagonal]
  congr 1

theorem dg_mul {n : ℕ} (S S' : Set (Pos n)) : dg S * dg S' = dg (S ∩ S') := by
  funext s
  simp only [dg, Pi.mul_apply, diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h1 : (s, i) ∈ S <;> by_cases h2 : (s, i) ∈ S' <;> simp [h1, h2]

@[simp] theorem dg_empty (n : ℕ) : dg (∅ : Set (Pos n)) = 0 := by
  funext s
  simp [dg]

theorem dg_congr {n : ℕ} {S S' : Set (Pos n)} (h : S = S') : dg S = dg S' := h ▸ rfl

/-! ## The idempotents -/

/-- The new idempotent born at level `n+1`, given the positions `S` already used at level `n`:
the first half of the blocks of the new tower, at indices where the reservoir of `S` vanishes. -/
def Qnew (n : ℕ) (S : Set (Pos n)) : Set (Pos (n + 1)) :=
  {p | p.1 = Fin.last (n + 1) ∧ (p.2.2 : ℕ) < C n / 2 ∧ ((0 : Fin (n + 1)), p.2.1) ∉ S}

/-- All positions used by the idempotents born at levels `≤ n`, seen at level `n`. -/
def A : (n : ℕ) → Set (Pos n)
  | 0 => ∅
  | n + 1 => π n ⁻¹' A n ∪ Qnew n (A n)

/-- The idempotent born at level `n` (`Q 0 = ∅`). -/
def Q : (n : ℕ) → Set (Pos n)
  | 0 => ∅
  | n + 1 => Qnew n (A n)

/-- The positions at level `n` of the idempotents born at levels `j` with `a ≤ j < b`. -/
def T (a b : ℕ) : (n : ℕ) → Set (Pos n)
  | 0 => ∅
  | n + 1 => π n ⁻¹' T a b n ∪ {p | a ≤ n + 1 ∧ n + 1 < b ∧ p ∈ Q (n + 1)}

theorem T_eq_empty (a b n : ℕ) (h : n < a) : T a b n = ∅ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [T, ih (by omega), Set.preimage_empty, Set.empty_union]
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    omega

theorem T_succ_of_le (a b n : ℕ) (h : b ≤ n + 1) : T a b (n + 1) = π n ⁻¹' T a b n := by
  simp only [T]
  ext p
  simp only [Set.mem_union, Set.mem_ofPred_eq, or_iff_left_iff_imp]
  omega

theorem T_self (n : ℕ) : T (n + 1) (n + 2) (n + 1) = Q (n + 1) := by
  simp only [T, T_eq_empty (n + 1) (n + 2) n (by omega), Set.preimage_empty, Set.empty_union]
  ext p
  simp

theorem T_mono {a b a' b' : ℕ} (ha : a ≤ a') (hb : b' ≤ b) (n : ℕ) :
    T a' b' n ⊆ T a b n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [T]
    refine Set.union_subset_union (Set.preimage_mono ih) ?_
    rintro p ⟨h1, h2, h3⟩
    exact ⟨by omega, by omega, h3⟩

theorem T_subset_A (a b n : ℕ) : T a b n ⊆ A n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [T, A]
    refine Set.union_subset_union (Set.preimage_mono ih) ?_
    rintro p ⟨-, -, h3⟩
    exact h3

theorem src_last (n : ℕ) (b : Fin (C n)) : src n (Fin.last (n + 1)) b = 0 := by
  induction b using Fin.addCases <;> simp [src, towerOf]

theorem T_disjoint (i j n : ℕ) (hij : i < j) (hjn : j ≤ n) :
    T i (i + 1) n ∩ T j (j + 1) n = ∅ := by
  induction n, hjn using Nat.le_induction with
  | base =>
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [T_succ_of_le i (i + 1) k (by omega), T_self]
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
    intro hp hq
    obtain ⟨h1, -, h3⟩ := hq
    apply h3
    have := T_subset_A i (i + 1) k hp
    simpa [π, h1, src_last] using this
  | succ n hn ih =>
    rw [T_succ_of_le i (i + 1) n (by omega), T_succ_of_le j (j + 1) n (by omega),
      ← Set.preimage_inter, ih, Set.preimage_empty]

/-- The `J`-th idempotent, as an element of level `J`. -/
noncomputable def qLvl (J : ℕ) : Lvl J := dg (Q J)

/-- The `J`-th idempotent of `B` (`q 0 = 0`). -/
noncomputable def q (J : ℕ) : B := of J (qLvl J)

/-- The canonical level-`n` representative of `q J` (`J ≤ n`). -/
theorem lift_qLvl (J n : ℕ) (h : J ≤ n) : lift J n h (qLvl J) = dg (T J (J + 1) n) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [lift_self, qLvl]
    rcases J with _ | k
    · rfl
    · rw [T_self]
  | succ n hn ih =>
    rw [lift_succ J n hn, ih, step_dg, T_succ_of_le _ _ _ (by omega)]

theorem q_eq (J n : ℕ) (h : J ≤ n) : q J = of n (dg (T J (J + 1) n)) := by
  rw [← lift_qLvl J n h, of_lift, q]

theorem q_zero : q 0 = 0 := by
  simp [q, qLvl, Q]

theorem isIdempotentElem_q (J : ℕ) : IsIdempotentElem (q J) := by
  rw [IsIdempotentElem, q, ← map_mul, qLvl, dg_mul, Set.inter_self]

theorem q_mul_q_of_lt {i j : ℕ} (hij : i < j) : q i * q j = 0 := by
  rw [q_eq i j hij.le, q_eq j j le_rfl, ← map_mul, dg_mul, T_disjoint i j j hij le_rfl, dg_empty,
    map_zero]

theorem q_mul_q_of_ne {i j : ℕ} (hij : i ≠ j) : q i * q j = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact q_mul_q_of_lt h
  · rw [q_eq i i le_rfl, q_eq j i h.le, ← map_mul, dg_mul, Set.inter_comm,
      T_disjoint j i i h le_rfl, dg_empty, map_zero]


/-! ## Normalized weights of position sets -/

/-- Number of positions of `S` in summand `s`, as a rational. -/
noncomputable def mass (n : ℕ) (s : Fin (n + 1)) (S : Set (Pos n)) : ℚ :=
  ∑ i : Idx n, S.indicator 1 (s, i)

/-- The size of the matrices at level `n`. -/
abbrev D (n : ℕ) : ℚ := Fintype.card (Idx n)

/-- Normalized weight of `S` in summand `s`. -/
noncomputable def wt (n : ℕ) (s : Fin (n + 1)) (S : Set (Pos n)) : ℚ := mass n s S / D n

theorem D_pos (n : ℕ) : 0 < D n := by
  have : 0 < Fintype.card (Idx n) := by
    induction n with
    | zero => exact Fintype.card_pos_iff.2 ⟨(0 : Fin 1)⟩
    | succ n ih =>
      change 0 < Fintype.card (Idx n × Fin (C n))
      rw [Fintype.card_prod, Fintype.card_fin]
      positivity
  exact_mod_cast this

theorem D_succ (n : ℕ) : D (n + 1) = D n * C n := by
  change ((Fintype.card (Idx n × Fin (C n)) : ℕ) : ℚ) = _
  rw [Fintype.card_prod, Fintype.card_fin]
  push_cast
  rfl

theorem C_pos (n : ℕ) : (0 : ℚ) < C n := by positivity

theorem ind_nonneg {n : ℕ} (S : Set (Pos n)) (p : Pos n) : (0 : ℚ) ≤ S.indicator 1 p := by
  classical
  rw [Set.indicator_apply]; split_ifs <;> norm_num

theorem ind_le_one {n : ℕ} (S : Set (Pos n)) (p : Pos n) : S.indicator (1 : Pos n → ℚ) p ≤ 1 := by
  classical
  rw [Set.indicator_apply]; split_ifs <;> norm_num

theorem mass_nonneg (n : ℕ) (s : Fin (n + 1)) (S : Set (Pos n)) : 0 ≤ mass n s S :=
  Finset.sum_nonneg fun _ _ ↦ ind_nonneg S _

theorem mass_le (n : ℕ) (s : Fin (n + 1)) (S : Set (Pos n)) : mass n s S ≤ D n := by
  rw [mass, D, ← Finset.card_univ, Finset.cast_card]
  exact Finset.sum_le_sum fun _ _ ↦ ind_le_one S _

theorem wt_nonneg (n : ℕ) (s : Fin (n + 1)) (S : Set (Pos n)) : 0 ≤ wt n s S :=
  div_nonneg (mass_nonneg n s S) (D_pos n).le

theorem wt_le_one (n : ℕ) (s : Fin (n + 1)) (S : Set (Pos n)) : wt n s S ≤ 1 :=
  (div_le_one₀ (D_pos n)).2 (mass_le n s S)

theorem mass_mono {n : ℕ} {s : Fin (n + 1)} {S S' : Set (Pos n)}
    (h : ∀ i, (s, i) ∈ S → (s, i) ∈ S') : mass n s S ≤ mass n s S' := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : (s, i) ∈ S
  · simp [hi, h i hi]
  · simp only [hi, not_false_eq_true, Set.indicator_of_notMem]
    exact ind_nonneg S' _

theorem wt_mono {n : ℕ} {s : Fin (n + 1)} {S S' : Set (Pos n)}
    (h : ∀ i, (s, i) ∈ S → (s, i) ∈ S') : wt n s S ≤ wt n s S' :=
  div_le_div_of_nonneg_right (mass_mono h) (D_pos n).le

theorem mass_preimage (n : ℕ) (s' : Fin (n + 2)) (S : Set (Pos n)) :
    mass (n + 1) s' (π n ⁻¹' S) = ∑ b : Fin (C n), mass n (src n s' b) S := by
  change ∑ p : Idx n × Fin (C n), _ = _
  rw [Fintype.sum_prod_type_right]
  rfl

theorem wt_preimage (n : ℕ) (s' : Fin (n + 2)) (S : Set (Pos n)) :
    wt (n + 1) s' (π n ⁻¹' S) = (∑ b : Fin (C n), wt n (src n s' b) S) / C n := by
  simp only [wt]
  rw [mass_preimage, D_succ, ← Finset.sum_div, div_div, mul_comm (D n)]

@[simp] theorem src_castAdd (n : ℕ) (s' : Fin (n + 2)) (i : Fin (L n)) :
    src n s' (Fin.castAdd (n + 1) i) = towerOf n s' := by
  simp [src]

@[simp] theorem src_natAdd (n : ℕ) (s' : Fin (n + 2)) (i : Fin (n + 1)) :
    src n s' (Fin.natAdd (L n) i) = if s' = 0 then i else 0 := by
  simp [src]

@[simp] theorem towerOf_castSucc (n : ℕ) (t : Fin (n + 1)) : towerOf n t.castSucc = t := by
  simp [towerOf, Fin.castSucc_ne_last]

theorem sum_src (n : ℕ) (s' : Fin (n + 2)) (f : Fin (n + 1) → ℚ) :
    ∑ b : Fin (C n), f (src n s' b) =
      L n * f (towerOf n s') + ∑ i : Fin (n + 1), f (if s' = 0 then i else 0) := by
  rw [Fin.sum_univ_add]
  simp

/-- Reservoir: weight grows by at most `n / C n`. -/
theorem wt_reservoir_le (n : ℕ) (S : Set (Pos n)) :
    wt (n + 1) 0 (π n ⁻¹' S) ≤ wt n 0 S + (n + 1) / C n := by
  rw [wt_preimage, sum_src n 0 (fun t ↦ wt n t S)]
  have h0 : towerOf n 0 = 0 := by
    rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl, towerOf_castSucc]
  simp only [h0, ite_true]
  have hsum : ∑ i : Fin (n + 1), wt n i S ≤ ∑ _i : Fin (n + 1), (wt n 0 S + 1) :=
    Finset.sum_le_sum fun i _ ↦ by linarith [wt_le_one n i S, wt_nonneg n 0 S]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [div_le_iff₀ (C_pos n), add_mul, div_mul_cancel₀ _ (C_pos n).ne']
  have hC : (C n : ℚ) = L n + (n + 1) := by push_cast [C]; ring
  rw [hC]
  have := wt_nonneg n 0 S
  push_cast at hsum ⊢
  nlinarith

/-- Old tower `t ≠ 0`: the weight is an average of its own and the reservoir's. -/
theorem sum_src_tower (n : ℕ) (t : Fin (n + 1)) (ht : t ≠ 0) (f : Fin (n + 1) → ℚ) :
    ∑ b : Fin (C n), f (src n t.castSucc b) = L n * f t + (n + 1) * f 0 := by
  rw [sum_src, towerOf_castSucc]
  have : t.castSucc ≠ 0 := by
    intro h; apply ht; rw [← Fin.castSucc_inj]; simpa using h
  simp [this]

theorem wt_tower_le (n : ℕ) (t : Fin (n + 1)) (ht : t ≠ 0) (S : Set (Pos n)) (M : ℚ)
    (h1 : wt n t S ≤ M) (h2 : wt n 0 S ≤ M) : wt (n + 1) t.castSucc (π n ⁻¹' S) ≤ M := by
  rw [wt_preimage, sum_src_tower n t ht (fun t ↦ wt n t S), div_le_iff₀ (C_pos n)]
  have hC : (C n : ℚ) = L n + (n + 1) := by push_cast [C]; ring
  rw [hC]
  have hL : (0 : ℚ) ≤ L n := by positivity
  nlinarith

theorem wt_tower_ge (n : ℕ) (t : Fin (n + 1)) (ht : t ≠ 0) (S : Set (Pos n)) :
    wt n t S - (n + 1) / C n ≤ wt (n + 1) t.castSucc (π n ⁻¹' S) := by
  rw [wt_preimage, sum_src_tower n t ht (fun t ↦ wt n t S), sub_le_iff_le_add, ← add_div,
    le_div_iff₀ (C_pos n)]
  have hC : (C n : ℚ) = L n + (n + 1) := by push_cast [C]; ring
  rw [hC]
  have := wt_le_one n t S
  have := wt_nonneg n 0 S
  nlinarith

theorem wt_last (n : ℕ) (S : Set (Pos n)) :
    wt (n + 1) (Fin.last (n + 1)) (π n ⁻¹' S) = wt n 0 S := by
  rw [wt_preimage]
  simp only [src_last, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp


/-! ## The quantitative estimates -/

/-- The error budget from level `k` on: `∑_{i ≥ k} (i+1)/C i ≤ δ k`. -/
noncomputable def δ (k : ℕ) : ℚ := 1 / 2 ^ (k + 4)

theorem δ_nonneg (k : ℕ) : 0 ≤ δ k := div_nonneg zero_le_one (by positivity)

theorem step_const (n : ℕ) : (n + 1 : ℚ) / C n ≤ δ n - δ (n + 1) := by
  have h : δ n - δ (n + 1) = 1 / 2 ^ (n + 5) := by
    unfold δ; rw [show n + 1 + 4 = (n + 4) + 1 by ring, show n + 5 = (n + 4) + 1 by ring,
      pow_succ, pow_succ]; field_simp; ring
  rw [h, div_le_div_iff₀ (C_pos n) (by positivity : (0 : ℚ) < 2 ^ (n + 5)), one_mul]
  have : (C n : ℚ) = (n + 1) * 2 ^ (n + 5) + (n + 1) := by push_cast [C, L]; ring
  rw [this]
  have : (0 : ℚ) ≤ n + 1 := by positivity
  linarith

theorem C_ge (n : ℕ) : (32 : ℚ) ≤ C n := by
  have : (C n : ℚ) = (n + 1) * 2 ^ (n + 5) + (n + 1) := by push_cast [C, L]; ring
  rw [this]
  have h1 : (32 : ℚ) ≤ 2 ^ (n + 5) := by
    rw [pow_add]; norm_num
    exact_mod_cast Nat.one_le_two_pow
  have h2 : (1 : ℚ) ≤ n + 1 := by have : (0 : ℚ) ≤ n := n.cast_nonneg; linarith
  nlinarith

@[simp] theorem mass_empty (n : ℕ) (s : Fin (n + 1)) : mass n s ∅ = 0 := by simp [mass]

@[simp] theorem wt_empty (n : ℕ) (s : Fin (n + 1)) : wt n s ∅ = 0 := by simp [wt]

/-- The reservoir weight of a family of sets that only grows outside the reservoir. -/
theorem reservoir_bound (S : ∀ n, Set (Pos n))
    (hS : ∀ n i, ((0 : Fin (n + 2)), i) ∈ S (n + 1) → ((0 : Fin (n + 2)), i) ∈ π n ⁻¹' S n)
    (k n : ℕ) (hkn : k ≤ n) : wt n 0 (S n) ≤ wt k 0 (S k) + δ k - δ n := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h1 := wt_mono (s := 0) (hS n)
    have h2 := wt_reservoir_le n (S n)
    have h3 := step_const n
    linarith

theorem last_ne_zero (n : ℕ) : Fin.last (n + 1) ≠ 0 := by
  simp [Fin.ext_iff]

theorem A_hS (n : ℕ) (i : Idx (n + 1)) :
    ((0 : Fin (n + 2)), i) ∈ A (n + 1) → ((0 : Fin (n + 2)), i) ∈ π n ⁻¹' A n := by
  rintro (h | ⟨h, -⟩)
  · exact h
  · exact absurd h.symm (last_ne_zero n)

theorem T_hS (a b n : ℕ) (i : Idx (n + 1)) :
    ((0 : Fin (n + 2)), i) ∈ T a b (n + 1) → ((0 : Fin (n + 2)), i) ∈ π n ⁻¹' T a b n := by
  rintro (h | ⟨-, -, h, -⟩)
  · exact h
  · exact absurd h.symm (last_ne_zero n)

theorem wt_A_le (n : ℕ) : wt n 0 (A n) ≤ 1 / 16 := by
  have := reservoir_bound A A_hS 0 n (Nat.zero_le n)
  have h0 : wt 0 0 (A 0) = 0 := wt_empty 0 0
  have := δ_nonneg n
  have : δ 0 = 1 / 16 := by norm_num [δ]
  linarith

theorem mass_Qnew (n : ℕ) (S : Set (Pos n)) :
    mass (n + 1) (Fin.last (n + 1)) (Qnew n S) = (C n / 2 : ℕ) * (D n - mass n 0 S) := by
  classical
  change ∑ p : Idx n × Fin (C n), _ = _
  rw [Fintype.sum_prod_type_right]
  have hpt : ∀ (i : Idx n) (b : Fin (C n)), (Qnew n S).indicator 1 (Fin.last (n + 1), (i, b)) =
      (if (b : ℕ) < C n / 2 then (1 : ℚ) else 0) * (1 - S.indicator 1 ((0 : Fin (n + 1)), i)) := by
    intro i b
    by_cases hb : (b : ℕ) < C n / 2 <;> by_cases hi : ((0 : Fin (n + 1)), i) ∈ S <;>
      simp [Qnew, hb, hi]
  simp only [hpt, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  · rw [Finset.sum_boole, Fin.card_filter_val_lt]
    congr 1
    exact_mod_cast min_eq_right (Nat.div_le_self _ _)
  · rw [Finset.sum_sub_distrib, mass]
    simp

/-- The weight of the `(k+1)`-st idempotent in its own tower at its birth. -/
theorem wt_Q_birth (k : ℕ) : 465 / 1024 ≤ wt (k + 1) (Fin.last (k + 1)) (Q (k + 1)) := by
  have hA := wt_A_le k
  have hm := mass_Qnew k (A k)
  have hK : (C k : ℚ) ≤ 2 * ((C k / 2 : ℕ) : ℚ) + 1 := by
    have : C k ≤ 2 * (C k / 2) + 1 := by omega
    exact_mod_cast this
  have hC := C_ge k
  have hD := D_pos k
  have hw : wt (k + 1) (Fin.last (k + 1)) (Q (k + 1)) =
      ((C k / 2 : ℕ) : ℚ) / C k * (1 - wt k 0 (A k)) := by
    rw [wt, Q, hm, D_succ, wt]
    field_simp
  rw [hw]
  have h1 : (31 / 64 : ℚ) ≤ ((C k / 2 : ℕ) : ℚ) / C k := by
    rw [le_div_iff₀ (C_pos k)]; linarith
  have h2 : (15 / 16 : ℚ) ≤ 1 - wt k 0 (A k) := by linarith
  calc (465 / 1024 : ℚ) = 31 / 64 * (15 / 16) := by norm_num
    _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (by linarith)

/-- The `J`-th idempotent keeps most of its weight in tower `J` at every later level. -/
theorem wt_q_ge (J n : ℕ) (hJ : 1 ≤ J) (hn : J ≤ n) :
    465 / 1024 - (δ J - δ n) ≤ wt n ⟨J, by omega⟩ (T J (J + 1) n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨k, rfl⟩ : ∃ k, J = k + 1 := ⟨J - 1, by omega⟩
    rw [T_self, sub_self, sub_zero]
    exact wt_Q_birth k
  | succ n hn ih =>
    rw [T_succ_of_le _ _ _ (by omega)]
    have h := wt_tower_ge n ⟨J, by omega⟩ (by simp [Fin.ext_iff]; omega) (T J (J + 1) n)
    have h3 := step_const n
    have : (⟨J, by omega⟩ : Fin (n + 2)) = Fin.castSucc ⟨J, by omega⟩ := rfl
    rw [this]
    linarith

/-- The tail `∑_{m+1 ≤ j < J} q_j` has small weight in the reservoir and in tower `J`. -/
theorem wt_tail_le (m J n : ℕ) (hJ : m + 1 < J) (hn : J ≤ n) :
    wt n 0 (T (m + 1) J n) ≤ δ m ∧ wt n ⟨J, by omega⟩ (T (m + 1) J n) ≤ δ m := by
  have hres : ∀ k, m ≤ k → wt k 0 (T (m + 1) J k) ≤ δ m := by
    intro k hk
    have := reservoir_bound (T (m + 1) J) (T_hS (m + 1) J) m k hk
    rw [T_eq_empty (m + 1) J m (by omega), wt_empty] at this
    have := δ_nonneg k
    linarith
  refine ⟨hres n (by omega), ?_⟩
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨k, rfl⟩ : ∃ k, J = k + 1 := ⟨J - 1, by omega⟩
    rw [T_succ_of_le _ _ _ le_rfl]
    have : (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
    rw [this, wt_last]
    exact hres k (by omega)
  | succ n hn ih =>
    rw [T_succ_of_le _ _ _ (by omega)]
    have : (⟨J, by omega⟩ : Fin (n + 2)) = Fin.castSucc ⟨J, by omega⟩ := rfl
    rw [this]
    exact wt_tower_le n ⟨J, by omega⟩ (by simp [Fin.ext_iff]; omega) _ _ ih (hres n (by omega))


/-! ## The rank certificate -/

theorem rank_dg {n : ℕ} (S : Set (Pos n)) (s : Fin (n + 1)) :
    ((dg S s).rank : ℚ) = mass n s S := by
  classical
  rw [dg, rank_diagonal, Fintype.card_subtype, Finset.card_filter, mass]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : (s, i) ∈ S <;> simp [h]

theorem rank_sum_dg_le {n : ℕ} (s : Fin (n + 1)) (X : ℕ → Set (Pos n)) (I : Finset ℕ)
    (U : Set (Pos n)) (hU : ∀ j ∈ I, X j ⊆ U) :
    ((∑ j ∈ I, dg (X j)) s).rank ≤ (dg U s).rank := by
  classical
  have hsum : (∑ j ∈ I, dg (X j)) s = diagonal fun i ↦ ∑ j ∈ I, (X j).indicator 1 (s, i) := by
    rw [Finset.sum_apply]
    simp only [dg]
    rw [← Finset.sum_fn]
    exact (map_sum (diagonalAddMonoidHom (Idx n) ℚ) _ I).symm
  rw [hsum, dg, rank_diagonal, rank_diagonal]
  refine Fintype.card_subtype_mono _ _ fun i hi ↦ ?_
  obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have hmem : (s, i) ∈ X j := by
    by_contra h
    exact hne (Set.indicator_of_notMem h _)
  simp [hU j hj hmem]

/-- **Rank certificate.** For every `m` there is a threshold `j₀` such that for all `J > j₀` and
all levels `n ≥ J`, the level-`n` representatives of `q J` and of the tail
`∑_{j₀ ≤ j < J} q j` satisfy `m · rank(tail) < rank(q J)` in some summand (namely tower `J`). -/
theorem rank_certificate (m : ℕ) : ∃ j₀ : ℕ, ∀ J > j₀, ∀ n ≥ J, ∀ yq yP : Lvl n,
    of n yq = q J → of n yP = ∑ j ∈ Finset.Ico j₀ J, q j →
    ∃ s : Fin (n + 1), m * (yP s).rank < (yq s).rank := by
  refine ⟨m + 1, fun J hJ n hn yq yP hq hP ↦ ⟨⟨J, by omega⟩, ?_⟩⟩
  have hyq : yq = dg (T J (J + 1) n) := of_injective n (by rw [hq, q_eq J n hn])
  have hyP : yP = ∑ j ∈ Finset.Ico (m + 1) J, dg (T j (j + 1) n) := by
    apply of_injective n
    rw [hP, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [q_eq j n (by simp at hj; omega)]
  subst hyq hyP
  have hle := rank_sum_dg_le ⟨J, by omega⟩ (fun j ↦ T j (j + 1) n) (Finset.Ico (m + 1) J)
    (T (m + 1) J n) (fun j hj ↦ T_mono (by simp at hj; omega) (by simp at hj; omega) n)
  suffices h : (m : ℚ) * (dg (T (m + 1) J n) ⟨J, by omega⟩).rank <
      (dg (T J (J + 1) n) ⟨J, by omega⟩).rank by
    have h' : m * (dg (T (m + 1) J n) ⟨J, by omega⟩).rank <
        (dg (T J (J + 1) n) ⟨J, by omega⟩).rank := by exact_mod_cast h
    exact lt_of_le_of_lt (Nat.mul_le_mul_left m hle) h'
  rw [rank_dg, rank_dg]
  have hq' := wt_q_ge J n (by omega) hn
  have hP' := (wt_tail_le m J n hJ hn).2
  have hD := D_pos n
  have hδJ : δ J ≤ 1 / 32 := by
    unfold δ
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
    calc (32 : ℚ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (J + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hδn := δ_nonneg n
  have hmδ : (m : ℚ) * δ m < 1 / 16 := by
    have hm : (m : ℚ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
    unfold δ
    rw [pow_add, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℚ) < 2 ^ m := by positivity
    nlinarith
  have hwt : ∀ (s : Fin (n + 1)) (S : Set (Pos n)), mass n s S = wt n s S * D n := by
    intro s S; rw [wt, div_mul_cancel₀ _ hD.ne']
  rw [hwt, hwt, ← mul_assoc]
  refine mul_lt_mul_of_pos_right ?_ hD
  have hm0 : (0 : ℚ) ≤ m := m.cast_nonneg
  have : (m : ℚ) * wt n ⟨J, by omega⟩ (T (m + 1) J n) ≤ m * δ m :=
    mul_le_mul_of_nonneg_left hP' hm0
  linarith

end R_100255
end DartLean
