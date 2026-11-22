module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_46.Def
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! # A finite product of π-regular rings need not be π-regular: the abstract engine

P. V. Danchev and J. Šter, *Generalizing π-regular rings*, Taiwanese J. Math. **19**(6) (2015)
1577–1592, Example 3.3(2), ask whether a finite direct product of π-regular rings is π-regular.
This project found a counterexample (so `MP_5 P_46` is false).  The construction is new; this
file is its **model-independent engine**:

* `Tri` — generic computations with upper-triangular `2 × 2` matrices `!![A, D; 0, B]` over any
  ring: the `n`-th power (`Tri.pow_eq`), the sufficient criterion for a von Neumann inner inverse
  (`Tri.regular_of_inner`, `Tri.pow_regular_of_inner`) and the necessary identity satisfied by an
  upper-triangular inner inverse (`Tri.entry_eq_of_regular`).
* the **diagonalization theorem** (`exists_split`): given a countable subring `T` of a product
  `∏_k R k` whose "blockwise goodness" of powers is controlled by a predicate `good` (sufficient
  `hcrit`, necessary `hnec`, eventually good `hgerm`, good for large exponents `hlarge`, and a
  diagonal bad element `hbad`), there are `S₁, S₂ ⊆ ℕ` with `T_{S₁}`, `T_{S₂}` π-regular but
  `T_{S₁} × T_{S₂}` not π-regular.  Here `T_S` is the image of `T` under restriction to the
  blocks in `S`.
* the refutation `not_MP_5_P_46_of_engine` of `MP_5 P_46` from the same hypotheses.

The combinatorics follows the project notes: enumerate
`T = {y₀, y₁, …}`, choose `1 = L₀ < L₁ < ⋯` so that for every `i ≤ j + 1`, every exponent
`2 ≤ n ≤ 2 L_j` is good for `y_i` in all blocks `≥ L_{j+1}`, and split `ℕ` into the odd and even
intervals `[L_j, L_{j+1})`.

**Remark (inner inverses must be upper-triangular).** For the necessity direction it is *not*
true that the upper-triangular part of an arbitrary inner inverse is again an inner inverse:
over a field, `Y = !![0, 1; 0, 0]` has the inner inverse `!![0, 0; 1, 0]` in the full matrix
ring, but `Y Z Y = 0` for every upper-triangular `Z`.  So `Tri.entry_eq_of_regular` is stated
for upper-triangular `Z`, i.e. for inner inverses inside the triangular subring, and `hnec`
below asks for inner inverses inside `T_S`.
-/

namespace DartLean

namespace PiRegularDiagonal

open Matrix

/-! ## Upper-triangular `2 × 2` matrices -/

namespace Tri

variable {E : Type*} [Ring E]

/-- The off-diagonal entry of the `n`-th power of `!![a, d; 0, b]`:
`Dₙ = ∑_{i<n} aⁱ d b^(n-1-i)`. -/
def offDiag (a d b : E) (n : ℕ) : E :=
  ∑ i ∈ Finset.range n, a ^ i * d * b ^ (n - 1 - i)

theorem offDiag_zero (a d b : E) : offDiag a d b 0 = 0 := by simp [offDiag]

/-- Recurrence `D_{n+1} = a Dₙ + d bⁿ`. -/
theorem offDiag_succ (a d b : E) (n : ℕ) :
    offDiag a d b (n + 1) = a * offDiag a d b n + d * b ^ n := by
  simp only [offDiag, Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ', show n + 1 - 1 - (i + 1) = n - 1 - i by omega, mul_assoc, mul_assoc,
      mul_assoc]
  · simp

/-- `!![a, d; 0, b] ^ n = !![aⁿ, Dₙ; 0, bⁿ]`. -/
theorem pow_eq (a d b : E) (n : ℕ) :
    (!![a, d; 0, b] : Matrix (Fin 2) (Fin 2) E) ^ n = !![a ^ n, offDiag a d b n; 0, b ^ n] := by
  induction n with
  | zero =>
    rw [pow_zero, offDiag_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ', ih, offDiag_succ]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ']

/-- **Sufficiency.** If `p`, `r` are inner inverses of `A`, `B` and the residual
`(1 - A p) D (1 - r B)` vanishes, then `!![p, -(p D r); 0, r]` is an inner inverse of
`!![A, D; 0, B]`. -/
theorem regular_of_inner {A D B p r : E} (hA : A * p * A = A) (hB : B * r * B = B)
    (hD : (1 - A * p) * D * (1 - r * B) = 0) :
    (!![A, D; 0, B] : Matrix (Fin 2) (Fin 2) E) * !![p, -(p * D * r); 0, r] * !![A, D; 0, B] =
      !![A, D; 0, B] := by
  have key : A * p * D + (-(A * (p * D * r)) + D * r) * B = D := by
    calc A * p * D + (-(A * (p * D * r)) + D * r) * B
        = D - (1 - A * p) * D * (1 - r * B) := by noncomm_ring
      _ = D := by rw [hD, sub_zero]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB, key]

/-- **Sufficiency for powers.** If `p`, `r` are inner inverses of `aⁿ`, `bⁿ` and
`(1 - aⁿ p) Dₙ (1 - r bⁿ) = 0`, then `Yⁿ` is regular for `Y = !![a, d; 0, b]`, with the explicit
upper-triangular inner inverse `!![p, -(p Dₙ r); 0, r]`. -/
theorem pow_regular_of_inner {a d b p r : E} {n : ℕ} (ha : a ^ n * p * a ^ n = a ^ n)
    (hb : b ^ n * r * b ^ n = b ^ n)
    (hD : (1 - a ^ n * p) * offDiag a d b n * (1 - r * b ^ n) = 0) :
    (!![a, d; 0, b] : Matrix (Fin 2) (Fin 2) E) ^ n * !![p, -(p * offDiag a d b n * r); 0, r] *
        (!![a, d; 0, b] : Matrix (Fin 2) (Fin 2) E) ^ n =
      (!![a, d; 0, b] : Matrix (Fin 2) (Fin 2) E) ^ n := by
  rw [pow_eq]
  exact regular_of_inner ha hb hD

/-- **Necessity (upper-triangular inner inverses).** If `Z = !![p, u; 0, r]` satisfies
`Y Z Y = Y` for `Y = !![A, D; 0, B]`, then `A p A = A`, `B r B = B` and
`D = A p D + A u B + D r B`; in an endomorphism ring the last identity says that `D` maps
`ker B` into `im A`. -/
theorem entry_eq_of_regular {A D B p u r : E}
    (h : (!![A, D; 0, B] : Matrix (Fin 2) (Fin 2) E) * !![p, u; 0, r] * !![A, D; 0, B] =
      !![A, D; 0, B]) :
    A * p * A = A ∧ B * r * B = B ∧ D = A * p * D + A * u * B + D * r * B := by
  have h00 : A * p * A = A := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 0
  have h11 : B * r * B = B := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 1) 1
  have h01 : A * p * D + (A * u + D * r) * B = D := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 1
  refine ⟨h00, h11, ?_⟩
  calc D = A * p * D + (A * u + D * r) * B := h01.symm
    _ = A * p * D + A * u * B + D * r * B := by noncomm_ring

end Tri

/-! ## Restriction to a set of blocks -/

section Restrict

variable {R : ℕ → Type*} [∀ k, Ring (R k)]

/-- Restriction of `∏_k R k` to the blocks `k ∈ S`. -/
def restrict (S : Set ℕ) : (∀ k, R k) →+* (∀ k : S, R k) :=
  RingHom.pi fun k : S => Pi.evalRingHom R k

@[simp] theorem restrict_apply (S : Set ℕ) (y : ∀ k, R k) (k : S) : restrict S y k = y k := rfl

/-- `T_S`: the image of `T` under restriction to the blocks in `S`. -/
abbrev restrictSub (T : Subring (∀ k, R k)) (S : Set ℕ) : Subring (∀ k : S, R k) :=
  T.map (restrict S)

/-- `w` has a von Neumann regular `n`-th power inside the subring `U`. -/
def PowRegIn {A : Type*} [Ring A] (U : Subring A) (w : A) (n : ℕ) : Prop :=
  ∃ z ∈ U, w ^ n * z * w ^ n = w ^ n

end Restrict

/-! ## The diagonalization -/

section Diagonal

variable {R : ℕ → Type*} [∀ k, Ring (R k)] (T : Subring (∀ k, R k))
  (good : (∀ k, R k) → ℕ → ℕ → Prop)

/-- The hypotheses of the diagonalization theorem, bundled.

* `hcount`: `T` is countable.
* `hcrit` (sufficiency): if block `k` is good for `y` at exponent `n` for every `k ∈ S`, then
  `(y|_S)ⁿ` is regular in `T_S`.
* `hnec` (necessity): if `(y|_S)ⁿ` is regular in `T_S` (inner inverse taken *inside* `T_S`),
  then every block `k ∈ S` is good for `y` at `n`.
* `hlarge`: block `k` is good at every exponent `n ≥ 2k` (in particular block `0` is always good).
* `hgerm`: for every exponent `n ≥ 2`, all sufficiently large blocks are good.
* `hbad`: a diagonal element `y*` for which block `k` is bad at exponent `k`, for all `k ≥ 1`. -/
structure Hyp : Prop where
  hcount : Countable T
  hcrit : ∀ (S : Set ℕ) (y : ∀ k, R k), y ∈ T → ∀ n, 0 < n → (∀ k ∈ S, good y n k) →
    PowRegIn (restrictSub T S) (restrict S y) n
  hnec : ∀ (S : Set ℕ) (y : ∀ k, R k), y ∈ T → ∀ n, 0 < n →
    PowRegIn (restrictSub T S) (restrict S y) n → ∀ k ∈ S, good y n k
  hlarge : ∀ y ∈ T, ∀ n k, 0 < n → 2 * k ≤ n → good y n k
  hgerm : ∀ y ∈ T, ∀ n, 2 ≤ n → ∃ K, ∀ k, K ≤ k → good y n k
  hbad : ∃ y ∈ T, ∀ k, 1 ≤ k → ¬ good y k k

variable {T good}

/-- Uniform germ: for finitely many exponents `2 ≤ n ≤ N`, blocks beyond some `K` are good. -/
theorem Hyp.germ_le (H : Hyp T good) {y : ∀ k, R k} (hy : y ∈ T) (N : ℕ) :
    ∃ K, ∀ n, 2 ≤ n → n ≤ N → ∀ k, K ≤ k → good y n k := by
  induction N with
  | zero => exact ⟨0, fun n h1 h2 => by omega⟩
  | succ N ih =>
    obtain ⟨K₁, hK₁⟩ := ih
    by_cases hN : 2 ≤ N + 1
    · obtain ⟨K₂, hK₂⟩ := H.hgerm y hy (N + 1) hN
      refine ⟨max K₁ K₂, fun n h1 h2 k hk => ?_⟩
      rcases Nat.lt_or_ge n (N + 1) with h | h
      · exact hK₁ n h1 (by omega) k (le_of_max_le_left hk)
      · obtain rfl : n = N + 1 := by omega
        exact hK₂ k (le_of_max_le_right hk)
    · exact ⟨K₁, fun n h1 h2 => by omega⟩

/-- Uniform germ for the first `j + 1` elements of an enumeration. -/
theorem Hyp.germ_le_enum (H : Hyp T good) (e : ℕ → T) (j N : ℕ) :
    ∃ K, ∀ i ≤ j, ∀ n, 2 ≤ n → n ≤ N → ∀ k, K ≤ k → good (e i) n k := by
  induction j with
  | zero =>
    obtain ⟨K, hK⟩ := H.germ_le (e 0).property N
    exact ⟨K, fun i hi => by obtain rfl : i = 0 := by omega
                             exact hK⟩
  | succ j ih =>
    obtain ⟨K₁, hK₁⟩ := ih
    obtain ⟨K₂, hK₂⟩ := H.germ_le (e (j + 1)).property N
    refine ⟨max K₁ K₂, fun i hi n h1 h2 k hk => ?_⟩
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact hK₁ i (by omega) n h1 h2 k (le_of_max_le_left hk)
    · obtain rfl : i = j + 1 := by omega
      exact hK₂ n h1 h2 k (le_of_max_le_right hk)

/-- The cut points `L₀ = 1 < L₁ < ⋯`. -/
noncomputable def Hyp.cut (H : Hyp T good) (e : ℕ → T) : ℕ → ℕ
  | 0 => 1
  | j + 1 => max (H.cut e j + 1) (H.germ_le_enum e (j + 1) (2 * H.cut e j)).choose

theorem Hyp.cut_lt_succ (H : Hyp T good) (e : ℕ → T) (j : ℕ) :
    H.cut e j < H.cut e (j + 1) := by
  change H.cut e j < max _ _
  omega

theorem Hyp.cut_strictMono (H : Hyp T good) (e : ℕ → T) : StrictMono (H.cut e) :=
  strictMono_nat_of_lt_succ (H.cut_lt_succ e)

theorem Hyp.one_le_cut (H : Hyp T good) (e : ℕ → T) (j : ℕ) : 1 ≤ H.cut e j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (H.cut_lt_succ e j).le

theorem Hyp.good_of_cut (H : Hyp T good) (e : ℕ → T) {i j n k : ℕ} (hi : i ≤ j + 1)
    (hn2 : 2 ≤ n) (hn : n ≤ 2 * H.cut e j) (hk : H.cut e (j + 1) ≤ k) : good (e i) n k :=
  (H.germ_le_enum e (j + 1) (2 * H.cut e j)).choose_spec i hi n hn2 hn k
    ((le_max_right _ _).trans hk)

/-- The intervals `[L_j, L_{j+1})` are disjoint. -/
theorem Hyp.cut_interval_unique (H : Hyp T good) (e : ℕ → T) {j j' k : ℕ}
    (h1 : H.cut e j ≤ k) (h2 : k < H.cut e (j + 1)) (h1' : H.cut e j' ≤ k)
    (h2' : k < H.cut e (j' + 1)) : j = j' := by
  have hm := H.cut_strictMono e
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hm.monotone (show j + 1 ≤ j' by omega); omega
  · have := hm.monotone (show j' + 1 ≤ j by omega); omega

/-- The odd half `S₁ = ⋃_{j odd} [L_j, L_{j+1})`. -/
def Hyp.oddSet (H : Hyp T good) (e : ℕ → T) : Set ℕ :=
  {k | ∃ j, Odd j ∧ H.cut e j ≤ k ∧ k < H.cut e (j + 1)}

/-- If `S` misses some interval `[L_j, L_{j+1})` with `j ≥ i` for every `i`, then `T_S` is
π-regular. -/
theorem Hyp.piRegular_of_gap (H : Hyp T good) (e : ℕ → T) (he : Function.Surjective e)
    (S : Set ℕ) (hgap : ∀ i, ∃ j, i ≤ j ∧ ∀ k ∈ S, ¬ (H.cut e j ≤ k ∧ k < H.cut e (j + 1))) :
    (P_46 : RingProperty).left (restrictSub T S) := by
  rintro ⟨w, hw⟩
  obtain ⟨y, hyT, rfl⟩ := Subring.mem_map.mp hw
  obtain ⟨i, hi⟩ := he ⟨y, hyT⟩
  obtain ⟨j, hij, hj⟩ := hgap i
  have hcut := H.one_le_cut e j
  have hn : 0 < 2 * H.cut e j := by omega
  obtain ⟨z, hz, hzeq⟩ := H.hcrit S y hyT (2 * H.cut e j) hn fun k hk => by
    have hyi : y = (e i : ∀ k, R k) := by rw [hi]
    by_cases hkl : k < H.cut e j
    · exact H.hlarge y hyT _ k hn (by omega)
    · have hk' : H.cut e (j + 1) ≤ k := by
        by_contra hlt
        exact hj k hk ⟨by omega, by omega⟩
      rw [hyi]
      exact H.good_of_cut e (by omega) (by omega) le_rfl hk'
  refine ⟨⟨z, hz⟩, 2 * H.cut e j, hn, ?_⟩
  apply Subtype.ext
  simpa using hzeq

/-- **The diagonalization, element form.** There are `S₁, S₂` with `T_{S₁}` and `T_{S₂}`
π-regular and an element `y ∈ T` such that no positive power `n` makes both `(y|_{S₁})ⁿ` regular
in `T_{S₁}` and `(y|_{S₂})ⁿ` regular in `T_{S₂}`. -/
theorem Hyp.exists_split' (H : Hyp T good) :
    ∃ S₁ S₂ : Set ℕ, (P_46 : RingProperty).left (restrictSub T S₁) ∧
      (P_46 : RingProperty).left (restrictSub T S₂) ∧
      ∃ y ∈ T, ∀ n, 0 < n → PowRegIn (restrictSub T S₁) (restrict S₁ y) n →
        ¬ PowRegIn (restrictSub T S₂) (restrict S₂ y) n := by
  have := H.hcount
  have : Nonempty T := ⟨0⟩
  obtain ⟨e, he⟩ := exists_surjective_nat T
  refine ⟨H.oddSet e, (H.oddSet e)ᶜ, ?_, ?_, ?_⟩
  · -- `S₁` misses the even intervals
    refine H.piRegular_of_gap e he _ fun i => ⟨2 * i, by omega, fun k hk hin => ?_⟩
    obtain ⟨j', hodd, h1, h2⟩ := hk
    have := H.cut_interval_unique e hin.1 hin.2 h1 h2
    subst this
    exact Nat.not_even_iff_odd.mpr hodd (even_two_mul i)
  · -- `S₂ = S₁ᶜ` misses the odd intervals
    refine H.piRegular_of_gap e he _ fun i => ⟨2 * i + 1, by omega, fun k hk hin => ?_⟩
    exact hk ⟨2 * i + 1, odd_two_mul_add_one i, hin.1, hin.2⟩
  · obtain ⟨y, hyT, hbad⟩ := H.hbad
    refine ⟨y, hyT, fun n hn h₁ h₂ => hbad n hn ?_⟩
    by_cases hS : n ∈ H.oddSet e
    · exact H.hnec _ y hyT n hn h₁ n hS
    · exact H.hnec _ y hyT n hn h₂ n hS

/-- **The diagonalization theorem.** Under `Hyp T good` there are `S₁, S₂ ⊆ ℕ` with `T_{S₁}`
and `T_{S₂}` π-regular but `T_{S₁} × T_{S₂}` not π-regular. -/
theorem Hyp.exists_split (H : Hyp T good) :
    ∃ S₁ S₂ : Set ℕ, (P_46 : RingProperty).left (restrictSub T S₁) ∧
      (P_46 : RingProperty).left (restrictSub T S₂) ∧
      ¬ (P_46 : RingProperty).left (restrictSub T S₁ × restrictSub T S₂) := by
  obtain ⟨S₁, S₂, h₁, h₂, y, hyT, hy⟩ := H.exists_split'
  refine ⟨S₁, S₂, h₁, h₂, fun hprod => ?_⟩
  obtain ⟨x, n, hn, hx⟩ := hprod
    (⟨restrict S₁ y, Subring.mem_map.mpr ⟨y, hyT, rfl⟩⟩, ⟨restrict S₂ y, Subring.mem_map.mpr ⟨y, hyT, rfl⟩⟩)
  rw [Prod.ext_iff] at hx
  refine hy n hn ⟨x.1, x.1.property, ?_⟩ ⟨x.2, x.2.property, ?_⟩
  · simpa using congrArg Subtype.val hx.1
  · simpa using congrArg Subtype.val hx.2

end Diagonal

/-! ## Refuting `MP_5 P_46` -/

universe u

/-- The two-factor family `b ↦ ULift (T_{S b})` indexed by `ULift Bool`, used to land in the
universe of `MP_5`. -/
abbrev SplitFam {R : ℕ → Type} [∀ k, Ring (R k)] (T : Subring (∀ k, R k)) (S : Bool → Set ℕ)
    (b : ULift.{u} Bool) : Type u :=
  ULift.{u} (restrictSub T (S b.down))

/-- **`MP_5 P_46` is false, given the engine hypotheses** for a family of rings in `Type`.
The two π-regular rings are `ULift (T_{S₁})`, `ULift (T_{S₂})`, indexed by `ULift Bool`. -/
theorem not_MP_5_P_46_of_engine {R : ℕ → Type} [∀ k, Ring (R k)] {T : Subring (∀ k, R k)}
    {good : (∀ k, R k) → ℕ → ℕ → Prop} (H : Hyp T good) : ¬ MP_5.{u} P_46 := by
  obtain ⟨S₁, S₂, h₁, h₂, y, hyT, hy⟩ := H.exists_split'
  let S : Bool → Set ℕ := fun b => if b then S₁ else S₂
  intro hMP
  have hF : ∀ b, (P_46.{u} : RingProperty).left (SplitFam.{u} T S b) := by
    rintro ⟨b⟩
    refine P_46.ulift_iff.mpr ?_
    cases b
    · exact h₂
    · exact h₁
  obtain ⟨x, n, hn, hx⟩ := hMP (SplitFam.{u} T S) hF
    (fun b => ULift.up ⟨restrict (S b.down) y, Subring.mem_map.mpr ⟨y, hyT, rfl⟩⟩)
  have hb : ∀ b : Bool, PowRegIn (restrictSub T (S b)) (restrict (S b) y) n := fun b => by
    have h1 := congrFun hx (ULift.up b)
    rw [Pi.mul_apply, Pi.mul_apply, Pi.pow_apply] at h1
    have h2 := congrArg (fun w => ((ULift.down w : restrictSub T (S b)) : ∀ k : S b, R k)) h1
    simp only [ULift.mul_down, ULift.pow_down, Subring.coe_mul, SubmonoidClass.coe_pow] at h2
    exact ⟨(x (ULift.up b)).down, (x (ULift.up b)).down.property, h2⟩
  exact hy n hn (hb true) (hb false)

end PiRegularDiagonal

end DartLean
