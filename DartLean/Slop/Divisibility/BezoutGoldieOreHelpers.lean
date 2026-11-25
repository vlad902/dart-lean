module

public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.Injectivity.Essential
public import DartLean.Slop.Divisibility.LeftPIRBezout
public import DartLean.Slop.ChainConditions.GoldieBezoutSymmetry
public import DartLean.Slop.RingTheorems.T_254
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.ChainConditions.GoldieSemiprime

@[expose] public section

universe u

namespace DartLean

/-! # Right Bézout, left Goldie: cancellation modulo a nil ideal and the final Ore step

Engine for `T_101326` (right Bézout ∧ left Goldie ⟹ left Ore).  The orientation is that of the
rule: Bézout on the right (`IsBezout Rᵐᵒᵖ`), chain conditions on the left.

* `isDedekindFiniteMonoid_of_P_85_left` — finite left uniform dimension makes `R` Dedekind finite
  (the idempotents `bⁿ (1 - b a) aⁿ` span independent left ideals when `a b = 1 ≠ b a`).
* `eq_zero_of_surjOn` — a **Hopfian lemma** with no Bézout or distributivity hypothesis: if `R` has
  finite right uniform dimension and ACC on left annihilators, and left multiplication by `c` maps
  a set `M` onto itself, it is injective on `M`.  (Preimages `c xₙ₊₁ = xₙ` of a kernel element
  have descending right annihilators; after they stabilize at `N`, the right ideals
  `x_{j(N+1)+N} R` are independent.)  Consequently right
  Bézout and finite left uniform dimension give finite right uniform dimension (`T_101222`).
* `exists_mul_eq_of_mem` — for a nil two-sided ideal `P` of a right Bézout, Dedekind finite ring
  and `c` left cancellable modulo `P`, `c P = P`.  (`c R + u R = g R` with `c = g x`,
  `g = c y + u z`; then `1 - y x ∈ P`, so `x` is a unit.)
* `eq_zero_of_mul_eq_zero` — right Bézout + left Goldie: an element that is left cancellable
  modulo a nil ideal `P` is left cancellable.
* `P_94_left_of_rightOre` — the **final Ore step**: if `R` is right Bézout and right Ore with
  Dedekind finite classical right quotient ring `Q`, and every `(a, s)` has `c a = d s` with `c`
  left cancellable, then `R` is left Ore.  (Divide `c, d` by a generator of `c R + d R`; the new
  left coefficient has a left inverse in `Q`, hence is a unit there, hence regular.)
-/

namespace BezoutGoldieOre

variable {R : Type u} [Ring R]

/-! ## Dedekind finiteness -/

/-- Finite left uniform dimension makes a ring Dedekind finite. -/
theorem isDedekindFiniteMonoid_of_P_85_left (h : P_85.left R) : IsDedekindFiniteMonoid R := by
  classical
  refine ⟨fun {a b} hab => ?_⟩
  by_contra hba
  set w : R := 1 - b * a with hw
  have hwb : w * b = 0 := by
    rw [hw, sub_mul, one_mul, mul_assoc, hab, mul_one, sub_self]
  have habn : ∀ n : ℕ, a ^ n * b ^ n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc a, hab, one_mul, ih]
  have hwbk : ∀ k : ℕ, 1 ≤ k → w * b ^ k = 0 := by
    intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, pow_one, ← mul_assoc, hwb, zero_mul]
  let e : ℕ → R := fun n => b ^ n * w * a ^ n
  have hekill : ∀ j n, j < n → e j * b ^ n = 0 := by
    intro j n hjn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjn.le
    have hk : 1 ≤ k := by omega
    change b ^ j * w * a ^ j * b ^ (j + k) = 0
    rw [pow_add, ← mul_assoc, mul_assoc _ (a ^ j), habn, mul_one, mul_assoc, hwbk k hk, mul_zero]
  have heself : ∀ n, e n * b ^ n * a ^ n = e n := by
    intro n
    change b ^ n * w * a ^ n * b ^ n * a ^ n = b ^ n * w * a ^ n
    rw [mul_assoc _ (a ^ n), habn, mul_one]
  apply h
  refine ⟨fun n => Submodule.span R {e n}, fun n hn => hba ?_, ?_⟩
  · have hmem : e n ∈ Submodule.span R {e n} := Submodule.mem_span_singleton_self _
    rw [show Submodule.span R {e n} = ⊥ from hn, Submodule.mem_bot] at hmem
    have : a ^ n * e n * b ^ n = 1 - b * a := by
      change a ^ n * (b ^ n * w * a ^ n) * b ^ n = 1 - b * a
      rw [mul_assoc, mul_assoc, habn, mul_one, ← mul_assoc, habn, one_mul]
    rw [hmem, mul_zero, zero_mul] at this
    exact (sub_eq_zero.mp this.symm).symm
  · refine iSupIndep_nat_of_disjoint_sup_range _ fun n => ?_
    rw [Submodule.disjoint_def]
    intro x hx hxs
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [Finset.sup_eq_iSup, Submodule.mem_iSup_finset_iff_exists_sum] at hxs
    obtain ⟨μ, hμ⟩ := hxs
    have hzero : (∑ i ∈ Finset.range n, (μ i : R)) * b ^ n = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun i hi => ?_
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (μ i).property
      rw [← hd, smul_eq_mul, mul_assoc, hekill i n (Finset.mem_range.mp hi), mul_zero]
    rw [hμ, smul_eq_mul] at hzero
    rw [smul_eq_mul, ← heself n, ← mul_assoc, ← mul_assoc, hzero, zero_mul]

/-! ## The Hopfian lemma -/

/-- **Hopfian lemma.**  If `R` has finite right uniform dimension and ACC on left annihilators,
and left multiplication by `c` maps `M` onto `M`, then it is injective on `M`. -/
theorem eq_zero_of_surjOn (h85 : P_85.right R) (h89 : P_89.left R) {M : Set R} {c : R}
    (hon : ∀ x ∈ M, ∃ z ∈ M, c * z = x) {z : R} (hz : z ∈ M) (hcz : c * z = 0) : z = 0 := by
  classical
  by_contra hz0
  choose! g hgM hg using hon
  let x : ℕ → R := fun n => g^[n] z
  have hxM : ∀ n, x n ∈ M := by
    intro n
    induction n with
    | zero => exact hz
    | succ n ih =>
      change g^[n + 1] z ∈ M
      rw [Function.iterate_succ_apply']
      exact hgM _ ih
  have hxs : ∀ n, c * x (n + 1) = x n := by
    intro n
    change c * g^[n + 1] z = g^[n] z
    rw [Function.iterate_succ_apply']
    exact hg _ (hxM n)
  have hx0 : ∀ n, x n ≠ 0 := by
    intro n
    induction n with
    | zero => exact hz0
    | succ n ih => exact fun h => ih (by rw [← hxs n, h, mul_zero])
  have hkill : ∀ n, c ^ (n + 1) * x n = 0 := by
    intro n
    induction n with
    | zero => change c ^ 1 * z = 0; rw [pow_one]; exact hcz
    | succ n ih => rw [pow_succ, mul_assoc, hxs n, ih]
  have hkill' : ∀ e k, k + 1 ≤ e → c ^ e * x k = 0 := by
    intro e k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show k + 1 + d = d + (k + 1) by omega, pow_add, mul_assoc, hkill, mul_zero]
  have hshift : ∀ j n, c ^ j * x (n + j) = x n := by
    intro j
    induction j with
    | zero => intro n; simp
    | succ j ih =>
      intro n
      rw [pow_succ, mul_assoc, show n + (j + 1) = (n + j) + 1 by omega, hxs, ih]
  have hdown : ∀ m k a, x (m + k) * a = 0 → x m * a = 0 := by
    intro m k a
    induction k with
    | zero => exact id
    | succ k ih =>
      intro ha
      exact ih (by rw [← hxs, mul_assoc, show m + k + 1 = m + (k + 1) by omega, ha, mul_zero])
  -- the left annihilators of the right annihilators ascend, hence stabilize
  have hWF := wellFoundedGT_leftAnnihilatorPoset h89
  let f : ℕ →o LeftAnnihilatorPoset R :=
    ⟨fun n => ⟨leftAnnihilator {a : R | x n * a = 0}, {a : R | x n * a = 0}, rfl⟩, fun m n hmn => by
      refine Subtype.coe_le_coe.mp (leftAnnihilator_antitone ?_)
      intro a ha
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      exact hdown m k a ha⟩
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition f
  have hr : ∀ n, N ≤ n → ∀ a, x n * a = 0 → x N * a = 0 := by
    intro n hn a ha
    have hval := congrArg Subtype.val (hN n hn)
    have hmem : x N ∈ leftAnnihilator {a : R | x N * a = 0} := fun b hb => hb
    change x N ∈ (f N : Ideal R) at hmem
    rw [hval] at hmem
    exact hmem a ha
  let y : ℕ → R := fun j => x (j * (N + 1) + N)
  have hlow : ∀ n j, j < n → c ^ (n * (N + 1)) * y j = 0 := by
    intro n j hj
    refine hkill' _ _ ?_
    have := Nat.mul_le_mul_right (N + 1) (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at this
    omega
  have htop : ∀ n, c ^ (n * (N + 1)) * y n = x N := by
    intro n
    change c ^ (n * (N + 1)) * x (n * (N + 1) + N) = x N
    rw [Nat.add_comm (n * (N + 1)) N]
    exact hshift _ _
  apply h85
  refine ⟨fun j => Submodule.span Rᵐᵒᵖ {MulOpposite.op (y j)}, fun j hj => ?_, ?_⟩
  · have hmem : MulOpposite.op (y j) ∈ Submodule.span Rᵐᵒᵖ {MulOpposite.op (y j)} :=
      Submodule.mem_span_singleton_self _
    rw [show Submodule.span Rᵐᵒᵖ {MulOpposite.op (y j)} = ⊥ from hj, Submodule.mem_bot] at hmem
    exact hx0 _ (MulOpposite.op_injective (by simpa using hmem))
  · refine iSupIndep_nat_of_disjoint_sup_range _ fun n => ?_
    rw [Submodule.disjoint_def]
    intro w hw hws
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [Finset.sup_eq_iSup, Submodule.mem_iSup_finset_iff_exists_sum] at hws
    obtain ⟨μ, hμ⟩ := hws
    choose e he using fun j => Submodule.mem_span_singleton.mp (μ j).property
    have key : ∑ j ∈ Finset.range n, y j * (e j).unop = y n * d.unop := by
      have := congrArg MulOpposite.unop hμ
      simp only [Finset.unop_sum, ← he, smul_eq_mul, MulOpposite.unop_mul,
        MulOpposite.unop_op] at this
      exact this
    have hkey := congrArg (fun t => c ^ (n * (N + 1)) * t) key
    simp only [Finset.mul_sum, ← mul_assoc] at hkey
    rw [Finset.sum_eq_zero fun j hj => by rw [hlow n j (Finset.mem_range.mp hj), zero_mul],
      htop] at hkey
    have hyd : y n * d.unop = 0 := by
      by_contra hne
      -- `x N * d.unop = 0` but `y n * d.unop ≠ 0`; annihilators agree from index `N` on
      have h0 : x N * d.unop = 0 := hkey.symm
      have hrev : ∀ a, x N * a = 0 → y n * a = 0 := by
        intro a ha
        have hval := congrArg Subtype.val (hN (n * (N + 1) + N) (by omega))
        have hmem : x (n * (N + 1) + N) ∈ leftAnnihilator {a : R | x (n * (N + 1) + N) * a = 0} :=
          fun b hb => hb
        change x (n * (N + 1) + N) ∈ (f (n * (N + 1) + N) : Ideal R) at hmem
        rw [← hval] at hmem
        exact hmem a ha
      exact hne (hrev _ h0)
    rw [smul_eq_mul, ← MulOpposite.op_unop d, ← MulOpposite.op_mul, hyd, MulOpposite.op_zero]

/-! ## `c P = P` and left cancellation modulo a nil ideal -/

/-- **`c P = P`.**  In a right Bézout, Dedekind finite ring, let `P` be a nil two-sided ideal and
`c` left cancellable modulo `P`.  Every `u ∈ P` is `c r` with `r ∈ P`. -/
theorem exists_mul_eq_of_mem (hb : IsBezout Rᵐᵒᵖ) [IsDedekindFiniteMonoid R]
    (P : TwoSidedIdeal R) (hnil : ∀ x ∈ P, IsNilpotent x) {c : R}
    (hc : ∀ x, c * x ∈ P → x ∈ P) {u : R} (hu : u ∈ P) : ∃ r ∈ P, c * r = u := by
  obtain ⟨g, x, q, y, z, hcg, hug, hg⟩ := GoldieBezout.exists_right_gcd hb c u
  have hcy : c * y = g - u * z := by rw [hg]; abel
  have h1 : c * (1 - y * x) = u * (z * x) := by
    rw [mul_sub, mul_one, ← mul_assoc, hcy, sub_mul, ← hcg, mul_assoc]; abel
  have hP1 : 1 - y * x ∈ P := hc _ (h1 ▸ P.mul_mem_right _ _ hu)
  have hunit : IsUnit (y * x) := by
    have := (hnil _ hP1).isUnit_one_sub
    rwa [sub_sub_cancel] at this
  obtain ⟨v, hv⟩ := hunit.exists_left_inv
  have hxv : x * (v * y) = 1 := IsDedekindFiniteMonoid.mul_eq_one_symm (by rw [mul_assoc, hv])
  have hgc : g = c * (v * y) := by rw [hcg, mul_assoc, hxv, mul_one]
  refine ⟨v * y * q, hc _ ?_, ?_⟩
  · rw [← mul_assoc, ← hgc, ← hug]; exact hu
  · rw [← mul_assoc, ← hgc, hug]

/-- **Left cancellation.**  In a right Bézout, left Goldie ring, an element left cancellable modulo
a nil two-sided ideal `P` is left cancellable. -/
theorem eq_zero_of_mul_eq_zero (hb : IsBezout Rᵐᵒᵖ) (hg : P_86.left R) (P : TwoSidedIdeal R)
    (hnil : ∀ x ∈ P, IsNilpotent x) {c : R} (hc : ∀ x, c * x ∈ P → x ∈ P) {z : R}
    (hcz : c * z = 0) : z = 0 := by
  have : IsDedekindFiniteMonoid R := isDedekindFiniteMonoid_of_P_85_left hg.1
  have h85 : P_85.right R := LeftPIRBezout.P_85_right_of_isBezout_op hb hg.1
  have h89 : P_89.left R := P_89_left_of_wellFoundedGT hg.2
  have hzP : z ∈ P := hc _ (hcz ▸ P.zero_mem)
  exact eq_zero_of_surjOn (M := (P : Set R)) h85 h89
    (fun u hu => exists_mul_eq_of_mem hb P hnil hc hu) hzP hcz

/-! ## The final Ore step -/

open GoldieSemiprime OreLocalization in
/-- **The final left Ore step**, through the classical **right** quotient ring.  Let `R` be right
Bézout and right Ore, with Dedekind finite classical right quotient ring `Q = R R⁰⁻¹`.  If every
pair `(a, s)`, `s` regular, has an equation `c a = d s` with `c` left cancellable
(`c y = 0 → y = 0`), then `R` is left Ore.

Write `c R + d R = g R`, `c = g c₀`, `d = g d₀`, `g = c u + d v`.  In `Q`, `g = c w` with
`w = u + a s⁻¹ v`, so `c = c w c₀` and left cancellation (which passes to `Q`) gives `w c₀ = 1`;
Dedekind finiteness makes `c₀` a unit of `Q`, i.e. regular.  Then `g = c c₀⁻¹` is left
cancellable and `g (c₀ a - d₀ s) = 0` gives `c₀ a = d₀ s`. -/
theorem P_94_left_of_rightOre (hb : IsBezout Rᵐᵒᵖ) [OreSet (nonZeroDivisors Rᵐᵒᵖ)]
    [IsDedekindFiniteMonoid (RightQuotient R)]
    (hA : ∀ a s : R, s ∈ nonZeroDivisors R → ∃ c d : R, c * a = d * s ∧ ∀ y, c * y = 0 → y = 0) :
    P_94.left R := by
  refine ⟨T_254Aux.oreSetOfExists fun a s => ?_⟩
  obtain ⟨c, d, hcd, hc⟩ := hA a s s.property
  obtain ⟨g, c₀, d₀, u, v, hcg, hdg, hg⟩ := GoldieBezout.exists_right_gcd hb c d
  obtain ⟨σ, hσ⟩ := isUnit_κ s.property
  -- left cancellation by `κ c` in `Q`
  have hcQ : ∀ y : RightQuotient R, κ c * y = 0 → y = 0 := by
    intro y hy
    obtain ⟨r, t, ht, hyt⟩ := exists_mul_κ_eq y
    have hr : r = 0 := hc r (κ_injective (by rw [map_mul, ← hyt, ← mul_assoc, hy, zero_mul, map_zero]))
    rw [hr, map_zero] at hyt
    exact (isUnit_κ ht).mul_left_eq_zero.mp hyt
  set w : RightQuotient R := κ u + κ a * ↑σ⁻¹ * κ v with hw
  have hdκ : κ d = κ c * κ a * ↑σ⁻¹ := by
    have h1 : κ c * κ a = κ d * σ := by rw [hσ, ← map_mul, ← map_mul, hcd]
    rw [h1, mul_assoc, Units.mul_inv, mul_one]
  have hgκ : κ g = κ c * w := by
    rw [hg, map_add, map_mul, map_mul, hdκ, hw]; noncomm_ring
  have hwc : w * κ c₀ = 1 := by
    have h1 : κ c * (1 - w * κ c₀) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, ← hgκ, ← map_mul, ← hcg, sub_self]
    exact (sub_eq_zero.mp (hcQ _ h1)).symm
  have hcw : κ c₀ * w = 1 := IsDedekindFiniteMonoid.mul_eq_one_symm hwc
  have hc₀ : c₀ ∈ nonZeroDivisors R := isUnit_κ_iff.mp ⟨⟨_, _, hcw, hwc⟩, rfl⟩
  -- `g` is left cancellable
  have hgc : ∀ y, g * y = 0 → y = 0 := by
    intro y hy
    have h1 : κ c * (w * κ y) = 0 := by rw [← mul_assoc, ← hgκ, ← map_mul, hy, map_zero]
    have h2 : κ y = 0 := by rw [← one_mul (κ y), ← hcw, mul_assoc, hcQ _ h1, mul_zero]
    exact κ_injective (by rw [h2, map_zero])
  refine ⟨⟨c₀, hc₀⟩, d₀, ?_⟩
  change c₀ * a = d₀ * s
  exact sub_eq_zero.mp (hgc _ (by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← hcg, ← hdg, hcd, sub_self]))

end BezoutGoldieOre

end DartLean
