module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace DartLean

open AddMonoidAlgebra

/-! # An Artin–Schreier descent in `F₂[t^ℤ]` and `F₂[t^ℚ]`

The equation `z² + z = t^{-N} + ρ` (`ρ` with nonnegative exponents, `N ≥ 1`) has no solution
`z = A / B` in the fraction field of `F₂[t^ℤ]`: comparing lowest exponents, `N` must be even,
`N = 2m`, and then `z + t^{-m}` solves the same equation with `N` replaced by `m`.  Stated
without fractions: `B² = t^N (A² + AB + CB²)` is impossible for `B ≠ 0`
(`R_124.no_solution_int`).  Over `F₂[t^ℚ]` with `N = 1` (`R_124.no_solution_rat`) one first
rescales the finitely many exponents to a lattice `(1/D)ℤ`.

Lowest exponents are tracked by the predicates `R_124.LB` (lower bound) and `R_124.HasOrd`
(exact lowest exponent). -/

namespace R_124

/-- `F₂[t^ℤ]`. -/
abbrev LZ := AddMonoidAlgebra (ZMod 2) ℤ

/-- `n` is a lower bound for the exponents of `f`. -/
def LB (f : LZ) (n : ℤ) : Prop := ∀ k ∈ f.coeff.support, n ≤ k

/-- `n` is the lowest exponent of `f`. -/
def HasOrd (f : LZ) (n : ℤ) : Prop := n ∈ f.coeff.support ∧ LB f n

variable {f g : LZ}

theorem LB.mono {n m : ℤ} (h : LB f n) (hm : m ≤ n) : LB f m := fun k hk => hm.trans (h k hk)

theorem LB_zero (n : ℤ) : LB 0 n := by simp [LB]

theorem LB_add {n : ℤ} (hf : LB f n) (hg : LB g n) : LB (f + g) n := by
  classical
  intro k hk
  rw [coeff_add] at hk
  rcases Finset.mem_union.mp (Finsupp.support_add hk) with h | h
  exacts [hf k h, hg k h]

theorem LB_mul {a b : ℤ} (hf : LB f a) (hg : LB g b) : LB (f * g) (a + b) := by
  classical
  intro k hk
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset f g hk)
  exact add_le_add (hf x hx) (hg y hy)

theorem HasOrd_mul {a b : ℤ} (hf : HasOrd f a) (hg : HasOrd g b) : HasOrd (f * g) (a + b) := by
  refine ⟨?_, LB_mul hf.2 hg.2⟩
  have hu : UniqueAdd f.coeff.support g.coeff.support a b := by
    intro x y hx hy hxy
    have := hf.2 x hx
    have := hg.2 y hy
    constructor <;> omega
  rw [Finsupp.mem_support_iff, coeff_mul_add_of_uniqueAdd hu]
  exact mul_ne_zero (Finsupp.mem_support_iff.mp hf.1) (Finsupp.mem_support_iff.mp hg.1)

theorem HasOrd_add_left {a : ℤ} (hf : HasOrd f a) (hg : LB g (a + 1)) : HasOrd (f + g) a := by
  refine ⟨?_, LB_add hf.2 (hg.mono (by omega))⟩
  have hga : g.coeff a = 0 := by
    by_contra h
    have := hg a (Finsupp.mem_support_iff.mpr h)
    omega
  rw [Finsupp.mem_support_iff, coeff_add, Finsupp.add_apply, hga, add_zero]
  exact Finsupp.mem_support_iff.mp hf.1

theorem exists_hasOrd (hf : f ≠ 0) : ∃ a, HasOrd f a := by
  have hne : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    exact hf (coeff_injective (by simpa using h))
  exact ⟨f.coeff.support.min' hne, Finset.min'_mem _ _, fun k hk => Finset.min'_le _ _ hk⟩

theorem HasOrd.unique {a b : ℤ} (ha : HasOrd f a) (hb : HasOrd f b) : a = b :=
  le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)

theorem HasOrd.ne_zero {a : ℤ} (ha : HasOrd f a) : f ≠ 0 := by
  rintro rfl
  exact absurd ha.1 (by simp)

/-- `t = t¹`. -/
noncomputable def tt : LZ := single 1 1

theorem tt_pow (n : ℕ) : tt ^ n = single (n : ℤ) 1 := by
  rw [tt, single_pow, one_pow, nsmul_one]

theorem hasOrd_tt_pow (n : ℕ) : HasOrd (tt ^ n) n := by
  rw [tt_pow]
  refine ⟨by simp, fun k hk => ?_⟩
  rw [coeff_single, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hk
  exact hk.ge

theorem two_eq_zero_LZ : (2 : LZ) = 0 := by
  change ((2 : ℕ) : LZ) = 0
  rw [AddMonoidAlgebra.natCast_def, show ((2 : ℕ) : ZMod 2) = 0 from rfl, single_zero]

theorem HasOrd_sq {a : ℤ} (hf : HasOrd f a) : HasOrd (f ^ 2) (2 * a) := by
  rw [pow_two, two_mul]; exact HasOrd_mul hf hf

/-- **Artin–Schreier descent over `F₂[t^ℤ]`.** -/
theorem no_solution_int (N : ℕ) (hN : 1 ≤ N) (A B C : LZ) (hB : B ≠ 0) (hC : LB C 0) :
    B ^ 2 ≠ tt ^ N * (A ^ 2 + A * B + C * B ^ 2) := by
  induction N using Nat.strong_induction_on generalizing A B with
  | _ N ih =>
  intro h
  set E := A ^ 2 + A * B + C * B ^ 2 with hEdef
  have hE : E ≠ 0 := by
    rintro hE0
    rw [hE0, mul_zero] at h
    exact hB (pow_eq_zero_iff two_ne_zero |>.mp h)
  obtain ⟨b, hb⟩ := exists_hasOrd hB
  obtain ⟨e, he⟩ := exists_hasOrd hE
  have hB2 := HasOrd_sq hb
  have hbe : 2 * b = N + e := (h ▸ hB2).unique (HasOrd_mul (hasOrd_tt_pow N) he)
  have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
  have hCB : LB (C * B ^ 2) (2 * b) := by
    simpa using LB_mul hC hB2.2
  by_cases hA : A = 0
  · have hE' : E = C * B ^ 2 := by rw [hEdef, hA]; ring
    have := (hE' ▸ hCB) e he.1
    omega
  obtain ⟨a, ha⟩ := exists_hasOrd hA
  have hA2 := HasOrd_sq ha
  have hAB : LB (A * B) (a + b) := LB_mul ha.2 hb.2
  by_cases hab : b ≤ a
  · have hle : LB E (2 * b) :=
      LB_add (LB_add (hA2.2.mono (by omega)) (hAB.mono (by omega))) hCB
    have := hle e he.1
    omega
  push Not at hab
  have hE2 : HasOrd E (2 * a) := by
    rw [hEdef, add_assoc]
    exact HasOrd_add_left hA2 (LB_add (hAB.mono (by omega)) (hCB.mono (by omega)))
  have hea := he.unique hE2
  -- `N = 2m`
  set m : ℕ := (b - a).toNat with hm
  have hmα : (m : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
  have hNm' : N = m + m := by omega
  have hm1 : 1 ≤ m := by omega
  have hmN : m < N := by omega
  refine ih m hmN hm1 (tt ^ m * A + B) (tt ^ m * B) (mul_ne_zero (hasOrd_tt_pow m).ne_zero hB) ?_
  rw [hNm', pow_add] at h
  linear_combination (tt ^ m) * h - (tt ^ m * B ^ 2 + tt ^ m * tt ^ m * A * B) * two_eq_zero_LZ

/-- `F₂[t^ℚ]`. -/
abbrev LQ := AddMonoidAlgebra (ZMod 2) ℚ

/-- The rescaling `k ↦ k / D`, `ℤ → ℚ`. -/
def scaleHom (D : ℕ) : ℤ →+ ℚ where
  toFun k := (k : ℚ) / D
  map_zero' := by simp
  map_add' a b := by push_cast; ring

theorem scaleHom_injective {D : ℕ} (hD : D ≠ 0) : Function.Injective (scaleHom D) := by
  intro a b h
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  simp only [scaleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  exact_mod_cast (div_left_inj₀ hD').mp h

/-- **Artin–Schreier descent over `F₂[t^ℚ]`, `N = 1`.** -/
theorem no_solution_rat (A B C : LQ) (hB : B ≠ 0) (hC : ∀ q ∈ C.coeff.support, 0 ≤ q) :
    B ^ 2 ≠ single 1 1 * (A ^ 2 + A * B + C * B ^ 2) := by
  classical
  intro h
  set S := A.coeff.support ∪ B.coeff.support ∪ C.coeff.support
  set D : ℕ := ∏ q ∈ S, q.den
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => q.den_ne_zero
  have hinj := scaleHom_injective hD
  have hrange : ∀ q ∈ S, q ∈ Set.range (scaleHom D) := by
    intro q hq
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (D : ℚ) * q = z := by
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun q : ℚ => q.den) hq
      have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
      have key : (q.num : ℚ) = q * (q.den : ℚ) := (div_eq_iff hd).mp (Rat.num_div_den q)
      refine ⟨c * q.num, ?_⟩
      rw [show (D : ℚ) = ((q.den * c : ℕ) : ℚ) from congrArg (fun n : ℕ => (n : ℚ)) hc]
      push_cast
      linear_combination (-(c : ℚ)) * key
    refine ⟨z, ?_⟩
    have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
    simp only [scaleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← hz]
    exact mul_div_cancel_left₀ q hD'
  let ι : LZ →+* LQ := AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (scaleHom D)
  have hι : Function.Injective ι := AddMonoidAlgebra.mapDomain_injective hinj
  have hpre : ∀ X : LQ, X.coeff.support ⊆ S → ∃ X' : LZ, ι X' = X := fun X hX =>
    ⟨comapDomain (scaleHom D) hinj X,
      mapDomain_comapDomain (fun q hq => hrange q (hX hq)) hinj⟩
  obtain ⟨A', hA'⟩ := hpre A (fun q hq => by simp [S, hq])
  obtain ⟨B', hB'⟩ := hpre B (fun q hq => by simp [S, hq])
  have hCS : C.coeff.support ⊆ S := fun q hq => by simp [S, hq]
  set C' : LZ := comapDomain (scaleHom D) hinj C
  have hC' : ι C' = C := mapDomain_comapDomain (fun q hq => hrange q (hCS hq)) hinj
  have hB'0 : B' ≠ 0 := by rintro rfl; exact hB (by rw [← hB', map_zero])
  have hC'nn : LB C' 0 := by
    intro k hk
    have hk' : C.coeff (scaleHom D k) ≠ 0 := by
      simpa [C', coeff_comapDomain, Finsupp.comapDomain_apply] using hk
    have := hC _ (Finsupp.mem_support_iff.mpr hk')
    simp only [scaleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    have hDpos : (0 : ℚ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
    have : (0 : ℚ) ≤ k := by
      have := mul_nonneg this hDpos.le
      rwa [div_mul_cancel₀ _ hDpos.ne'] at this
    exact_mod_cast this
  have htt : ι (tt ^ D) = single 1 1 := by
    rw [tt_pow]
    change mapDomain (scaleHom D) (single (D : ℤ) (1 : ZMod 2)) = _
    rw [mapDomain_single]
    congr 1
    have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
    simp [scaleHom, hD']
  refine no_solution_int D (Nat.one_le_iff_ne_zero.mpr hD) A' B' C' hB'0 hC'nn (hι ?_)
  rw [map_mul, htt]
  simp only [map_add, map_mul, map_pow, hA', hB', hC']
  exact h

end R_124

end DartLean
