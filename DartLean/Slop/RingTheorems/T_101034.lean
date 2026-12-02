module

public import DartLean.Slop.Duo.DuoTNilpotent
public import DartLean.Slop.RingTheorems.T_100470
public import DartLean.Slop.RingTheorems.T_111
public import Mathlib.Algebra.Order.Ring.Star

@[expose] public section

universe u

namespace DartLean

/-! # `T_101034` — duo (left) ∧ max ring (right) ⟹ max ring (left) ∧ strongly π-regular

Own argument;
one step is Dischinger's theorem (F. Dischinger, *Sur les anneaux fortement π-réguliers*,
C. R. Acad. Sci. Paris Sér. A **283** (1976), 571–573), already formalized as `P_45.symmetric`.

**Lemma LN** (`NormalMaxPow.exists_pow_eq_pow_succ_mul`, stated for left modules).  Let `S` be a
left max ring and `x ∈ S` with `S x ⊆ x S`.  Then `xᵐ ∈ xᵐ⁺¹ S` for some `m`.  Each `xⁿ⁺¹ S` is a
two-sided ideal, and the direct limit `T` of `S ⧸ x S → S ⧸ x² S → ⋯` (maps `[r] ↦ [r x]`) has no
maximal submodule: if `N` is one and `gₙ = [1]ₙ ∉ N`, then `N + S gₙ = T` and
`xⁿ⁺¹ S gₙ = 0`, so `xⁿ⁺¹ T ⊆ N`; but `T = xⁿ⁺¹ T` (as `gₖ = x gₖ₊₁` and `S x ⊆ x S`), so
`N = T`.  Hence `T = 0`, so `[1]₀` dies at some stage: `xʲ ∈ xʲ⁺¹ S`.

**Proof of the rule.**  Left duo gives `a R ⊆ R a` for every `a`; in `Rᵐᵒᵖ`, which is left max,
this is `S x ⊆ x S`, so Lemma LN gives `aᵐ ∈ R aᵐ⁺¹`: `R` is left strongly π-regular, hence
strongly π-regular (Dischinger).  Left duo ⟹ left quasi-duo (`T_111`), so `R ⧸ J` is reduced and
`R` is top regular (`AbelianQDStronglyPiRegular.P_31_of_P_96_left_of_P_45`).  Right max gives a
right T-nilpotent radical (`T_388`, `LOG_388`), **radical_tNilpotent_left_of_left_duo** makes it left T-nilpotent, and **T_100303**
(Yu, left quasi-duo ∧ top regular ∧ left T-nilpotent ⟹ left max) gives left max. -/

namespace NormalMaxPow

open MulOpposite

variable {S : Type u} [Ring S] (x : S)

theorem exists_pow_mul_eq (hx : ∀ s : S, ∃ t, s * x = x * t) (n : ℕ) (s : S) :
    ∃ t, s * x ^ n = x ^ n * t := by
  induction n generalizing s with
  | zero => exact ⟨s, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih s
    obtain ⟨t', ht'⟩ := hx t
    exact ⟨t', by rw [pow_succ, ← mul_assoc, ht, mul_assoc, ht', ← mul_assoc]⟩

variable (hx : ∀ s : S, ∃ t, s * x = x * t)

/-- The left ideal `xⁿ⁺¹ S` (a left ideal since `S x ⊆ x S`). -/
def K (n : ℕ) : Ideal S where
  carrier := {r | ∃ t, r = x ^ (n + 1) * t}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨t, rfl⟩ ⟨t', rfl⟩
    exact ⟨t + t', by rw [mul_add]⟩
  smul_mem' := by
    rintro s _ ⟨t, rfl⟩
    obtain ⟨t', ht'⟩ := exists_pow_mul_eq x hx (n + 1) s
    exact ⟨t' * t, by rw [smul_eq_mul, ← mul_assoc, ht', mul_assoc]⟩

theorem mem_K {n : ℕ} {r : S} : r ∈ K x hx n ↔ ∃ t, r = x ^ (n + 1) * t := Iff.rfl

/-- The `n`-th term `S ⧸ xⁿ⁺¹ S` of the direct system. -/
abbrev G (n : ℕ) : Type u := S ⧸ K x hx n

/-- The transition maps `[r] ↦ [r xʲ⁻ⁱ]`. -/
noncomputable def trans (i j : ℕ) (h : i ≤ j) : G x hx i →ₗ[S] G x hx j :=
  Submodule.mapQ _ _ (LinearMap.toSpanSingleton S S (x ^ (j - i))) (by
    rintro _ ⟨t, rfl⟩
    obtain ⟨t', ht'⟩ := exists_pow_mul_eq x hx (j - i) t
    refine ⟨t', ?_⟩
    change x ^ (i + 1) * t * x ^ (j - i) = x ^ (j + 1) * t'
    rw [mul_assoc, ht', ← mul_assoc, ← pow_add]
    congr 2
    omega)

theorem trans_mk (i j : ℕ) (h : i ≤ j) (r : S) :
    trans x hx i j h (Submodule.Quotient.mk r) = Submodule.Quotient.mk (r * x ^ (j - i)) := rfl

instance : DirectedSystem (G x hx) (fun i j h => trans x hx i j h) where
  map_self i y := by
    induction y using Submodule.Quotient.induction_on
    simp [trans_mk]
  map_map k j i hij hjk y := by
    induction y using Submodule.Quotient.induction_on
    simp only [trans_mk, mul_assoc, ← pow_add]
    congr 3
    omega

/-- The direct limit `T = lim S ⧸ xⁿ⁺¹ S`. -/
abbrev T : Type u := Module.DirectLimit (G x hx) (fun i j h => trans x hx i j h)

/-- `g n` = image of `[1] ∈ S ⧸ xⁿ⁺¹ S`. -/
noncomputable def g (n : ℕ) : T x hx :=
  Module.DirectLimit.of S ℕ (G x hx) _ n (Submodule.Quotient.mk 1)

theorem x_smul_g_succ (n : ℕ) : x • g x hx (n + 1) = g x hx n := by
  rw [g, g, ← Module.DirectLimit.of_f (hij := Nat.le_succ n), ← map_smul, trans_mk]
  congr 1
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  simp

theorem of_mk_eq (n : ℕ) (r : S) :
    Module.DirectLimit.of S ℕ (G x hx) _ n (Submodule.Quotient.mk r) = r • g x hx n := by
  rw [g, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

theorem pow_smul_g (n k : ℕ) : x ^ k • g x hx (n + k) = g x hx n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, show n + (k + 1) = (n + 1) + k by omega, ih, x_smul_g_succ]

theorem pow_mul_smul_g (n : ℕ) (s : S) : (x ^ (n + 1) * s) • g x hx n = 0 := by
  rw [← of_mk_eq, (Submodule.Quotient.mk_eq_zero _).mpr ((mem_K x hx).mpr ⟨s, rfl⟩), map_zero]

/-- Every element of `T` is divisible by every power of `x`. -/
theorem exists_eq_pow_smul (z : T x hx) (k : ℕ) : ∃ w, z = x ^ k • w := by
  induction z using Module.DirectLimit.induction_on with
  | ih n y =>
    induction y using Submodule.Quotient.induction_on with
    | H r =>
      obtain ⟨t, ht⟩ := exists_pow_mul_eq x hx k r
      refine ⟨t • g x hx (n + k), ?_⟩
      rw [of_mk_eq, ← pow_smul_g x hx n k, smul_smul, smul_smul, ht]

/-- `T` has no maximal submodule. -/
theorem not_isCoatom (N : Submodule S (T x hx)) : ¬ IsCoatom N := by
  intro hN
  obtain ⟨n, hn⟩ : ∃ n, g x hx n ∉ N := by
    by_contra! hall
    apply hN.1
    rw [eq_top_iff]
    intro z _
    induction z using Module.DirectLimit.induction_on with
    | ih n y =>
      induction y using Submodule.Quotient.induction_on with
      | H r => rw [of_mk_eq]; exact N.smul_mem r (hall n)
  have hsup : N ⊔ Submodule.span S {g x hx n} = ⊤ :=
    hN.2 _ (lt_of_le_of_ne le_sup_left fun h =>
      hn (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  have hkill : ∀ z : T x hx, x ^ (n + 1) • z ∈ N := by
    intro z
    have hz : z ∈ N ⊔ Submodule.span S {g x hx n} := hsup ▸ Submodule.mem_top
    obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [smul_add, smul_smul, pow_mul_smul_g, add_zero]
    exact N.smul_mem _ hm
  obtain ⟨w, hw⟩ := exists_eq_pow_smul x hx (g x hx n) (n + 1)
  exact hn (hw ▸ hkill w)

/-- **Left-module form.**  In a left max ring, if `S x ⊆ x S` then `xᵐ ∈ xᵐ⁺¹ S` for
some `m > 0`. -/
theorem exists_pow_eq_pow_succ_mul (hx : ∀ s : S, ∃ t, s * x = x * t) (hmax : P_148.left S) :
    ∃ (m : ℕ) (y : S), 0 < m ∧ x ^ m = x ^ (m + 1) * y := by
  have hsub : Subsingleton (T x hx) := by
    by_contra hnt
    rw [not_subsingleton_iff_nontrivial] at hnt
    obtain ⟨N, hN⟩ := hmax (T x hx) hnt
    exact not_isCoatom x hx N hN
  have h0 : g x hx 0 = 0 := Subsingleton.elim _ _
  obtain ⟨j, _, hj⟩ := Module.DirectLimit.of.zero_exact h0
  rw [trans_mk, Submodule.Quotient.mk_eq_zero, one_mul, Nat.sub_zero] at hj
  obtain ⟨t, ht⟩ := hj
  obtain ⟨t', ht'⟩ := hx t
  refine ⟨j + 1, t', Nat.succ_pos j, ?_⟩
  rw [pow_succ, ht, mul_assoc, ht', ← mul_assoc, ← pow_succ]

end NormalMaxPow

variable {R : Type u} [Ring R]

open MulOpposite in
/-- Left duo ∧ right max ⟹ strongly π-regular (`NormalMaxPow.exists_pow_eq_pow_succ_mul` in
`Rᵐᵒᵖ`, then Dischinger). -/
theorem P_45_of_P_84_left_of_P_148_right (hduo : P_84.left R) (hmax : P_148.right R) : P_45 R := by
  refine (SymmetricRingProperty.symmetric_iff' R P_45).mpr fun x => ?_
  refine NormalMaxPow.exists_pow_eq_pow_succ_mul x (fun s => ?_) hmax
  obtain ⟨z, hz⟩ := DartLean.DuoIN.duoL hduo (unop x) (unop s)
  exact ⟨op z, by rw [← op_unop s, ← op_unop x, ← op_mul, ← op_mul, hz]⟩

/-- **T_101034**: *left duo ∧ right max ring ⟹ left max ring ∧ strongly π-regular*. -/
@[dart_ring_theorem]
theorem T_101034 : P_84.left R ∧ P_148.right R → P_148.left R ∧ P_45 R := by
  rintro ⟨hduo, hmax⟩
  have h45 := P_45_of_P_84_left_of_P_148_right hduo hmax
  have hqd : P_96.left R := T_111 hduo
  have htop : P_31 R := AbelianQDStronglyPiRegular.P_31_of_P_96_left_of_P_45 hqd h45
  have h97l : P_97.left R := radical_tNilpotent_left_of_left_duo ⟨hduo, htop, T_388 hmax⟩
  exact ⟨YuQD.P_148_left_of_P_96_left_of_P_31 hqd htop h97l, h45⟩

/-- Mirror of **T_101034**: *right duo ∧ left max ring ⟹ right max ring ∧ strongly π-regular*. -/
theorem T_101034_mirror : P_84.right R ∧ P_148.left R → P_148.right R ∧ P_45 R := by
  rintro ⟨hduo, hmax⟩
  obtain ⟨h148, h45⟩ := T_101034 (R := Rᵐᵒᵖ) ⟨hduo, (RingProperty.left_iff_right_op R).mp hmax⟩
  exact ⟨h148, (SymmetricRingProperty.symmetric_iff' R P_45).mpr h45⟩

end DartLean
