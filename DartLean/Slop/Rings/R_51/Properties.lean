module

public import DartLean.Slop.Socle.MinIdealSocle
public import DartLean.Slop.Rings.R_51.Structure
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingTheorems.T_517
public import DartLean.RingProperties.P_173.Def
public import DartLean.Slop.Radicals.RadicalShape
public import DartLean.Slop.RingTheorems.T_231
public import DartLean.Slop.RingTheorems.T_96
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.Divisibility.ChainRingBezout
public import DartLean.Slop.RingProperties.P_90.Def

@[expose] public section

/-! # `R_51`: ring-property facts

Proofs of `P_m` facts about `R_51` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **DART's `PROP_000022` (nil radical) for `RING_000051`**, the interval monoid ring
`𝔽₂[ℝ≥0]/(x^r : r ≥ 1)`.

DART's reason: *"For any given `r > 0`, when `mr > 1`, `x^{mr} = 0`.  Every proper ideal is
contained in such an ideal."*  Formalized as: every element of `R_51` is a unit or nilpotent
(`R_51_isUnit_or_isNilpotent` — an element with vanishing constant coefficient has its exponents
bounded below by some `r > 0`, so a high enough power vanishes), and a radical element is never a
unit. -/
@[dart_ring_property]
theorem P_22_R_51 : P_22 R_51 :=
  RadicalShape.P_22_of_isUnit_or_isNilpotent R_51_isUnit_or_isNilpotent

end

section

open NNReal AddMonoidAlgebra


/-! ### `RING_000051` (the interval monoid ring) is **not** self-injective (`PROP_000080`)

DART records `PROP_000080` false on both sides (via `LOG_000587`, whose remaining support was
itself derived).  This file confirms the value.

**General fact** (`solvable_of_injective`): over a commutative self-injective ring, a system of
congruences `x ≡ cᵢ (mod ann yᵢ)` that is finitely solvable is solvable.  (Define
`f : Σ R yᵢ → R`, `Σ rᵢ yᵢ ↦ Σ rᵢ cᵢ yᵢ`; finite solvability makes it well defined; Baer
extends it to multiplication by some `x`.)

**The system on `R_51`.**  Put `bₙ = (1/2)^(n+1)`, `eₙ = 1 - bₙ`, `cₙ = Σ_{j ≤ n} X^{e_j}`.
Since `e_j + bᵢ > 1` exactly when `j > i`, the system `x ≡ cₙ (mod ann X^{bₙ})` is finitely
solvable (by `c_N`, `N` the largest index), but a solution `x = π H` would have coefficient `1`
at every `eₙ` (read off the coefficient at `1 = eₙ + bₙ` of `(x - cₙ)·X^{bₙ} = 0`), so `H`
would have infinite support.  Informally: `x` would have to be the infinite sum `Σ X^{eₙ}`. -/

/-- Over a commutative self-injective ring, finitely solvable systems of congruences modulo
annihilators of elements are solvable. -/
theorem solvable_of_injective {R : Type u} [CommRing R] (hinj : Module.Injective R R)
    {ι : Type u} (y c : ι → R)
    (hfin : ∀ s : Finset ι, ∃ x : R, ∀ i ∈ s, (x - c i) * y i = 0) :
    ∃ x : R, ∀ i, (x - c i) * y i = 0 := by
  classical
  have hbaer : Module.Baer R R := Module.Baer.of_injective hinj
  set A : (ι →₀ R) →ₗ[R] R := Finsupp.linearCombination R y with hA
  set B : (ι →₀ R) →ₗ[R] R := Finsupp.linearCombination R (fun i ↦ c i * y i) with hB
  have hker : LinearMap.ker A ≤ LinearMap.ker B := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    obtain ⟨x, hx⟩ := hfin v.support
    have hcy : ∀ i ∈ v.support, c i * y i = x * y i := fun i hi ↦ by
      have := hx i hi
      rw [sub_mul, sub_eq_zero] at this
      exact this.symm
    rw [hB, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hA, Finsupp.linearCombination_apply, Finsupp.sum] at hv
    calc ∑ i ∈ v.support, v i • (c i * y i) = ∑ i ∈ v.support, x * (v i • y i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hcy i hi, smul_eq_mul, smul_eq_mul]; ring
      _ = x * ∑ i ∈ v.support, v i • y i := by rw [Finset.mul_sum]
      _ = 0 := by rw [hv, mul_zero]
  let g : LinearMap.range A →ₗ[R] R :=
    (LinearMap.ker A).liftQ B hker ∘ₗ A.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g', hg'⟩ := hbaer (LinearMap.range A) g
  refine ⟨g' 1, fun i ↦ ?_⟩
  have hmem : A (Finsupp.single i 1) ∈ LinearMap.range A := LinearMap.mem_range_self _ _
  have h1 := hg' _ hmem
  have hgv : g ⟨A (Finsupp.single i 1), hmem⟩ = B (Finsupp.single i 1) := by
    simp only [g, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  rw [hgv] at h1
  have hAy : A (Finsupp.single i 1) = y i := by simp [hA]
  have hBy : B (Finsupp.single i 1) = c i * y i := by simp [hB]
  rw [hAy, hBy] at h1
  have h2 : g' (y i) = y i * g' 1 := by
    rw [← smul_eq_mul, ← g'.map_smul, smul_eq_mul, mul_one]
  rw [sub_mul, mul_comm, ← h2, h1, sub_self]

/-! ### The non-solvable, finitely solvable system on `R_51` -/

/-- `bₙ = (1/2)^(n+1)`, strictly decreasing to `0`. -/
noncomputable def b51 (n : ℕ) : ℝ≥0 := (1 / 2) ^ (n + 1)

/-- `eₙ = 1 - bₙ`, strictly increasing to `1`. -/
noncomputable def e51 (n : ℕ) : ℝ≥0 := 1 - b51 n

theorem b51_strictAnti : StrictAnti b51 := fun m n hmn ↦ by
  unfold b51
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)

theorem b51_le_one (n : ℕ) : b51 n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem e51_add_b51 (n : ℕ) : e51 n + b51 n = 1 := tsub_add_cancel_of_le (b51_le_one n)

theorem e51_injective : Function.Injective e51 := fun m n h ↦ by
  have hb : b51 m = b51 n := by
    have hm := e51_add_b51 m
    have hn := e51_add_b51 n
    rw [h] at hm
    exact add_left_cancel (hm.trans hn.symm)
  exact b51_strictAnti.injective hb

/-- `e_j + bᵢ = 1` iff `j = i`. -/
theorem e51_add_b51_eq_one_iff {i j : ℕ} : e51 j + b51 i = 1 ↔ j = i := by
  constructor
  · intro h
    have hb : b51 i = b51 j := add_left_cancel (h.trans (e51_add_b51 j).symm)
    exact (b51_strictAnti.injective hb).symm
  · rintro rfl; exact e51_add_b51 j

/-- `e_j + bᵢ > 1` when `i < j`. -/
theorem one_lt_e51_add_b51 {i j : ℕ} (hij : i < j) : 1 < e51 j + b51 i := by
  rw [← e51_add_b51 j]
  exact add_lt_add_right (b51_strictAnti hij) _

/-- The partial sums `cₙ = Σ_{j ≤ n} X^{e_j}`. -/
noncomputable def c51 (n : ℕ) : R_51 := ∑ j ∈ Finset.range (n + 1), x51 (e51 j)

theorem c51_sub_mul_x51_eq_zero {i N : ℕ} (hiN : i ≤ N) :
    (c51 N - c51 i) * x51 (b51 i) = 0 := by
  rw [c51, c51, ← Finset.sum_range_add_sum_Ico _ (by omega : i + 1 ≤ N + 1), add_sub_cancel_left,
    Finset.sum_mul]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [x51_mul, x51_eq_zero_iff]
  exact one_lt_e51_add_b51 (by simp at hj; omega)

theorem c51_system_finitely_solvable (s : Finset ℕ) :
    ∃ x : R_51, ∀ i ∈ s, (x - c51 i) * x51 (b51 i) = 0 :=
  ⟨c51 (s.sup id), fun _ hi ↦ c51_sub_mul_x51_eq_zero (Finset.le_sup (f := id) hi)⟩

theorem c51_system_not_solvable :
    ¬ ∃ x : R_51, ∀ n, (x - c51 n) * x51 (b51 n) = 0 := by
  classical
  rintro ⟨x, hx⟩
  obtain ⟨H, rfl⟩ := π_51_surjective x
  -- each `eₙ` lies in the support of `H`
  have hsupp : ∀ n, e51 n ∈ H.coeff.support := by
    intro n
    have h := hx n
    have hlift : (π_51 H - c51 n) * x51 (b51 n) =
        π_51 (H * single (b51 n) 1 -
          ∑ j ∈ Finset.range (n + 1), single (e51 j + b51 n) (1 : ZMod 2)) := by
      rw [map_sub, map_mul, map_sum, c51, sub_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [x51_mul]; rfl
    rw [hlift, π_51, Ideal.Quotient.eq_zero_iff_mem, I_51_eq_J_51, mem_J_51] at h
    have hcoeff : (H * single (b51 n) 1 -
        ∑ j ∈ Finset.range (n + 1), single (e51 j + b51 n) (1 : ZMod 2)).coeff 1 =
        H.coeff (e51 n) - 1 := by
      rw [coeff_sub, Finsupp.sub_apply, ← e51_add_b51 n, coeff_mul_single_add, mul_one]
      congr 1
      rw [coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single n]
      · simp [coeff_single]
      · intro j _ hjn
        rw [coeff_single, Finsupp.single_apply, ite_eq_right_iff]
        intro hj
        exact absurd (e51_add_b51_eq_one_iff.mp (hj.trans (e51_add_b51 n))) hjn
      · intro hn; simp at hn
    by_contra hnot
    rw [Finsupp.notMem_support_iff] at hnot
    have h1 : (1 : ℝ≥0) ∈ (H * single (b51 n) 1 -
        ∑ j ∈ Finset.range (n + 1), single (e51 j + b51 n) (1 : ZMod 2)).coeff.support := by
      rw [Finsupp.mem_support_iff, hcoeff, hnot]
      decide
    exact lt_irrefl _ (h 1 h1)
  exact Set.infinite_of_injective_forall_mem e51_injective hsupp H.coeff.support.finite_toSet

/-! ### Not self-injective -/

@[dart_ring_property]
theorem not_P_80_left_R_51 : ¬ P_80.left R_51 := fun h ↦
  c51_system_not_solvable
    (solvable_of_injective h (fun n ↦ x51 (b51 n)) c51 c51_system_finitely_solvable)

@[dart_ring_property]
theorem not_P_80_right_R_51 : ¬ P_80.right R_51 := fun h ↦
  not_P_80_left_R_51
    ((RingProperty.left_iff_right_of_isMulCommutative CommMagma.to_isCommutative).mpr h)

end

section

/-- `RING_000051` is not finitely pseudo-Frobenius (`PROP_000079`, DART: false both sides):
it has nil radical (`P_22_R_51`) and is local, hence semiperfect (`T_96`), so FPF would make
it self-injective (`T_231`), contradicting `not_P_80_left_R_51`. -/
@[dart_ring_property]
theorem not_P_79_left_R_51 : ¬ P_79.left R_51 := fun h ↦
  not_P_80_left_R_51 (T_231 ⟨h, P_22_R_51, T_96 (R := R_51) R_51_isLocalRing⟩)

@[dart_ring_property]
theorem not_P_79_right_R_51 : ¬ P_79.right R_51 := fun h ↦
  not_P_79_left_R_51 ((RingProperty.left_iff_right_of_isMulCommutative CommMagma.to_isCommutative).mpr h)

end

section

open NNReal AddMonoidAlgebra


/-! ### `RING_000051` is **not** coherent (`PROP_000087`, recorded **false** on the left)

DART's reason: *"Let `r = 1/2`, and consider `ann(r) → R → rR`. One can see `ann(r) = ((1/2,1])`
is not finitely generated."*

That is exactly the argument below.  `R_51` is a chain ring, hence Bézout
(`isBezout_of_preValuationRing`), so a finitely generated `ann(X^{1/2})` would be **principal**,
say `(X^b · u)` with `b > 1/2`; but `X^t ∈ ann(X^{1/2})` for *every* `t > 1/2`, and
`x51_notMem_span_of_lt` says `X^t ∉ (X^b)` as soon as `t < b`.  Taking `t = 1/4 + b/2`, which lies
strictly between `1/2` and `b`, refutes principality — the annihilator is a half-open interval of
exponents with no least member.

`fg_leftAnnihilator_of_finitePresentation` then converts "`ann(X^{1/2})` is not f.g." into
"`(X^{1/2})` is a finitely generated ideal that is not finitely presented", i.e. `PROP_000087`
fails. -/

theorem x51_mem_ann_half {t : ℝ≥0} (ht : 1 / 2 < t) :
    x51 t ∈ leftAnnihilator ({x51 (1 / 2)} : Set R_51) := by
  rw [mem_leftAnnihilator_singleton, x51_mul, x51_eq_zero_iff]
  have ht' : (1 : ℝ) / 2 < (t : ℝ) := by exact_mod_cast ht
  have : (1 : ℝ) < ((t + 1 / 2 : ℝ≥0) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- **The annihilator of `X^{1/2}` is not finitely generated.** -/
theorem not_fg_ann_x51_half :
    ¬ (leftAnnihilator ({x51 (1 / 2)} : Set R_51)).FG := by
  have := preValuationRing_R_51
  have := isBezout_of_preValuationRing (R := R_51)
  intro hfg
  obtain ⟨g, hg⟩ := (IsBezout.isPrincipal_of_FG _ hfg).principal
  have hgspan : leftAnnihilator ({x51 (1 / 2)} : Set R_51) = Ideal.span {g} := hg
  -- `X¹` annihilates `X^{1/2}`, so the annihilator is nonzero and `g ≠ 0`
  have hone : x51 1 ∈ leftAnnihilator ({x51 (1 / 2)} : Set R_51) :=
    x51_mem_ann_half (by norm_num)
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [hgspan, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hone
    exact x51_one_ne_zero hone
  obtain ⟨b, u, hu, hgb⟩ := exists_x51_mul_unit hg0
  -- `g = X^b · u` annihilates `X^{1/2}`, so `b > 1/2`
  have hgann : g * x51 (1 / 2) = 0 := by
    rw [← mem_leftAnnihilator_singleton, hgspan]
    exact Ideal.subset_span rfl
  obtain ⟨U, rfl⟩ := hu
  have hb : 1 / 2 < b := by
    have hzero : x51 (b + 1 / 2) = 0 := by
      have : x51 b * x51 (1 / 2) * (U : R_51) = 0 := by
        rw [show x51 b * x51 (1 / 2) * (U : R_51) = g * x51 (1 / 2) by rw [hgb]; ring, hgann]
      have h2 : x51 b * x51 (1 / 2) = 0 := by
        have := congrArg (fun z : R_51 ↦ z * (↑U⁻¹ : R_51)) this
        simpa [mul_assoc] using this
      rwa [x51_mul] at h2
    have h1 : (1 : ℝ≥0) < b + 1 / 2 := x51_eq_zero_iff.mp hzero
    have h1' : (1 : ℝ) < (b : ℝ) + 1 / 2 := by exact_mod_cast h1
    have : (1 : ℝ) / 2 < (b : ℝ) := by linarith
    exact_mod_cast this
  have hb1 : b ≤ 1 := by
    by_contra h
    exact hg0 (by rw [hgb, x51_eq_zero_iff.mpr (not_le.mp h), zero_mul])
  -- `t = 1/4 + b/2` lies strictly between `1/2` and `b`
  set t : ℝ≥0 := 1 / 4 + b / 2 with hts
  have hbR : (1 : ℝ) / 2 < (b : ℝ) := by exact_mod_cast hb
  have hb1R : (b : ℝ) ≤ 1 := by exact_mod_cast hb1
  have htR : (t : ℝ) = 1 / 4 + (b : ℝ) / 2 := by rw [hts]; push_cast; ring
  have ht_half : 1 / 2 < t := by
    have : (1 : ℝ) / 2 < (t : ℝ) := by rw [htR]; linarith
    exact_mod_cast this
  have ht_b : t < b := by
    have : (t : ℝ) < (b : ℝ) := by rw [htR]; linarith
    exact_mod_cast this
  have ht_1 : t ≤ 1 := by
    have : (t : ℝ) ≤ 1 := by rw [htR]; linarith
    exact_mod_cast this
  -- but `X^t` is in the annihilator, hence in `(g) ⊆ (X^b)`
  have hmem : x51 t ∈ Ideal.span ({x51 b} : Set R_51) := by
    have h1 : x51 t ∈ Ideal.span ({g} : Set R_51) := by
      rw [← hgspan]; exact x51_mem_ann_half ht_half
    refine (Ideal.span_le.mpr ?_) h1
    rintro y rfl
    rw [hgb]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  exact x51_notMem_span_of_lt ht_b ht_1 hmem

/-- **`RING_000051` is not coherent.** -/
@[dart_ring_property]
theorem not_P_87_left_R_51 : ¬ P_87.left R_51 :=
  not_P_87_of_not_fg_leftAnnihilator not_fg_ann_x51_half

end

section

open NNReal


/-! ### `RING_000051` fails DCC on annihilators (`PROP_000090`, recorded **false** on the right)

DART's reason: *"A non-Artinian dual ring such as this one necessarily fails DCC on
annihilators."*  No dual-ring theory is needed: the annihilators of the monomials `X^s` with
`s ↘ 1/2` form an explicit strictly descending chain.

`ann(X^s) = (X^t : t + s > 1)`, so as `s` decreases the annihilator shrinks.  Take
`sₙ = 1/2 + 1/(n+2)`, decreasing.  The witness separating `ann(X^{sₙ})` from `ann(X^{s_{n+1}})`
is `X^{wₙ}` with `wₙ = (n+1)/(2(n+3)) = 1/2 - 1/(n+3)`: one checks `wₙ + sₙ > 1` (so it *is* an
annihilator at stage `n`) while `wₙ + s_{n+1} = 1` exactly, and `X¹ ≠ 0` in `R_51`, so it is
*not* one at stage `n+1`.

Since `R_51` is commutative, refuting `P_90` on the left refutes DART's right-handed statement
too (`RingProperty.left_iff_right_of_isMulCommutative`). -/

/-- The decreasing exponents `sₙ = 1/2 + 1/(n+2) ↘ 1/2`. -/
noncomputable def annExp51 (n : ℕ) : ℝ≥0 := 1 / 2 + 1 / (n + 2)

/-- The separating exponents `wₙ = (n+1)/(2(n+3)) = 1/2 - 1/(n+3) ↗ 1/2`. -/
noncomputable def witExp51 (n : ℕ) : ℝ≥0 := (n + 1) / (2 * (n + 3))

theorem coe_annExp51 (n : ℕ) : ((annExp51 n : ℝ≥0) : ℝ) = 1 / 2 + 1 / (n + 2) := by
  rw [annExp51]; push_cast; ring

theorem coe_witExp51 (n : ℕ) : ((witExp51 n : ℝ≥0) : ℝ) = (n + 1) / (2 * (n + 3)) := by
  rw [witExp51]; push_cast; ring

theorem annExp51_antitone (n : ℕ) : annExp51 (n + 1) ≤ annExp51 n := by
  have h : ((annExp51 (n + 1) : ℝ≥0) : ℝ) ≤ ((annExp51 n : ℝ≥0) : ℝ) := by
    rw [coe_annExp51, coe_annExp51]
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h3 : (n : ℝ) + 2 < (n : ℝ) + 1 + 2 := by linarith
    have := one_div_lt_one_div_of_lt h2 h3
    push_cast
    linarith
  exact_mod_cast h

theorem witExp51_add_annExp51 (n : ℕ) : 1 < witExp51 n + annExp51 n := by
  have h : (1 : ℝ) < ((witExp51 n + annExp51 n : ℝ≥0) : ℝ) := by
    push_cast [coe_annExp51, coe_witExp51]
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hlt := one_div_lt_one_div_of_lt h2 (by linarith : (n : ℝ) + 2 < (n : ℝ) + 3)
    have heq : ((n : ℝ) + 1) / (2 * ((n : ℝ) + 3)) = 1 / 2 - 1 / ((n : ℝ) + 3) := by
      field_simp
      ring
    rw [heq]
    linarith
  exact_mod_cast h

theorem witExp51_add_annExp51_succ (n : ℕ) : witExp51 n + annExp51 (n + 1) = 1 := by
  have h : ((witExp51 n + annExp51 (n + 1) : ℝ≥0) : ℝ) = 1 := by
    push_cast [coe_annExp51, coe_witExp51]
    have h3 : ((n : ℝ) + 3) ≠ 0 := by positivity
    field_simp
    ring
  exact_mod_cast h

/-- The descending chain of annihilators `ann(X^{sₙ})`. -/
def annChain51 (n : ℕ) : Set R_51 :=
  {a : R_51 | ∀ x ∈ ({x51 (annExp51 n)} : Set R_51), a * x = 0}

theorem mem_annChain51 {n : ℕ} {a : R_51} :
    a ∈ annChain51 n ↔ a * x51 (annExp51 n) = 0 := by
  constructor
  · intro h; exact h _ rfl
  · rintro h x rfl; exact h

theorem annChain51_antitone (n : ℕ) : annChain51 (n + 1) ⊆ annChain51 n := by
  intro a ha
  rw [mem_annChain51] at ha ⊢
  obtain ⟨d, hd⟩ := NNReal_exists_add _ _ (annExp51_antitone n)
  rw [← hd, ← x51_mul, ← mul_assoc, ha, zero_mul]

/-- **`RING_000051` fails the descending chain condition on annihilators.** -/
@[dart_ring_property]
theorem not_P_90_left_R_51 : ¬ P_90.left R_51 := by
  intro h
  obtain ⟨n, hn⟩ := h annChain51 (fun n ↦ ⟨{x51 (annExp51 n)}, rfl⟩) annChain51_antitone
  have hmem : x51 (witExp51 n) ∈ annChain51 n := by
    rw [mem_annChain51, x51_mul, x51_eq_zero_iff]
    exact witExp51_add_annExp51 n
  have := hn hmem
  rw [mem_annChain51, x51_mul, witExp51_add_annExp51_succ] at this
  exact x51_one_ne_zero this

/-- DART records `PROP_000090` **false on the right** for this ring; `R_51` is commutative, so
the left refutation transports. -/
@[dart_ring_property]
theorem not_P_90_right_R_51 : ¬ P_90.right R_51 := fun h ↦
  not_P_90_left_R_51 ((RingProperty.left_iff_right_of_isMulCommutative
    (CommMagma.to_isCommutative (G := R_51))).mpr h)

end

section

/-! ### `RING_000051` has an essential socle (`PROP_000101`, recorded **true** on the left)

DART's reason: *"the ring is valuation (uniserial) with a nonzero socle, so it's automatically
essential."*  Here the socle is not merely nonzero but the *minimum* nonzero ideal `(X¹)`, so it
is contained in — a fortiori meets — every nonzero ideal. -/

@[dart_ring_property]
theorem P_101_left_R_51 : P_101.left R_51 :=
  P_101_of_isLeast _ span_x51_one_ne_bot span_x51_one_isLeast

end

section

/-- DART records `PROP_000149` (countable) as **false** for `RING_000051`: the monomials `X^t`
for `t ∈ [0,1]` are pairwise distinct, so `𝔠 ≤ #R_51`. -/
@[dart_ring_property]
theorem not_P_149_R_51 : ¬ P_149 R_51 := R_51_uncountable

end

section

/-- `RING_000051` is not FGC (`PROP_000168`, DART: false): FGC implies FPF (`T_517`),
refuted by `not_P_79_left_R_51`. -/
@[dart_ring_property]
theorem not_P_168_R_51 : ¬ P_168 R_51 := fun h ↦ not_P_79_left_R_51 (T_517 h).1

end

section

/-- `R_51` is a valuation ring (`PROP_000173` — a commutative ring with linearly ordered
ideals, not necessarily a domain).

DART records `PROP_000173` true on both sides for `RING_000051`, deduced from commutativity plus
`PROP_000076`; this is `preValuationRing_R_51` together with the `CommRing` instance. -/
@[dart_ring_property]
theorem P_173_R_51 : P_173 R_51 :=
  ⟨CommMagma.to_isCommutative, preValuationRing_R_51⟩

end

end DartLean
