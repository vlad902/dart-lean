module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.Rings.R_165.Properties
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_74.Def
public import DartLean.Slop.Rings.R_166.Grading
public import DartLean.Slop.FreeAlgebra.FreeAlgebraNoetherianCoherent
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.RingProperties.P_10.Def

@[expose] public section

/-! # `R_166`: ring-property facts

Proofs of `P_m` facts about `R_166` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

open Polynomial

/-! ### `RING_000166` (`ℤ⟨x₀, x₁, x₂, …⟩`) does not have stable range 1

DART's witness, verbatim: "use `x = 1 + x₁`, `a = 1 - x₁`, `b = x₁²`".  Send `x₁ ↦ X` and every
other generator to `0`, giving `ℤ⟨x₀, x₁, …⟩ ↠ ℤ[X]`; the image `1 - X + s X²` has degree-`1`
coefficient `-1 ≠ 0`, so it is not a constant, hence not a unit of `ℤ[X]`. -/

end

section

/-- **`RING_000166` (`ℤ⟨x₀, x₁, …⟩`) is stably finite** (`PROP_000042`): it is connected-graded by
word length over the commutative (hence stably finite) base `ℤ`
(`R_165.FreeAlgebraGrading.coaction`, `Coaction.isStablyFiniteRing`). -/
@[dart_ring_property]
theorem P_42_R_166 : P_42 R_166 := by
  dsimp [P_42, R_166]
  exact (R_165.FreeAlgebraGrading.coaction ℤ ℕ).isStablyFiniteRing

end

section

/-- `R_166 → ℤ` sending the generators `x 0, …, x n` to `0` and all later generators to `1`. -/
private noncomputable def R_166_cut (n : ℕ) : R_166 →+* ℤ :=
  (FreeAlgebra.lift ℤ fun i : ℕ => if i ≤ n then (0 : ℤ) else 1).toRingHom

private theorem R_166_cut_ι (n i : ℕ) :
    R_166_cut n (FreeAlgebra.ι ℤ i) = if i ≤ n then 0 else 1 := by
  change (FreeAlgebra.lift ℤ fun i : ℕ => if i ≤ n then (0 : ℤ) else 1) (FreeAlgebra.ι ℤ i) = _
  simp

end

section

@[dart_ring_property]
theorem P_149_R_166 : P_149 R_166 := by
  dsimp [P_149, R_166]
  have h1 : Countable (FreeMonoid ℕ) := Function.Injective.countable (f := FreeMonoid.toList) (fun _ _ => FreeMonoid.ext)
  have h2 : Countable (MonoidAlgebra ℤ (FreeMonoid ℕ)) :=
    Function.Injective.countable (f := MonoidAlgebra.coeff) (fun a b => by
      cases a; cases b; simp)
  exact Countable.of_equiv _ (FreeAlgebra.equivMonoidAlgebraFreeMonoid).toEquiv.symm

end

section

open Polynomial

/-! ### `RING_000166` (`ℤ⟨x₀, x₁, …⟩`) is primitive (`PROP_000074`)

Mirror of DaRT's argument, on the left.  Enumerate `R ∖ {0} = {r₀, r₁, …}` and let
`L = ∑ₙ R(1 - rₙ xₙ)`.

* `1 ∉ L`: if `1 = ∑_{n ∈ F} bₙ(1 - rₙ xₙ)` with all `bₙ ≠ 0`, let `D = max (deg bₙ + deg rₙ) + 1`.
  In degree `D` only the terms `bₙ rₙ xₙ` attaining the maximum contribute, giving
  `∑ₙ (top bₙ)(top rₙ) xₙ = 0`; words ending in different letters are independent
  (`R_166.eq_zero_of_sum_mul_x_eq_zero`), so some `(top bₙ)(top rₙ) = 0`, impossible in a domain.
* Take a maximal left ideal `M ⊇ L`; `R/M` is simple.  It is faithful: if `a ≠ 0` kills `R/M`,
  then `a = rₙ` for some `n` and `rₙ xₙ ∈ M`, while `1 - rₙ xₙ ∈ L ⊆ M`, so `1 ∈ M`.

The right side follows by word reversal. -/

namespace R_166

open R_166

/-- The left ideal `∑ₙ R(1 - rₙ xₙ)` is proper. -/
theorem one_notMem_span (r : ℕ → FreeAlgebra ℤ ℕ) (hr : ∀ n, r n ≠ 0) :
    (1 : FreeAlgebra ℤ ℕ) ∉ Ideal.span (Set.range fun n => 1 - r n * x n) := by
  classical
  intro h1
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
  set F := c.support with hF
  have hsum : ∑ n ∈ F, c n * (1 - r n * x n) = 1 := hc
  have hFne : F.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hFe
    rw [hFe, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  have hcne : ∀ n ∈ F, c n ≠ 0 := fun n hn => Finsupp.mem_support_iff.mp hn
  obtain ⟨m, hmF, hmax⟩ :=
    F.exists_max_image (fun n => (hom (c n)).natDegree + (hom (r n)).natDegree) hFne
  set D := (hom (c m)).natDegree + (hom (r m)).natDegree + 1 with hD
  have hsplit : ∑ n ∈ F, c n - ∑ n ∈ F, c n * r n * x n = 1 := by
    rw [← Finset.sum_sub_distrib]
    simpa [mul_sub, mul_assoc] using hsum
  have hcoeff := congrArg (fun z => (hom z).coeff D) hsplit
  simp only [map_sub, map_sum, coeff_sub, finsetSum_coeff] at hcoeff
  have hA : ∑ n ∈ F, (hom (c n)).coeff D = 0 := Finset.sum_eq_zero fun n hn =>
    coeff_eq_zero_of_natDegree_lt (by have := hmax n hn; omega)
  set h : ℕ → FreeAlgebra ℤ ℕ := fun n =>
    if (hom (c n)).natDegree + (hom (r n)).natDegree =
        (hom (c m)).natDegree + (hom (r m)).natDegree then
      (hom (c n)).leadingCoeff * (hom (r n)).leadingCoeff else 0 with hh
  have hB : ∀ n ∈ F, (hom (c n * r n * x n)).coeff D = h n * x n := by
    intro n hn
    have hcr : c n * r n ≠ 0 := mul_ne_zero (hcne n hn) (hr n)
    have hdegn : (hom (c n * r n * x n)).natDegree =
        (hom (c n)).natDegree + (hom (r n)).natDegree + 1 := by
      rw [natDegree_hom_mul hcr (x_ne_zero n), natDegree_hom_mul (hcne n hn) (hr n),
        natDegree_hom_x]
    by_cases heq : (hom (c n)).natDegree + (hom (r n)).natDegree =
        (hom (c m)).natDegree + (hom (r m)).natDegree
    · have hDn : (hom (c n * r n * x n)).natDegree = D := by
        rw [hdegn, heq]
      rw [← hDn, coeff_natDegree, leadingCoeff_hom_mul, leadingCoeff_hom_mul, leadingCoeff_hom_x]
      simp only [hh, heq, ite_true]
    · have hlt : (hom (c n * r n * x n)).natDegree < D := by
        have := hmax n hn
        rw [hdegn]
        omega
      rw [coeff_eq_zero_of_natDegree_lt hlt]
      simp only [hh, heq, ite_false, zero_mul]
  have h1D : (hom 1).coeff D = 0 := by
    rw [map_one, coeff_one]
    simp only [ite_eq_right_iff]
    omega
  rw [hA, Finset.sum_congr rfl hB, h1D, zero_sub, neg_eq_zero] at hcoeff
  have hm0 := eq_zero_of_sum_mul_x_eq_zero F h hcoeff hmF
  simp only [hh, ite_true] at hm0
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr (hom_ne_zero (hcne m hmF)))
    (leadingCoeff_ne_zero.mpr (hom_ne_zero (hr m))) hm0

theorem P_74_left : P_74.left R_166 := by
  change ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (FreeAlgebra ℤ ℕ) M),
    IsSimpleModule (FreeAlgebra ℤ ℕ) M ∧ FaithfulSMul (FreeAlgebra ℤ ℕ) M
  have : Countable (FreeAlgebra ℤ ℕ) := P_149_R_166
  have : Nonempty {z : FreeAlgebra ℤ ℕ // z ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  obtain ⟨r, hr⟩ := exists_surjective_nat {z : FreeAlgebra ℤ ℕ // z ≠ 0}
  set L : Ideal (FreeAlgebra ℤ ℕ) :=
    Ideal.span (Set.range fun n => 1 - (r n : FreeAlgebra ℤ ℕ) * x n) with hL
  have hLtop : L ≠ ⊤ := fun htop =>
    one_notMem_span (fun n => (r n : FreeAlgebra ℤ ℕ)) (fun n => (r n).property) (by
      rw [← hL, htop]; exact Submodule.mem_top)
  obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal L hLtop
  refine ⟨FreeAlgebra ℤ ℕ ⧸ M, inferInstance, inferInstance,
    isSimpleModule_iff_isCoatom.mpr hM.out, ⟨fun {a b} hab => ?_⟩⟩
  by_contra hne
  obtain ⟨n, hn⟩ := hr ⟨a - b, sub_ne_zero.mpr hne⟩
  have hrn : (r n : FreeAlgebra ℤ ℕ) = a - b := congrArg Subtype.val hn
  have hk := hab (Submodule.Quotient.mk (x n))
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← sub_eq_zero,
    ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, smul_eq_mul, smul_eq_mul,
    ← sub_mul, ← hrn] at hk
  have h1 : 1 - (r n : FreeAlgebra ℤ ℕ) * x n ∈ M := hLM (Ideal.subset_span ⟨n, rfl⟩)
  have : (1 : FreeAlgebra ℤ ℕ) ∈ M := by
    have := add_mem h1 hk
    rwa [sub_add_cancel] at this
  exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr this)

end R_166

/-- **`RING_000166` is right primitive.** -/
@[dart_ring_property]
theorem P_74_right_R_166 : P_74.right R_166 := R_166.right_of_left R_166.P_74_left

end

section

/-! ### `RING_000166` (`ℤ⟨x₀, x₁, …⟩`) is left and right coherent (`PROP_000087`)

A free algebra over a commutative Noetherian ring is left coherent, for any alphabet
(`FreeAlgNoethCoh.P_87_left_freeAlgebra`, a direct top-degree argument; DaRT's recorded route is
Choo–Lam–Luft Thm 2.1 plus a flat direct limit).  The right side follows by word reversal. -/

/-- **`RING_000166` is left coherent.** -/
@[dart_ring_property]
theorem P_87_left_R_166 : P_87.left R_166 :=
  FreeAlgNoethCoh.P_87_left_freeAlgebra (k := ℤ) (σ := ℕ)

end

section

open Polynomial

/-! ### `RING_000166` (`ℤ⟨x₀, x₁, …⟩`) has ACC on principal one-sided ideals (`PROP_000088`)

Let `Ra₀ ⊆ Ra₁ ⊆ ⋯`, `aₙ = tₙ aₙ₊₁`, with some `a_N ≠ 0`.  `ℤ⟨x⟩` is a graded domain, so
`deg aₙ = deg tₙ + deg aₙ₊₁` (`R_166.natDegree_hom_mul`) is non-increasing; once it is
constant, every `tₙ` has degree `0`, i.e. is an integer `κₙ ≠ 0`
(`R_166.eq_algebraMap_of_natDegree_eq_zero`).  Then the coefficient of a fixed word `w`
satisfies `|cₙ| = |κₙ| |cₙ₊₁|`, a non-increasing sequence of positive integers; once it is
constant, `κₙ = ±1` and `aₙ₊₁ = κₙ aₙ ∈ Raₙ`.  The right side follows by word reversal. -/

namespace R_166

open R_166

theorem coeff_e_algebraMap_mul (κ : ℤ) (y : FreeAlgebra ℤ ℕ) (w : FreeMonoid ℕ) :
    (e (algebraMap ℤ (FreeAlgebra ℤ ℕ) κ * y)).coeff w = κ * (e y).coeff w := by
  rw [← Algebra.smul_def, map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

end R_166

open R_166 R_166 in
/-- **`RING_000166` has ACC on principal left ideals.** -/
@[dart_ring_property]
theorem P_88_left_R_166 : P_88.left R_166 := by
  change WellFoundedGT {I : Ideal (FreeAlgebra ℤ ℕ) // I.IsPrincipal}
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro c
  have hgen : ∀ n, ∃ g : FreeAlgebra ℤ ℕ, (c n).val = Ideal.span {g} := fun n =>
    @Submodule.IsPrincipal.principal _ _ _ _ _ (c n).val (c n).property
  choose a ha using hgen
  have hstep : ∀ n, ∃ s : FreeAlgebra ℤ ℕ, a n = s * a (n + 1) := fun n => by
    have hmem : a n ∈ (c (n + 1)).val :=
      c.monotone (Nat.le_succ n) (by rw [ha n]; exact Ideal.subset_span rfl)
    rw [ha (n + 1)] at hmem
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨s, hs.symm⟩
  choose t ht using hstep
  suffices H : ∃ n0, ∀ m ≥ n0, a m ∈ Ideal.span {a n0} by
    obtain ⟨n0, hn0⟩ := H
    refine ⟨n0, fun m hm => Subtype.ext (le_antisymm (c.monotone hm) ?_)⟩
    change (c m).val ≤ (c n0).val
    rw [ha m, ha n0, Ideal.span_le, Set.singleton_subset_iff]
    exact hn0 m hm
  by_cases hz : ∀ n, a n = 0
  · exact ⟨0, fun m _ => by rw [hz m]; exact zero_mem _⟩
  push Not at hz
  obtain ⟨N, hN⟩ := hz
  have hne : ∀ k, a (N + k) ≠ 0 := by
    intro k
    induction k with
    | zero => exact hN
    | succ k ih =>
      intro h0
      apply ih
      rw [ht (N + k), show N + k + 1 = N + (k + 1) from rfl, h0, mul_zero]
  have htne : ∀ k, t (N + k) ≠ 0 := fun k h0 => hne k (by rw [ht (N + k), h0, zero_mul])
  -- Degrees stabilize.
  set D : ℕ → ℕ := fun k => (hom (a (N + k))).natDegree with hDdef
  have hD : ∀ k, D k = (hom (t (N + k))).natDegree + D (k + 1) := fun k => by
    simp only [hDdef]
    rw [← natDegree_hom_mul (htne k) (hne (k + 1)), show N + (k + 1) = N + k + 1 from rfl,
      ← ht (N + k)]
  obtain ⟨k0, hk0⟩ := (WellFoundedLT.antitone_chain_condition (f := D)
    (antitone_nat_of_succ_le fun k => by rw [hD k]; omega)).imp fun _ h k hk => (h k hk).symm
  set κ : ℕ → ℤ := fun j => FreeAlgebra.algebraMapInv (t (N + k0 + j)) with hκ
  have htκ : ∀ j, t (N + k0 + j) = algebraMap ℤ (FreeAlgebra ℤ ℕ) (κ j) := fun j => by
    refine eq_algebraMap_of_natDegree_eq_zero ?_
    have h1 := hD (k0 + j)
    have h2 := hk0 (k0 + j) (by omega)
    have h3 := hk0 (k0 + j + 1) (by omega)
    rw [show N + (k0 + j) = N + k0 + j by omega] at h1
    omega
  set n0 := N + k0 with hn0
  have han : ∀ j, a (n0 + j) = algebraMap ℤ (FreeAlgebra ℤ ℕ) (κ j) * a (n0 + (j + 1)) :=
    fun j => by rw [ht (n0 + j), htκ j]; rfl
  -- Content of a fixed word stabilizes.
  have hea : e (a n0) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ e.injective]
    exact hne k0
  obtain ⟨w, hw⟩ : ∃ w, (e (a n0)).coeff w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hea (MonoidAlgebra.coeff_injective (Finsupp.ext hcon))
  set E : ℕ → ℕ := fun j => ((e (a (n0 + j))).coeff w).natAbs with hEdef
  have hE : ∀ j, E j = (κ j).natAbs * E (j + 1) := fun j => by
    simp only [hEdef]
    rw [han j, coeff_e_algebraMap_mul, Int.natAbs_mul]
  have hE0 : ∀ j, E j ≠ 0 := by
    intro j
    induction j with
    | zero => simpa [hEdef] using hw
    | succ j ih =>
      intro h0
      apply ih
      rw [hE j, h0, mul_zero]
  have hκ0 : ∀ j, (κ j).natAbs ≠ 0 := fun j h0 => hE0 j (by rw [hE j, h0, zero_mul])
  have hEanti : Antitone E := antitone_nat_of_succ_le fun j => by
    rw [hE j]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (hκ0 j))
  obtain ⟨j0, hj0⟩ := (WellFoundedLT.antitone_chain_condition hEanti).imp
    fun _ h k hk => (h k hk).symm
  have hκ1 : ∀ j ≥ j0, κ j * κ j = 1 := fun j hj => by
    have h1 := hE j
    rw [hj0 j hj, hj0 (j + 1) (by omega)] at h1
    have h2 : (κ j).natAbs = 1 := by
      have := hE0 j0
      have h3 : 1 * E j0 = (κ j).natAbs * E j0 := by rw [one_mul]; exact h1
      exact (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero this) h3).symm
    rw [← Int.natAbs_mul_self, h2]
    rfl
  refine ⟨n0 + j0, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = n0 + j0 + j := ⟨m - (n0 + j0), by omega⟩
  induction j with
  | zero => exact Ideal.subset_span rfl
  | succ j ih =>
    have hnext : a (n0 + j0 + (j + 1)) =
        algebraMap ℤ (FreeAlgebra ℤ ℕ) (κ (j0 + j)) * a (n0 + j0 + j) := by
      rw [show n0 + j0 + j = n0 + (j0 + j) by omega, han (j0 + j), ← mul_assoc, ← map_mul,
        hκ1 (j0 + j) (by omega), map_one, one_mul]
      congr 1
      omega
    rw [hnext]
    exact Ideal.mul_mem_left _ _ (ih (by omega))

end

section

/-! ### `RING_000166 = ℤ⟨x₀, x₁, …⟩` is not Ore on either side

Every word in the support of `p * x₀` ends in `x₀` and every word in the support of `q * x₁` ends
in `x₁`, so `p * x₀ = q * x₁` forces both to vanish: `R x₀ ∩ R x₁ = 0`, and `R_166` is not left
Ore (`NonOreDomain.not_P_94_left`).  Symmetrically, words in `x₀ * p` start with `x₀` and words in
`x₁ * q` start with `x₁`, so `x₀ R ∩ x₁ R = 0`, which is the left statement for `R_166ᵐᵒᵖ`. -/

namespace R_166

open MonoidAlgebra

/-- Every word in the support of `f * [i]` ends in `i`. -/
theorem mem_support_mul_single {f : DartLean.R_166.A} {i : ℕ} {w : FreeMonoid ℕ}
    (hw : w ∈ (f * single (FreeMonoid.of i) 1).coeff.support) :
    ∃ u : FreeMonoid ℕ, w = u * FreeMonoid.of i := by
  classical
  obtain ⟨u, _, v, hv, rfl⟩ := Finset.mem_mul.1 (support_coeff_mul_subset _ _ hw)
  simp only [coeff_single, Finsupp.mem_support_iff, Finsupp.single_apply] at hv
  split_ifs at hv with hv'
  · exact ⟨u, by rw [hv']⟩
  · exact absurd rfl hv

/-- Every word in the support of `[i] * f` starts with `i`. -/
theorem mem_support_single_mul {f : DartLean.R_166.A} {i : ℕ} {w : FreeMonoid ℕ}
    (hw : w ∈ (single (FreeMonoid.of i) 1 * f).coeff.support) :
    ∃ u : FreeMonoid ℕ, w = FreeMonoid.of i * u := by
  classical
  obtain ⟨v, hv, u, _, rfl⟩ := Finset.mem_mul.1 (support_coeff_mul_subset _ _ hw)
  simp only [coeff_single, Finsupp.mem_support_iff, Finsupp.single_apply] at hv
  split_ifs at hv with hv'
  · exact ⟨u, by rw [hv']⟩
  · exact absurd rfl hv

theorem eq_zero_of_mul_eq {f g : DartLean.R_166.A}
    (h : f * single (FreeMonoid.of 0) 1 = g * single (FreeMonoid.of 1) 1) :
    g * single (FreeMonoid.of 1) 1 = 0 := by
  classical
  by_contra hne
  obtain ⟨w, hw⟩ : ((g * single (FreeMonoid.of 1) 1).coeff.support).Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h0 => hne (by ext1; exact h0)
  obtain ⟨u, rfl⟩ := mem_support_mul_single hw
  rw [← h] at hw
  obtain ⟨u', hu'⟩ := mem_support_mul_single hw
  have := congrArg (fun w => (FreeMonoid.toList w).reverse) hu'
  simp at this

theorem eq_zero_of_single_mul_eq {f g : DartLean.R_166.A}
    (h : single (FreeMonoid.of 0) 1 * f = single (FreeMonoid.of 1) 1 * g) :
    single (FreeMonoid.of 1) 1 * g = 0 := by
  classical
  by_contra hne
  obtain ⟨w, hw⟩ : ((single (FreeMonoid.of 1) 1 * g).coeff.support).Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h0 => hne (by ext1; exact h0)
  obtain ⟨u, rfl⟩ := mem_support_single_mul hw
  rw [← h] at hw
  obtain ⟨u', hu'⟩ := mem_support_single_mul hw
  have := congrArg FreeMonoid.toList hu'
  simp at this

end R_166

/-- The generators `xᵢ` of `R_166 = ℤ⟨x₀, x₁, …⟩`. -/
noncomputable def R_166.gen (i : ℕ) : R_166 := FreeAlgebra.ι ℤ i

theorem R_166.gen_ne_zero (i : ℕ) : R_166.gen i ≠ 0 :=
  FreeAlgebra.ι_ne_zero i

open R_166 MonoidAlgebra in
theorem R_166.equiv_gen (i : ℕ) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := ℕ) (R_166.gen i) =
      single (FreeMonoid.of i) 1 := by
  simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, R_166.gen]

open R_166 in
/-- In `ℤ⟨x₀, x₁, …⟩`, `p * x₀ = q * x₁` forces `q * x₁ = 0`. -/
theorem R_166.mul_eq_mul_eq_zero (p q : R_166)
    (h : p * R_166.gen 0 = q * R_166.gen 1) : q * R_166.gen 1 = 0 := by
  let e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := ℕ)
  have h' : e p * e (R_166.gen 0) = e q * e (R_166.gen 1) :=
    (map_mul e p _).symm.trans ((congrArg e h).trans (map_mul e q _))
  rw [R_166.equiv_gen, R_166.equiv_gen] at h'
  apply e.injective
  refine (map_mul e q _).trans ?_
  rw [R_166.equiv_gen, eq_zero_of_mul_eq h']
  exact (map_zero e).symm

open R_166 in
/-- In `ℤ⟨x₀, x₁, …⟩`, `x₀ * p = x₁ * q` forces `x₁ * q = 0`. -/
theorem R_166.gen_mul_eq_mul_eq_zero (p q : R_166)
    (h : R_166.gen 0 * p = R_166.gen 1 * q) : R_166.gen 1 * q = 0 := by
  let e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := ℕ)
  have h' : e (R_166.gen 0) * e p = e (R_166.gen 1) * e q :=
    (map_mul e _ p).symm.trans ((congrArg e h).trans (map_mul e _ q))
  rw [R_166.equiv_gen, R_166.equiv_gen] at h'
  apply e.injective
  refine (map_mul e _ q).trans ?_
  rw [R_166.equiv_gen, eq_zero_of_single_mul_eq h']
  exact (map_zero e).symm

/-- `PROP_000094` (Ore) fails on the right for `RING_000166`: `x₀ R ∩ x₁ R = 0`, i.e. the left
Ore condition fails in `R_166ᵐᵒᵖ`. -/
@[dart_ring_property]
theorem not_P_94_right_R_166 : ¬ P_94.right R_166 :=
  NonOreDomain.not_P_94_left (T := R_166ᵐᵒᵖ) (a := MulOpposite.op (R_166.gen 0))
    (b := MulOpposite.op (R_166.gen 1)) (by simpa using R_166.gen_ne_zero 0)
    (by simpa using R_166.gen_ne_zero 1) fun p q h => by
      apply MulOpposite.unop_injective
      simpa using R_166.gen_mul_eq_mul_eq_zero p.unop q.unop
        (by simpa using congrArg MulOpposite.unop h)

end

section

/-- `RING_000166` (`ℤ⟨x₀, x₁, …⟩`) is **involutive** (`PROP_000163`): word reversal is Mathlib's
`StarRing` structure on a free algebra. -/
@[dart_ring_property]
theorem P_163_R_166 : P_163 R_166 :=
  ⟨inferInstanceAs (StarRing (FreeAlgebra ℤ ℕ))⟩

end

/-- **`PROP_000010` (reduced) for `RING_000166`**. -/
@[dart_ring_property]
theorem P_10_R_166 : P_10 R_166 :=
  (inferInstance : IsReduced R_166)

end DartLean
