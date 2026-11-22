module

public import DartLean.Slop.Valuation.HahnIndependent
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

/-!
# Kaplansky's theorem: a maximal valued field with divisible value group and algebraically
closed residue field is algebraically closed

This is the characteristic-free replacement for `DartLean/Slop/Valuation/HahnAlgClosed.lean`'s
Newton-polygon argument (which needs `CharZero`).

## Main result

`KaplanskyAlgClosed.isAlgClosed_of_isMaximalCongruence` — let `K` be a field, `O` a valuation subring of
`K` which is **maximal** in Kaplansky's congruence sense (`Torch.IsMaximalCongruence`), and
suppose

* `k` is an algebraically closed subfield of `K` all of whose nonzero elements are units of `O`
  (`hconst`) and which represents every residue (`hres`: every `x ∈ O` is congruent to some
  `c ∈ k` modulo the maximal ideal),
* the value group of `O` is divisible (`hdiv`).

Then `K` is algebraically closed.

## The proof

Let `K' = AlgebraicClosure K` and let `W` be a valuation subring of `K'` dominating `O`
(Chevalley; `IsLocalRing.exists_factor_valuationRing`).  Write `w` for its valuation.  Domination
gives `W ∩ K = O` (`mem_W_iff`), i.e. `w ∘ algebraMap K K'` is equivalent to `O.valuation`.

1. **`W` adds no value** (`exists_val_eq`).  For `y ∈ K'` nonzero pick any nonzero `p ∈ K[X]`
   with `p(y) = 0`.  If `w y` were not in the value group of `K`, the valuations
   `w(a_i) · w(y)^i` of the nonzero terms of `p(y)` would be pairwise distinct — an equality
   between the `i`-th and `j`-th puts `w(y)^(j-i)` in the value group of `K`, and divisibility
   plus the fact that an ordered group is torsion-free (`pow_left_inj₀`) then puts `w y` itself
   there.  A finite sum with a unique strictly largest valuation is nonzero, contradiction.
2. **`W` adds no residue** (`exists_sub_lt_one`).  For `u ∈ K'` with `w u = 1` pick nonzero
   `p ∈ K[X]` with `p(u) = 0` and divide its coefficients by one of largest valuation, so they
   all lie in `O` and one is a unit.  Replacing each by a representative in `k` changes `p(u)` by
   something of valuation `< 1`, so the resulting *nonzero* `q ∈ k[X]` has `w (q(u)) < 1`.  But
   `k` is algebraically closed, so `q` splits, and if every `w (u - c) = 1` for `c ∈ k` the
   product formula forces `w (q(u)) = 1`.
3. Together (`exists_sub_lt`): for every nonzero `y ∈ K'` there is `c ∈ K` with
   `w (y - c) < w y`, i.e. `K'/K` is an immediate extension.
4. **Maximality kills it** (`surjective_algebraMap`).  Given `x ∈ K' ∖ K` normalized so that
   `w x = 1`, the congruence system `y ≡ a mod {f ∈ O | w f ≤ w (x - a)}`, indexed by `a ∈ O`, is
   pairwise soluble; a solution `y` is a *best* approximation to `x` from `O`, which step 3
   forbids.

## References

I. Kaplansky, *Maximal fields with valuations*, Duke Math. J. **9** (1942), 303–321, Theorem 5.  Kaplansky states it via pseudo-convergent
sequences; the argument above is the standard "no new value, no new residue" one, which needs
only the congruence form of maximality that `DartLean/Slop/Valuation/HahnMaximal.lean` supplies.  Note that
Kaplansky's *hypothesis A* is needed only for the **uniqueness** of maximal immediate extensions,
not for this statement.
-/

noncomputable section

universe u v

namespace DartLean
namespace KaplanskyAlgClosed

open Polynomial

/-! ### Preliminaries -/

/-- A linearly ordered commutative group with zero is torsion-free: `n`-th powers are injective. -/
theorem pow_left_inj₀ {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {a b : Γ₀} {n : ℕ}
    (hn : n ≠ 0) (h : a ^ n = b ^ n) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hlt
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hlt zero_le hn))
  · exact heq
  · exact absurd h.symm (ne_of_lt (pow_lt_pow_left₀ hlt zero_le hn))

section Steps

variable {k : Type v} {K K' : Type u} [Field k] [Field K] [Field K'] [Algebra K K'] [Algebra k K]
variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation K' Γ₀)

local notation "φ" => algebraMap K K'

/-! ### Step 1: the extension adds no new values -/

/-- **No new values.**  If the value group of `K` is divisible then every nonzero `y ∈ K'`
algebraic over `K` has the valuation of some element of `K`.

The point is that if not, then in *any* polynomial relation `∑ aᵢ yⁱ = 0` the nonzero terms have
pairwise distinct valuations, so the term of largest valuation cannot be cancelled. -/
theorem exists_val_eq [Algebra.IsAlgebraic K K']
    (hdiv : ∀ (x : K) (n : ℕ), x ≠ 0 → n ≠ 0 → ∃ d : K, w (φ d) ^ n = w (φ x))
    {y : K'} (hy : y ≠ 0) : ∃ c : K, c ≠ 0 ∧ w (φ c) = w y := by
  classical
  by_contra hcon
  push Not at hcon
  have hwy : w y ≠ 0 := by simpa using hy
  have key : ∀ c : K, w (φ c) ≠ w y := by
    intro c
    rcases eq_or_ne c 0 with rfl | hc
    · simpa using fun h => hwy h.symm
    · exact hcon c hc
  obtain ⟨p, hp0, hpy⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) y
  set t : ℕ → K' := fun i => φ (p.coeff i) * y ^ i with ht
  have hsum : ∑ i ∈ p.support, t i = 0 := by
    rw [← hpy, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  have hwt : ∀ i ∈ p.support, w (t i) ≠ 0 := by
    intro i hi
    have hc : p.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    simp only [ht, map_mul, ne_eq, mul_eq_zero, not_or]
    refine ⟨?_, ?_⟩
    · simpa using fun h => hc ((algebraMap K K').injective (by simpa using h))
    · simpa using pow_ne_zero i hy
  -- pairwise distinct valuations
  have hlt : ∀ i ∈ p.support, ∀ j ∈ p.support, i < j → w (t i) ≠ w (t j) := by
    intro i hi j hj hij heq
    have hai : p.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    have haj : p.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    have hwi : w (φ (p.coeff i)) ≠ 0 := by
      simpa using fun h => hai ((algebraMap K K').injective (by simpa using h))
    have hwj : w (φ (p.coeff j)) ≠ 0 := by
      simpa using fun h => haj ((algebraMap K K').injective (by simpa using h))
    set n := j - i with hn
    have hn0 : n ≠ 0 := by omega
    have hji : j = i + n := by omega
    -- `w (φ aᵢ) = w (φ aⱼ) * w y ^ n`
    have hterm : w (φ (p.coeff i)) * w y ^ i = w (φ (p.coeff j)) * w y ^ j := by
      have := heq
      simpa only [ht, map_mul, Valuation.map_pow] using this
    have hjn : w y ^ j = w y ^ i * w y ^ n := by rw [hji, pow_add]
    have hyi : w y ^ i ≠ 0 := pow_ne_zero i hwy
    have hcancel : w (φ (p.coeff i)) = w (φ (p.coeff j)) * w y ^ n := by
      refine mul_right_cancel₀ hyi ?_
      calc w (φ (p.coeff i)) * w y ^ i
          = w (φ (p.coeff j)) * w y ^ j := hterm
        _ = w (φ (p.coeff j)) * (w y ^ i * w y ^ n) := by rw [hjn]
        _ = w (φ (p.coeff j)) * w y ^ n * w y ^ i := by
              rw [mul_comm (w y ^ i) (w y ^ n), ← mul_assoc]
    have hratio : w (φ (p.coeff i / p.coeff j)) = w y ^ n := by
      rw [map_div₀, Valuation.map_div, hcancel,
        mul_comm (w (φ (p.coeff j))) (w y ^ n), mul_div_assoc, div_self hwj, mul_one]
    obtain ⟨d, hd⟩ := hdiv (p.coeff i / p.coeff j) n (div_ne_zero hai haj) hn0
    rw [hratio] at hd
    exact key d (pow_left_inj₀ hn0 hd)
  have hdist : ∀ i ∈ p.support, ∀ j ∈ p.support, i ≠ j → w (t i) ≠ w (t j) := by
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt i hi j hj h
    · exact fun e => hlt j hj i hi h e.symm
  -- the term of largest valuation survives
  have hne : p.support.Nonempty := Polynomial.support_nonempty.mpr hp0
  obtain ⟨i₀, hi₀, hmax⟩ := p.support.exists_max_image (fun i => w (t i)) hne
  have hstrict : ∀ i ∈ p.support.erase i₀, w (t i) < w (t i₀) := by
    intro i hi
    have hi' : i ∈ p.support := Finset.mem_of_mem_erase hi
    exact lt_of_le_of_ne (hmax i hi') (hdist i hi' i₀ hi₀ (Finset.ne_of_mem_erase hi))
  have hsplit : ∑ i ∈ p.support, t i = t i₀ + ∑ i ∈ p.support.erase i₀, t i :=
    (Finset.add_sum_erase _ _ hi₀).symm
  have hzero : w (t i₀) = 0 := by
    have hadd : w (t i₀ + ∑ i ∈ p.support.erase i₀, t i) = w (t i₀) :=
      w.map_add_eq_of_lt_left (w.map_sum_lt (hwt i₀ hi₀) hstrict)
    rw [← hsplit, hsum] at hadd
    simpa using hadd.symm
  exact hwt i₀ hi₀ hzero

/-! ### Step 2: the extension adds no new residues -/

/-- **No new residues.**  If every element of `O` is congruent modulo the maximal ideal to an
element of the algebraically closed subfield `k`, then the same holds in `K'`: a `w`-unit `u`
of `K'` algebraic over `K` is congruent to an element of `k`.

Reducing a polynomial relation for `u` modulo the maximal ideal gives a nonzero `q ∈ k[X]` with
`w (q(u)) < 1`; if `u` were at distance `1` from every element of `k`, the factorization of `q`
into linear factors would force `w (q(u)) = 1`. -/
theorem exists_sub_lt_one [Algebra.IsAlgebraic K K'] [IsAlgClosed k]
    (hconst : ∀ c : k, c ≠ 0 → w (φ (algebraMap k K c)) = 1)
    (hres : ∀ x : K, w (φ x) ≤ 1 → ∃ c : k, w (φ (x - algebraMap k K c)) < 1)
    {u : K'} (hu : w u = 1) : ∃ c : k, w (u - φ (algebraMap k K c)) < 1 := by
  classical
  set ρ : k →+* K' := (algebraMap K K').comp (algebraMap k K) with hρ
  have hρc : ∀ c : k, ρ c = φ (algebraMap k K c) := fun c => rfl
  have hconstρ : ∀ c : k, c ≠ 0 → w (ρ c) = 1 := fun c hc => by rw [hρc]; exact hconst c hc
  have hconst' : ∀ c : k, w (ρ c) ≤ 1 := by
    intro c
    rcases eq_or_ne c 0 with rfl | hc
    · simp [hρc]
    · exact le_of_eq (hconstρ c hc)
  by_contra hcon
  push Not at hcon
  have hone : ∀ c : k, w (u - ρ c) = 1 := by
    intro c
    refine le_antisymm ?_ (hcon c)
    calc w (u - ρ c) ≤ max (w u) (w (ρ c)) := by
          rw [sub_eq_add_neg]; simpa using w.map_add (u) (-(ρ c))
      _ ≤ 1 := max_le (le_of_eq hu) (hconst' c)
  obtain ⟨p, hp0, hpu⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) u
  have hne : p.support.Nonempty := Polynomial.support_nonempty.mpr hp0
  obtain ⟨i₀, hi₀, hmax⟩ := p.support.exists_max_image (fun i => w (φ (p.coeff i))) hne
  have hai₀ : p.coeff i₀ ≠ 0 := Polynomial.mem_support_iff.mp hi₀
  -- normalize the coefficients
  set b : ℕ → K := fun i => p.coeff i / p.coeff i₀ with hb
  have hb₀ : b i₀ = 1 := by simp [hb, div_self hai₀]
  have hble : ∀ i, w (φ (b i)) ≤ 1 := by
    intro i
    by_cases hi : i ∈ p.support
    · have hwj : w (φ (p.coeff i₀)) ≠ 0 := by
        simpa using fun h => hai₀ ((algebraMap K K').injective (by simpa using h))
      rw [hb, map_div₀, Valuation.map_div, div_le_one₀ (lt_of_le_of_ne zero_le (Ne.symm hwj))]
      exact hmax i hi
    · simp [hb, Polynomial.notMem_support_iff.mp hi]
  choose c hc using fun i => hres (b i) (hble i)
  have hci₀ : c i₀ ≠ 0 := by
    intro h
    have := hc i₀
    rw [h, hb₀] at this
    simp only [map_zero, sub_zero, map_one] at this
    exact absurd this (lt_irrefl 1)
  -- the residual polynomial
  set q : k[X] := ∑ i ∈ p.support, Polynomial.monomial i (c i) with hq
  have hqcoeff : q.coeff i₀ = c i₀ := by
    rw [hq, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj; simp [Polynomial.coeff_monomial, hj]
    · intro h; exact absurd hi₀ h
  have hq0 : q ≠ 0 := fun h => hci₀ (by rw [← hqcoeff, h, Polynomial.coeff_zero])
  -- evaluating `q` at `u` is small
  have heval : q.eval₂ ρ u = ∑ i ∈ p.support, (ρ (c i) - φ (b i)) * u ^ i := by
    have h1 : q.eval₂ ρ u = ∑ i ∈ p.support, ρ (c i) * u ^ i := by
      rw [hq]
      simp [Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
    have h2 : ∑ i ∈ p.support, φ (b i) * u ^ i = 0 := by
      have hwj : (p.coeff i₀ : K) ≠ 0 := hai₀
      have : ∑ i ∈ p.support, φ (b i) * u ^ i
          = (φ (p.coeff i₀))⁻¹ * ∑ i ∈ p.support, φ (p.coeff i) * u ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hb, map_div₀]
        field_simp
      rw [this]
      have h3 : ∑ i ∈ p.support, φ (p.coeff i) * u ^ i = 0 := by
        rw [← hpu, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      rw [h3, mul_zero]
    rw [h1, ← sub_zero (∑ i ∈ p.support, ρ (c i) * u ^ i), ← h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsmall : w (q.eval₂ ρ u) < 1 := by
    rw [heval]
    refine w.map_sum_lt one_ne_zero fun i _ => ?_
    rw [map_mul, Valuation.map_pow, hu, one_pow, mul_one]
    have : ρ (c i) - φ (b i) = -(φ (b i - algebraMap k K (c i))) := by
      rw [map_sub, hρc]; ring
    rw [this, Valuation.map_neg]
    exact hc i
  -- but `q` splits, so it is not small
  have hbig : w (q.eval₂ ρ u) = 1 := by
    have hsp : Multiset.card q.roots = q.natDegree :=
      Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits q)
    have hfac : Polynomial.C q.leadingCoeff * (q.roots.map fun a => X - C a).prod = q :=
      Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hsp
    have hev : q.eval₂ ρ u
        = ρ q.leadingCoeff * (q.roots.map fun a => u - ρ a).prod := by
      conv_lhs => rw [← hfac]
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_multiset_prod]
      congr 1
      rw [Multiset.map_map]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => ?_)
      simp
    rw [hev, map_mul, hconstρ _ (Polynomial.leadingCoeff_ne_zero.mpr hq0), one_mul]
    rw [map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
    exact hone a
  exact absurd hbig (ne_of_lt hsmall)

/-! ### Step 3: the extension is immediate -/

/-- **The extension is immediate**: every element of `K'` can be strictly better approximated
from `K`.  This is steps 1 and 2 combined. -/
theorem exists_sub_lt [Algebra.IsAlgebraic K K'] [IsAlgClosed k]
    (hdiv : ∀ (x : K) (n : ℕ), x ≠ 0 → n ≠ 0 → ∃ d : K, w (φ d) ^ n = w (φ x))
    (hconst : ∀ c : k, c ≠ 0 → w (φ (algebraMap k K c)) = 1)
    (hres : ∀ x : K, w (φ x) ≤ 1 → ∃ c : k, w (φ (x - algebraMap k K c)) < 1)
    {y : K'} (hy : y ≠ 0) : ∃ c : K, w (y - φ c) < w y := by
  obtain ⟨c₀, hc₀, hval⟩ := exists_val_eq w hdiv hy
  have hwy : w y ≠ 0 := by simpa using hy
  have hwc₀ : w (φ c₀) ≠ 0 := by rw [hval]; exact hwy
  have hφc₀ : φ c₀ ≠ 0 := by
    simpa using fun h => hc₀ ((algebraMap K K').injective (by simpa using h))
  have hu : w (y / φ c₀) = 1 := by
    rw [map_div₀, hval, div_self hwy]
  obtain ⟨r, hr⟩ := exists_sub_lt_one (k := k) w hconst hres hu
  refine ⟨c₀ * algebraMap k K r, ?_⟩
  have hrw : y - φ (c₀ * algebraMap k K r) = φ c₀ * (y / φ c₀ - φ (algebraMap k K r)) := by
    rw [map_mul]; field_simp
  rw [hrw, map_mul]
  calc w (φ c₀) * w (y / φ c₀ - φ (algebraMap k K r))
      < w (φ c₀) * 1 :=
        mul_lt_mul_of_pos_left hr (lt_of_le_of_ne zero_le (Ne.symm hwc₀))
    _ = w y := by rw [mul_one, hval]

/-! ### Step 4: maximality forces the extension to be trivial -/

/-- **The heart of Kaplansky's theorem.**  If `O` is a *maximal* valuation subring of `K` (in the
congruence sense) whose value group is divisible and whose residues are represented by the
algebraically closed subfield `k`, then no algebraic extension of `K` is proper.

Given `x ∈ K'` outside `K`, normalized so that `w x = 1`, the system of congruences
`z ≡ a mod {f ∈ O | w f ≤ w (x - a)}` indexed by `a ∈ O` is pairwise soluble, so maximality
produces a solution `y`; but then `w (x - y) ≤ w (x - a)` for every `a ∈ O`, i.e. `y` is a *best*
approximation to `x` from `O`, which `exists_sub_lt` forbids. -/
theorem surjective_algebraMap [Algebra.IsAlgebraic K K'] [IsAlgClosed k]
    (O : ValuationSubring K)
    (hO : ∀ x : K, w (φ x) ≤ 1 ↔ x ∈ O)
    (hmax : Torch.IsMaximalCongruence O)
    (hdiv : ∀ (x : K) (n : ℕ), x ≠ 0 → n ≠ 0 → ∃ d : K, w (φ d) ^ n = w (φ x))
    (hconst : ∀ c : k, c ≠ 0 → w (φ (algebraMap k K c)) = 1)
    (hres : ∀ x : K, w (φ x) ≤ 1 → ∃ c : k, w (φ (x - algebraMap k K c)) < 1) :
    Function.Surjective (algebraMap K K') := by
  classical
  intro x₀
  by_contra hnot
  push Not at hnot
  have hx0 : x₀ ≠ 0 := fun h => hnot 0 (by simp [h])
  obtain ⟨c₀, hc₀, hval⟩ := exists_val_eq w hdiv hx0
  have hwx₀ : w x₀ ≠ 0 := by simpa using hx0
  have hφc₀ : φ c₀ ≠ 0 := by
    simpa using fun h => hc₀ ((algebraMap K K').injective (by simpa using h))
  set x := x₀ / φ c₀ with hxdef
  have hxne : ∀ c : K, x ≠ φ c := by
    intro c h
    refine hnot (c * c₀) ?_
    rw [hxdef, div_eq_iff hφc₀] at h
    rw [map_mul]
    exact h.symm
  have hwx : w x = 1 := by rw [hxdef, map_div₀, hval, div_self hwx₀]
  set δ := fun a : O => w (x - φ (a : K)) with hδ
  have hδeq : ∀ a : O, δ a = w (x - φ (a : K)) := fun _ => rfl
  have hOle : ∀ a : O, w (φ (a : K)) ≤ 1 := fun a => (hO _).mpr a.property
  -- the system of congruences `z ≡ a mod {f | w f ≤ w (x - a)}`, indexed by `a ∈ O`
  let J : O → Ideal O := fun a =>
    { carrier := {f : O | w (φ (f : K)) ≤ δ a}
      zero_mem' := by simp
      add_mem' := fun {f g} hf hg => by
        have hcoe : ((f + g : O) : K) = (f : K) + (g : K) := by push_cast; ring
        simp only [Set.mem_ofPred_eq, hcoe, map_add] at *
        exact le_trans (w.map_add _ _) (max_le hf hg)
      smul_mem' := fun r f hf => by
        have hcoe : ((r • f : O) : K) = (r : K) * (f : K) := by
          rw [smul_eq_mul]; push_cast; ring
        simp only [Set.mem_ofPred_eq, hcoe, map_mul] at *
        calc w (φ (r : K)) * w (φ (f : K)) ≤ 1 * δ a := mul_le_mul' (hOle r) hf
          _ = δ a := one_mul _ }
  have hpair : ∀ a b : O, (id a : O) - id b ∈ J a ⊔ J b := by
    intro a b
    have hcoe : ((a - b : O) : K) = (a : K) - (b : K) := by push_cast; ring
    have hsub : w (φ ((a - b : O) : K)) ≤ max (δ a) (δ b) := by
      have hrw : φ ((a - b : O) : K) = (x - φ (b : K)) - (x - φ (a : K)) := by
        rw [hcoe, map_sub]; ring
      rw [hrw]
      exact le_trans (w.map_sub _ _) (le_of_eq (max_comm _ _))
    rcases le_total (δ a) (δ b) with h | h
    · exact Submodule.mem_sup_right (le_trans hsub (le_of_eq (max_eq_right h)))
    · exact Submodule.mem_sup_left (le_trans hsub (le_of_eq (max_eq_left h)))
  obtain ⟨y, hy⟩ := hmax (↥O) id J hpair
  -- `y` is a best approximation to `x` from `O`
  have hbest : ∀ a : O, δ y ≤ δ a := by
    intro a
    have h1 : w (φ ((y - a : O) : K)) ≤ δ a := hy a
    have hcoe : ((y - a : O) : K) = (y : K) - (a : K) := by push_cast; ring
    have hrw : x - φ ((y : O) : K) = (x - φ (a : K)) - φ ((y - a : O) : K) := by
      rw [hcoe, map_sub]; ring
    rw [hδeq y, hrw]
    exact le_trans (w.map_sub _ _) (max_le le_rfl h1)
  -- but the extension is immediate, so there is no best approximation
  have hyne : x - φ ((y : O) : K) ≠ 0 := fun h => hxne (y : K) (sub_eq_zero.mp h)
  obtain ⟨c, hc⟩ := exists_sub_lt (k := k) w hdiv hconst hres hyne
  have hδy1 : δ y ≤ 1 := by
    have h0 := hbest 0
    rw [hδeq 0] at h0
    simpa [hwx] using h0
  have hcO : c ∈ O := by
    have h1 : w (φ c) ≤ δ y := by
      have hrw : φ c = (x - φ ((y : O) : K)) - ((x - φ ((y : O) : K)) - φ c) := by ring
      rw [hδeq y, hrw]
      exact le_trans (w.map_sub _ _) (max_le le_rfl (le_of_lt hc))
    exact (hO c).mp (le_trans h1 hδy1)
  have hfin : δ (y + ⟨c, hcO⟩) < δ y := by
    have hcoe : ((y + ⟨c, hcO⟩ : O) : K) = (y : K) + c := by push_cast; ring
    have hrw : x - φ (((y + ⟨c, hcO⟩ : O)) : K) = (x - φ ((y : O) : K)) - φ c := by
      rw [hcoe, map_add]; ring
    rw [hδeq (y + ⟨c, hcO⟩), hrw, hδeq y]
    exact hc
  exact absurd (hbest (y + ⟨c, hcO⟩)) (not_le.mpr hfin)

end Steps

/-! ### The theorem -/

section Main

variable {k : Type v} {K : Type u} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]

/-- **Chevalley.**  Any valuation subring `O` of `K` is the trace on `K` of a valuation subring
of any field extension `K'`: take a valuation subring dominating the image of `O`
(`IsLocalRing.exists_factor_valuationRing`); domination gives the reverse inclusion. -/
theorem exists_valuationSubring_over (O : ValuationSubring K) (K' : Type u) [Field K']
    [Algebra K K'] : ∃ W : ValuationSubring K', ∀ x : K, algebraMap K K' x ∈ W ↔ x ∈ O := by
  obtain ⟨W, hsub, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap K K').comp (SubringClass.subtype O))
  refine ⟨W, fun x => ⟨fun hx => ?_, fun hx => hsub ⟨x, hx⟩⟩⟩
  by_contra hxO
  have hx0 : x ≠ 0 := fun h => hxO (h ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hxO
  have hunit : IsUnit ((((algebraMap K K').comp (SubringClass.subtype O)).codRestrict
      W.toSubring hsub) ⟨x⁻¹, hinv⟩) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap K K' x, hx⟩, Subtype.ext ?_⟩
    simp only [RingHom.codRestrict_apply, RingHom.coe_comp, Function.comp_apply,
      MulMemClass.coe_mul, SubringClass.coe_subtype, OneMemClass.coe_one]
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit _ hunit)
  have hbx : (b : K) = x := by
    have hb' : (x⁻¹ : K) * (b : K) = 1 := congrArg Subtype.val hb
    field_simp at hb'
    exact hb'
  exact hxO (hbx ▸ b.property)

/-- **Kaplansky's theorem.**  A field `K` carrying a maximal valuation subring `O` with divisible
value group (`hdiv`) whose residues are represented by an algebraically closed subfield `k`
(`hconst`, `hres`) is algebraically closed.

There is no hypothesis on the characteristic, and none on the rank of `O`; this is the
characteristic-free statement that `DartLean/Slop/Valuation/HahnAlgClosed.lean` could not reach. -/
theorem isAlgClosed_of_isMaximalCongruence (O : ValuationSubring K)
    (hmax : Torch.IsMaximalCongruence O)
    (hdiv : ∀ (x : K) (n : ℕ), x ≠ 0 → n ≠ 0 → ∃ d : K, O.valuation d ^ n = O.valuation x)
    (hconst : ∀ c : k, c ≠ 0 → O.valuation (algebraMap k K c) = 1)
    (hres : ∀ x : K, O.valuation x ≤ 1 → ∃ c : k, O.valuation (x - algebraMap k K c) < 1) :
    IsAlgClosed K := by
  obtain ⟨W, hW⟩ := exists_valuationSubring_over O (AlgebraicClosure K)
  have hO : ∀ x : K, W.valuation (algebraMap K (AlgebraicClosure K) x) ≤ 1 ↔ x ∈ O := by
    intro x
    rw [ValuationSubring.valuation_le_one_iff]
    exact hW x
  have hequiv : ((W.valuation.comap (algebraMap K (AlgebraicClosure K))).IsEquiv O.valuation) :=
    Valuation.isEquiv_of_val_le_one fun x => by
      rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
        ValuationSubring.valuation_le_one_iff]
      exact hW x
  have hdiv' : ∀ (x : K) (n : ℕ), x ≠ 0 → n ≠ 0 → ∃ d : K,
      W.valuation (algebraMap K (AlgebraicClosure K) d) ^ n =
        W.valuation (algebraMap K (AlgebraicClosure K) x) := by
    intro x n hx hn
    obtain ⟨d, hd⟩ := hdiv x n hx hn
    refine ⟨d, ?_⟩
    have hd' : O.valuation (d ^ n) = O.valuation x := by rw [map_pow]; exact hd
    have := (hequiv.eq_iff (r := d ^ n) (s := x)).mpr hd'
    simpa [Valuation.comap_apply, map_pow] using this
  have hconst' : ∀ c : k, c ≠ 0 →
      W.valuation (algebraMap K (AlgebraicClosure K) (algebraMap k K c)) = 1 := fun c hc =>
    (hequiv.eq_one_iff_eq_one).mpr (hconst c hc)
  have hres' : ∀ x : K, W.valuation (algebraMap K (AlgebraicClosure K) x) ≤ 1 →
      ∃ c : k, W.valuation (algebraMap K (AlgebraicClosure K) (x - algebraMap k K c)) < 1 := by
    intro x hx
    obtain ⟨c, hc⟩ := hres x ((hequiv.le_one_iff_le_one).mp hx)
    exact ⟨c, (hequiv.lt_one_iff_lt_one).mpr hc⟩
  have hsurj : Function.Surjective (algebraMap K (AlgebraicClosure K)) :=
    surjective_algebraMap (k := k) W.valuation O hO hmax hdiv' hconst' hres'
  exact IsAlgClosed.of_ringEquiv (AlgebraicClosure K) K
    (RingEquiv.ofBijective _ ⟨(algebraMap K (AlgebraicClosure K)).injective, hsurj⟩).symm

end Main

/-! ### The Hahn-series field

`HahnMaximal.lean` supplies the maximality, so all three hypotheses of
`isAlgClosed_of_isMaximalCongruence` are available for `Ov Γ k` as soon as `Γ` is divisible and
`k` is algebraically closed. -/

section Hahn

open HahnSeries HahnAlgClosed

/-- In a field with a valuation subring `O`, `O.valuation x = 1` exactly when `x` is a unit
of `O`. -/
theorem valuation_eq_one_iff {K : Type*} [Field K] (O : ValuationSubring K) {x : K}
    (hx : x ≠ 0) : O.valuation x = 1 ↔ x ∈ O ∧ x⁻¹ ∈ O := by
  have hne : O.valuation x ≠ 0 := by simpa using hx
  constructor
  · intro h
    refine ⟨O.mem_of_valuation_le_one x (le_of_eq h), O.mem_of_valuation_le_one _ ?_⟩
    rw [map_inv₀, h, inv_one]
  · rintro ⟨h1, h2⟩
    have e1 : O.valuation x ≤ 1 := (O.valuation_le_one_iff x).mpr h1
    have e2 : O.valuation x⁻¹ ≤ 1 := (O.valuation_le_one_iff _).mpr h2
    rw [map_inv₀] at e2
    refine le_antisymm e1 ?_
    have e3 : O.valuation x * (O.valuation x)⁻¹ ≤ O.valuation x * 1 := mul_le_mul' le_rfl e2
    rwa [mul_inv_cancel₀ hne, mul_one] at e3

variable {Γ : Type u} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {k : Type v} [Field k]

/-- Nonzero Hahn series of the same order have the same valuation. -/
theorem Ov_valuation_eq_of_order_eq {f g : HahnSeries Γ k} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : f.order = g.order) : (Ov Γ k).valuation f = (Ov Γ k).valuation g := by
  have hdiv0 : f / g ≠ 0 := div_ne_zero hf hg
  have hord : (f / g).order = 0 := by
    rw [div_eq_mul_inv, HahnMaximal.order_mul' hf (inv_ne_zero hg), HahnIndep.order_inv hg, h]
    exact add_neg_cancel _
  have hone : (Ov Γ k).valuation (f / g) = 1 := by
    refine (valuation_eq_one_iff _ hdiv0).mpr ⟨?_, ?_⟩
    · exact (HahnIndep.mem_Ov_iff_order hdiv0).mpr (le_of_eq hord.symm)
    · refine (HahnIndep.mem_Ov_iff_order (inv_ne_zero hdiv0)).mpr ?_
      rw [HahnIndep.order_inv hdiv0, hord, neg_zero]
  calc (Ov Γ k).valuation f = (Ov Γ k).valuation (f / g * g) := by rw [div_mul_cancel₀ _ hg]
    _ = (Ov Γ k).valuation (f / g) * (Ov Γ k).valuation g := map_mul _ _ _
    _ = (Ov Γ k).valuation g := by rw [hone, one_mul]

/-- Nonzero constants are units of `Ov Γ k`. -/
theorem Ov_valuation_algebraMap [IsAlgClosed k] (c : k) (hc : c ≠ 0) :
    (Ov Γ k).valuation (algebraMap k (HahnSeries Γ k) c) = 1 := by
  have hne : algebraMap k (HahnSeries Γ k) c ≠ 0 := by
    simpa using fun h => hc ((algebraMap k (HahnSeries Γ k)).injective (by simpa using h))
  refine (valuation_eq_one_iff _ hne).mpr ⟨HahnIndep.algebraMap_mem c, ?_⟩
  rw [← map_inv₀]
  exact HahnIndep.algebraMap_mem c⁻¹

/-- The residue field of `Ov Γ k` is `k`: every element of `Ov` is congruent to its constant
coefficient modulo the maximal ideal. -/
theorem Ov_exists_sub_lt_one (x : HahnSeries Γ k) (hx : (Ov Γ k).valuation x ≤ 1) :
    ∃ c : k, (Ov Γ k).valuation (x - algebraMap k (HahnSeries Γ k) c) < 1 := by
  refine ⟨x.coeff 0, ?_⟩
  set g := x - algebraMap k (HahnSeries Γ k) (x.coeff 0) with hg
  rcases eq_or_ne g 0 with h0 | h0
  · rw [h0]; simp
  have hxO : x ∈ Ov Γ k := ValuationSubring.mem_of_valuation_le_one _ x hx
  have hgO : g ∈ Ov Γ k := sub_mem hxO (HahnIndep.algebraMap_mem _)
  have hcoeff : g.coeff 0 = 0 := by
    rw [hg, HahnSeries.coeff_sub, HahnIndep.algebraMap_eq_single, HahnSeries.coeff_single_same,
      sub_self]
  have hord : (0 : Γ) < g.order := by
    refine lt_of_le_of_ne ((HahnIndep.mem_Ov_iff_order h0).mp hgO) ?_
    intro h2
    have hne : g.coeff g.order ≠ 0 := by rw [ne_eq, HahnSeries.coeff_order_eq_zero]; exact h0
    rw [← h2] at hne
    exact hne hcoeff
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  refine Or.inr fun hinv => ?_
  have hi := (HahnIndep.mem_Ov_iff_order (inv_ne_zero h0)).mp hinv
  rw [HahnIndep.order_inv h0] at hi
  exact absurd (neg_nonneg.mp hi) (not_le.mpr hord)

/-- The value group of `Ov Γ k` is `Γ`, so it is divisible when `Γ` is. -/
theorem Ov_exists_pow_valuation_eq (hΓ : ∀ (γ : Γ) (n : ℕ), n ≠ 0 → ∃ δ : Γ, n • δ = γ)
    (x : HahnSeries Γ k) (n : ℕ) (hx : x ≠ 0) (hn : n ≠ 0) :
    ∃ d : HahnSeries Γ k, (Ov Γ k).valuation d ^ n = (Ov Γ k).valuation x := by
  obtain ⟨δ, hδ⟩ := hΓ x.order n hn
  refine ⟨mono δ, ?_⟩
  rw [← map_pow, mono_pow, hδ]
  refine Ov_valuation_eq_of_order_eq (mono_ne_zero _) hx ?_
  rw [mono, HahnSeries.order_single (one_ne_zero (α := k))]

/-- **Kaplansky's theorem for Hahn series, in any characteristic.**  If the value group `Γ` is
divisible and the coefficient field `k` is algebraically closed, then `k((Γ))` is algebraically
closed.

This drops both hypotheses of `HahnAlgClosed.isAlgClosed_hahnSeries` — `CharZero k` and
`Archimedean Γ` — and it is the statement `RING_000146` needs (`Γ = ℚ`, `k = 𝔽₂ᵃˡᵍ`). -/
theorem isAlgClosed_hahnSeries_of_divisible [IsAlgClosed k]
    (hΓ : ∀ (γ : Γ) (n : ℕ), n ≠ 0 → ∃ δ : Γ, n • δ = γ) : IsAlgClosed (HahnSeries Γ k) :=
  isAlgClosed_of_isMaximalCongruence (k := k) (Ov Γ k) Ov_isMaximalCongruence
    (fun x n hx hn => Ov_exists_pow_valuation_eq hΓ x n hx hn)
    (fun c hc => Ov_valuation_algebraMap c hc) Ov_exists_sub_lt_one

/-- `ℚ` is divisible. -/
theorem rat_divisible (γ : ℚ) (n : ℕ) (hn : n ≠ 0) : ∃ δ : ℚ, n • δ = γ :=
  ⟨γ / n, by
    rw [nsmul_eq_mul, mul_div_cancel₀]
    exact_mod_cast hn⟩

/-- **`k((ℚ))` is algebraically closed** for any algebraically closed `k`, in any
characteristic. -/
instance isAlgClosed_hahnSeries_rat {k : Type v} [Field k] [IsAlgClosed k] :
    IsAlgClosed (HahnSeries ℚ k) :=
  isAlgClosed_hahnSeries_of_divisible rat_divisible

end Hahn

end KaplanskyAlgClosed
end DartLean
