module

public import DartLean.Slop.Rings.R_105.Def
public import DartLean.Slop.Dimension.UltrafilterOrdChain
public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.AlephOneBooleanIdeal

@[expose] public section

/-!
# `Ẑ = ∏_p ℤ_p` has infinite Krull dimension

An *infinite* product of discrete valuation rings is not one-dimensional: through a nonprincipal
ultrafilter on the index set the coordinatewise valuations combine into a nonstandard `ℕ`, whose
infinite chain of convex subgroups gives an infinite chain of primes.  This is the general
`DartLean/Slop/Dimension/UltrafilterOrdChain.lean` construction, instantiated below at an arbitrary infinite
family of `p`-adic integer rings (`R_105.ringKrullDim_pi_padicInt_eq_top`) and then at
`R_105 = ∏_{p prime} ℤ_p`.
-/

namespace DartLean

section

open Filter

namespace R_105

/-! ### Coordinate facts about `ℤ_[p]`: divisibility by `pⁿ` is a valuation bound -/

/-- `pⁿ ∣ z` says exactly `ord_p z ≥ n` (for `z ≠ 0`; note `PadicInt.valuation 0 = 0` is junk). -/
theorem pow_dvd_iff {p : ℕ} [Fact p.Prime] {n : ℕ} {z : ℤ_[p]} (hz : z ≠ 0) :
    (p : ℤ_[p]) ^ n ∣ z ↔ n ≤ z.valuation :=
  Ideal.mem_span_singleton.symm.trans (PadicInt.mem_span_pow_iff_le_valuation z hz n)

theorem cast_p_ne_zero {p : ℕ} [Fact p.Prime] : (p : ℤ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

theorem pow_dvd_pow_iff {p : ℕ} [Fact p.Prime] (a b : ℕ) :
    (p : ℤ_[p]) ^ a ∣ (p : ℤ_[p]) ^ b ↔ a ≤ b := by
  rw [pow_dvd_iff (pow_ne_zero b cast_p_ne_zero), PadicInt.valuation_pow, PadicInt.valuation_p,
    mul_one]

theorem p_not_dvd_one {p : ℕ} [Fact p.Prime] : ¬(p : ℤ_[p]) ^ 1 ∣ (1 : ℤ_[p]) := by
  intro h
  rw [show (1 : ℤ_[p]) = (p : ℤ_[p]) ^ 0 from (pow_zero _).symm, pow_dvd_pow_iff] at h
  omega

/-- **Cancellation in `ℤ_[p]`**: `ord (x * y) ≥ a + b` and `ord x < b` force `ord y ≥ a`.  This is
the `UOrd.Data.cancel` axiom at each coordinate. -/
theorem pow_dvd_cancel {p : ℕ} [Fact p.Prime] (a b : ℕ) {x y : ℤ_[p]}
    (h : (p : ℤ_[p]) ^ (a + b) ∣ x * y) (hx : ¬(p : ℤ_[p]) ^ b ∣ x) :
    (p : ℤ_[p]) ^ a ∣ y := by
  by_cases hy : y = 0
  · simp [hy]
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (dvd_zero _)
  rw [pow_dvd_iff (mul_ne_zero hx0 hy), PadicInt.valuation_mul hx0 hy] at h
  rw [pow_dvd_iff hy]
  have hb : ¬b ≤ x.valuation := fun hb => hx ((pow_dvd_iff hx0).mpr hb)
  omega

/-! ### The ultrafilter data for `∏ᵢ ℤ_[q i]` -/

variable {ι : Type*}

/-- `ord_{q i} (x i) ≥ N`, as a subset of `∏ᵢ ℤ_[q i]`. -/
def S (q : ι → ℕ) [∀ i, Fact (q i).Prime] (i : ι) (N : ℕ) : Set (∀ j : ι, ℤ_[q j]) :=
  {x | (q i : ℤ_[q i]) ^ N ∣ x i}

@[simp]
theorem mem_S {q : ι → ℕ} [∀ i, Fact (q i).Prime] {i : ι} {N : ℕ} {x : ∀ j : ι, ℤ_[q j]} :
    x ∈ S q i N ↔ (q i : ℤ_[q i]) ^ N ∣ x i := Iff.rfl

/-- The coordinatewise `q i`-adic valuations of `∏ᵢ ℤ_[q i]`, with the nonprincipal ultrafilter
`hyperfilter ι` on the index set. -/
noncomputable def data (q : ι → ℕ) [∀ i, Fact (q i).Prime] [Infinite ι] :
    UOrd.Data (∀ j : ι, ℤ_[q j]) ι where
  𝒰 := hyperfilter ι
  S := S q
  zero_mem := fun _ _ => dvd_zero _
  add_mem := fun _ _ _ _ hx hy => mem_S.mpr (dvd_add (mem_S.mp hx) (mem_S.mp hy))
  mul_mem := fun _ _ _ _ _ hx hy =>
    mem_S.mpr (by rw [pow_add]; exact mul_dvd_mul (mem_S.mp hx) (mem_S.mp hy))
  antitone := fun _ _ _ hab _ hx => mem_S.mpr (dvd_trans (pow_dvd_pow _ hab) (mem_S.mp hx))
  cancel := fun _ a b _ _ hxy hx =>
    mem_S.mpr (pow_dvd_cancel a b (mem_S.mp hxy) fun hh => hx (mem_S.mpr hh))
  one_notMem := fun _ hh => p_not_dvd_one (mem_S.mp hh)
  bdd := fun _ => Filter.mem_of_superset Filter.univ_mem fun _ _ =>
    mem_S.mpr (by rw [pow_zero]; exact one_dvd _)

@[simp]
theorem data_S (q : ι → ℕ) [∀ i, Fact (q i).Prime] [Infinite ι] : (data q).S = S q := rfl

theorem data_𝒰 (q : ι → ℕ) [∀ i, Fact (q i).Prime] [Infinite ι] :
    (data q).𝒰 = hyperfilter ι := rfl

/-! ### The chain of growth rates -/

/-- The growth rates `g k i = (q i) ^ k`. -/
def g (q : ι → ℕ) (k : ℕ) (i : ι) : ℕ := q i ^ k

/-- The separating element at level `k`: its `i`-th coordinate is `(q i) ^ ((q i) ^ (k+1))`. -/
noncomputable def sep (q : ι → ℕ) [∀ i, Fact (q i).Prime] (k : ℕ) : ∀ j : ι, ℤ_[q j] :=
  fun i => (q i : ℤ_[q i]) ^ (q i ^ (k + 1))

/-- `{i | m ≤ q i}` is cofinite when `q` is injective, hence lies in the hyperfilter. -/
theorem cofinite_ge {q : ι → ℕ} (hq : Function.Injective q) (m : ℕ) :
    {i : ι | m ≤ q i} ∈ (Filter.cofinite : Filter ι) := by
  rw [Filter.mem_cofinite]
  refine Set.Finite.subset (Set.Finite.preimage (f := q) (s := Set.Iio m)
    (fun _ _ _ _ hab => hq hab) (Set.finite_Iio m)) ?_
  intro i hi
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hi
  simpa using hi

theorem sep_mem {q : ι → ℕ} [∀ i, Fact (q i).Prime] [Infinite ι] (hq : Function.Injective q)
    (k : ℕ) : sep q k ∈ UOrd.ordIdeal (data q) (g q k) := by
  intro m
  have hlarge : {i : ι | m ≤ q i} ∈ ((data q).𝒰 : Filter ι) := by
    rw [data_𝒰]
    exact Filter.hyperfilter_le_cofinite (cofinite_ge hq m)
  refine Filter.mem_of_superset hlarge ?_
  intro i hi
  have hi' : m ≤ q i := hi
  simp only [Set.mem_ofPred_eq, data_S, mem_S, sep, g, pow_dvd_pow_iff]
  calc m * q i ^ k ≤ q i * q i ^ k := Nat.mul_le_mul_right _ hi'
    _ = q i ^ (k + 1) := by ring

theorem sep_notMem {q : ι → ℕ} [∀ i, Fact (q i).Prime] [Infinite ι] (k : ℕ) :
    sep q k ∉ UOrd.ordIdeal (data q) (g q (k + 1)) := by
  intro h
  have h2 := h 2
  have hempty : {i : ι | sep q k ∈ (data q).S i (2 * g q (k + 1) i)} = (∅ : Set ι) := by
    ext i
    simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, data_S, mem_S, sep, g,
      pow_dvd_pow_iff]
    have h1 : 1 ≤ q i ^ (k + 1) := Nat.one_le_pow _ _ (Fact.out : (q i).Prime).pos
    omega
  exact Filter.empty_notMem ((data q).𝒰 : Filter ι) (hempty ▸ h2)

/-- **An infinite product of `p`-adic integer rings, over pairwise distinct primes, has infinite
Krull dimension.**  The chain of primes is
`P_k = {x | ∀ m, ord_{q i} (x i) ≥ m · (q i)^k for 𝒰-almost all i}`, strictly decreasing in `k`
because the element with coordinates `(q i)^((q i)^(k+1))` lies in `P_k` (as `m · (q i)^k ≤
(q i)^(k+1)` for the cofinitely many `i` with `q i ≥ m`) but not in `P_{k+1}`. -/
theorem ringKrullDim_pi_padicInt_eq_top (q : ι → ℕ) [∀ i, Fact (q i).Prime] [Infinite ι]
    (hq : Function.Injective q) : ringKrullDim (∀ j : ι, ℤ_[q j]) = ⊤ :=
  UOrd.ringKrullDim_eq_top_of_ordChain (data q) (g q)
    (fun _ i => Nat.one_le_pow _ _ (Fact.out : (q i).Prime).pos)
    (fun k i => Nat.pow_le_pow_right (Fact.out : (q i).Prime).pos (Nat.le_succ k))
    fun k => ⟨sep q k, sep_mem hq k, sep_notMem k⟩

end R_105

/-- **DART records `RING_000105`'s Krull dimension as `∞`, and it is.**

`Ẑ = ∏_p ℤ_p` is an *infinite* product of one-dimensional DVRs, and unlike a finite product it does
**not** have dimension `1`: read through a nonprincipal ultrafilter `𝒰` on the set of primes, the
coordinatewise valuations take values in the nonstandard model `∏_𝒰 ℕ`, whose infinite chain of
convex subgroups pulls back to an infinite chain of prime ideals

  `P_k = {x | ∀ m, ord_p (x p) ≥ m · p^k for 𝒰-almost all p}`,   `P_0 ⊋ P_1 ⊋ P_2 ⊋ ⋯`

(strict because `x_p = p^(p^(k+1))` lies in `P_k` — as `m · p^k ≤ p^(k+1)` whenever `p ≥ m`, a
cofinite condition — but not in `P_{k+1}`).  See `DartLean/Slop/Dimension/UltrafilterOrdChain.lean` for the
general construction. -/
@[dart_ring_fact]
theorem R_105_krullDim_eq : ringClassicalKrullDim R_105 = ⊤ :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (R_105.ringKrullDim_pi_padicInt_eq_top (fun i : Nat.Primes => (i : ℕ))
    Nat.Primes.coe_nat_injective)

/-- **`#R_105 = 𝔠`** (DART `DIM_000003`): a countably infinite product of copies of rings of
cardinality `𝔠`. -/
@[dart_ring_fact]
theorem R_105_card_eq : Cardinal.mk R_105 = Cardinal.continuum :=
  mk_pi_eq_continuum (ι := Nat.Primes) (fun p : Nat.Primes => PadicInt (p : ℕ))
    (fun p => (mk_padicInt (p : ℕ)).le)

end

section

/-!
## `R_105 = Ẑ = ∏_p ℤ_p`: `gl.dim ≥ 3` (ZFC)

`x = (p)_p` is a non-zero-divisor and `Ẑ / xẐ = ∏_p 𝔽_p` carries the Boolean family of coordinate
indicators.  So `gl.dim Ẑ ≥ 3` by `three_le_globalDimension_of_family` (Osofsky's Theorem A at
`ℵ₁` plus Kaplansky's first change of rings).  The exact value `n + 2` (`2^ℵ₀ = ℵₙ`) depends on the
continuum.
-/

namespace R_105

/-- The non-zero-divisor `x = (p)_p`. -/
noncomputable def xp : R_105 := fun p ↦ ((p : ℕ) : ℤ_[(p : ℕ)])

theorem xp_mem : xp ∈ nonZeroDivisors R_105 := by
  refine mem_nonZeroDivisors_iff_right.mpr fun a ha ↦ funext fun p ↦ ?_
  have h := congrFun ha p
  change a p * ((p : ℕ) : ℤ_[(p : ℕ)]) = 0 at h
  exact (mul_eq_zero.mp h).resolve_right (Nat.cast_ne_zero.mpr p.property.ne_zero)

/-- An enumeration of infinitely many primes. -/
noncomputable def φ : ℕ ↪ Nat.Primes := Infinite.natEmbedding Nat.Primes

/-- The Boolean family: indicators of sets of primes. -/
noncomputable def ind (T : Set ℕ) : R_105 := by
  classical
  exact fun p ↦ if p ∈ φ '' T then 1 else 0

theorem ind_apply (T : Set ℕ) (p : Nat.Primes) [Decidable (p ∈ φ '' T)] :
    ind T p = if p ∈ φ '' T then 1 else 0 := by
  unfold ind; congr

theorem ind_inter (S T : Set ℕ) : ind (S ∩ T) = ind S * ind T := by
  classical
  funext p
  change ind (S ∩ T) p = ind S p * ind T p
  rw [ind_apply, ind_apply, ind_apply, Set.image_inter φ.injective]
  by_cases hS : p ∈ φ '' S <;> by_cases hT : p ∈ φ '' T <;> simp [hS, hT]

theorem ind_empty : ind ∅ = 0 := by
  classical
  funext p
  change ind ∅ p = 0
  rw [ind_apply]
  simp

theorem ind_singleton_notMem (i : ℕ) : ind {i} ∉ Ideal.span {xp} := by
  classical
  intro h
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h
  have h1 := congrFun ha (φ i)
  change a (φ i) * (((φ i : ℕ)) : ℤ_[((φ i : ℕ))]) = ind {i} (φ i) at h1
  have hm : φ i ∈ φ '' {i} := ⟨i, rfl, rfl⟩
  rw [ind_apply, ite_eq_left_of_eq_true _ _ (eq_true hm)] at h1
  exact PadicInt.p_nonunit (p := (φ i : ℕ)) (IsUnit.of_mul_eq_one_right _ h1)

end R_105

open R_105 in
/-- **`gl.dim Ẑ ≥ 3`** (ZFC). -/
theorem three_le_globalDimension_R_105 : (3 : WithBot ℕ∞) ≤ globalDimension.{0} R_105 :=
  three_le_globalDimension_of_family xp_mem ind ind_inter ind_empty
    ind_singleton_notMem

end

end DartLean
