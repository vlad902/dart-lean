module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Noetherian.Defs

@[expose] public section

namespace DartLean

open PowerSeries

/-! # The Hilbert basis theorem for power series over a noncommutative ring

Mathlib proves `IsNoetherianRing R⟦X⟧` from `IsNoetherianRing R` in
`Mathlib/RingTheory/PowerSeries/Ideal.lean`, but only for `[CommRing R]`, and — unlike the
polynomial case (`DartLean/Slop/Polynomial/NoetherianPolynomial.lean`) — its proof cannot be recovered for a
general ring by a centrality substitution: it goes through `IsNoetherianRing.of_prime`, i.e.
**Cohen's theorem** (a commutative ring is Noetherian as soon as every prime ideal is finitely
generated), which is a genuinely commutative fact.

This file instead formalizes the classical noncommutative argument (McConnell–Robson,
*Noncommutative Noetherian Rings*, Theorem 1.4.5, which reduces the skew power series ring
`R⟦x; σ⟧` to the skew polynomial proof of Theorem 1.2.9(iv) with the remark that "the leading
coefficient of a power series is the nonzero coefficient of the *least* power of `x` occurring").
So the polynomial notion of *degree* is replaced by the notion of **order**, and
`Ideal.leadingCoeffNth` is replaced by `orderCoeffIdeal` below: for a left ideal `I ≤ R⟦X⟧`,

  `orderCoeffIdeal I n = { coeff n f | f ∈ I, f has order ≥ n }`,

a left ideal of `R` (note `I` need only be a *left* ideal: raising the order of a member of `I` is
done by multiplying by `X` **on the left**, so unlike the polynomial argument this proof never even
needs the centrality of `X`).

McConnell–Robson's own write-up of 1.2.9(iv) proves the ACC directly, via the criterion "if
`I ⊆ I'` have the same leading-coefficient ideals at every level then `I = I'`". That criterion is
false-in-general/unavailable for power series: matching order-coefficient ideals level by level
only produces an *infinite* approximation process, and its limit lies in `I` only if `I` is
`X`-adically closed. So this file proves the stronger statement — every left ideal of `R⟦X⟧` is
finitely generated — directly, which makes the limit of that process an honest finite `R⟦X⟧`-linear
combination of the chosen generators (`mem_span_range_of_order_ge` below) rather than an
uncontrolled limit.

The shape of the argument, for `I : Ideal R⟦X⟧`:

* `orderCoeffIdeal I` is a monotone `ℕ`-indexed chain of left ideals of `R`, so it stabilizes at
  some `N` (`monotone_stabilizes_iff_noetherian`).
* Each `orderCoeffIdeal I n` is finitely generated, by a family `a n : Fin (k n) → R`; lift each
  `a n i` to a witness `G n i ∈ I` of order `≥ n` with `coeff n (G n i) = a n i`.
* Levels `n < N` are cleared by a finite induction inside `isNoetherianRing_powerSeries`: any
  `f ∈ I` differs from some `g ∈ I` of order `≥ N` by an element of the span of the `G n i`.
* Level `≥ N` is where the power series argument departs from the polynomial one: instead of an
  induction downwards on degree, the successive remainders `approx` are summed into honest power
  series coefficients `PowerSeries.mk`, giving `g = ∑ i, u i * G N i` on the nose
  (`mem_span_range_of_order_ge`).

Used by `DartLean/Slop/RingProperties/P_64/Meta.lean`'s `MP_14_P_64`. -/

variable {R : Type*}

section Semiring

variable [Semiring R]

theorem coeff_X_pow_mul_of_lt {f : R⟦X⟧} {t j : ℕ} (h : j < t) :
    coeff j ((X : R⟦X⟧) ^ t * f) = 0 := by
  rw [coeff_X_pow_mul', ite_eq_right (not_le.mpr h)]

/-- The `n`-th **order-coefficient ideal** of a left ideal `I ≤ R⟦X⟧`: the set of coefficients of
`X ^ n` in those members of `I` whose order is at least `n`. This is the power series analogue of
mathlib's `Ideal.leadingCoeffNth` for polynomials (McConnell–Robson's "`n`-th leading ideal", with
*least* rather than *greatest* surviving power of `X`). -/
def orderCoeffIdeal (I : Ideal R⟦X⟧) (n : ℕ) : Ideal R where
  carrier := {x | ∃ f ∈ I, (∀ j < n, coeff j f = 0) ∧ coeff n f = x}
  add_mem' := by
    rintro x y ⟨f, hf, hf0, rfl⟩ ⟨g, hg, hg0, rfl⟩
    exact ⟨f + g, I.add_mem hf hg, fun j hj => by simp [hf0 j hj, hg0 j hj], by simp⟩
  zero_mem' := ⟨0, I.zero_mem, fun j _ => by simp, by simp⟩
  smul_mem' c x := by
    rintro ⟨f, hf, hf0, rfl⟩
    exact ⟨C c * f, I.mul_mem_left _ hf, fun j hj => by simp [hf0 j hj], by simp⟩

theorem mem_orderCoeffIdeal {I : Ideal R⟦X⟧} {n : ℕ} {x : R} :
    x ∈ orderCoeffIdeal I n ↔ ∃ f ∈ I, (∀ j < n, coeff j f = 0) ∧ coeff n f = x :=
  Iff.rfl

/-- Multiplying a witness by `X` on the left raises its order by one, so the order-coefficient
ideals form an ascending chain. -/
theorem orderCoeffIdeal_mono (I : Ideal R⟦X⟧) : Monotone (orderCoeffIdeal I) := by
  refine monotone_nat_of_le_succ fun n x hx => ?_
  obtain ⟨f, hf, hf0, rfl⟩ := mem_orderCoeffIdeal.mp hx
  refine mem_orderCoeffIdeal.mpr ⟨X * f, I.mul_mem_left _ hf, fun j hj => ?_, ?_⟩
  · match j with
    | 0 => simp
    | j + 1 => rw [coeff_succ_X_mul]; exact hf0 j (by omega)
  · exact coeff_succ_X_mul n f

end Semiring

section Ring

variable [Ring R]

/-- A choice of coefficients writing `x` as a left-linear combination of the finite family `a`
(junk value `0` when no such expression exists). -/
noncomputable def spanCoeffs {k : ℕ} (a : Fin k → R) (x : R) : Fin k → R :=
  open Classical in
  if h : ∃ c : Fin k → R, ∑ i, c i * a i = x then h.choose else 0

theorem sum_spanCoeffs {k : ℕ} {a : Fin k → R} {x : R}
    (hx : x ∈ Submodule.span R (Set.range a)) : ∑ i, spanCoeffs a x i * a i = x := by
  have h : ∃ c : Fin k → R, ∑ i, c i * a i = x := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx
    exact ⟨c, by simpa using hc⟩
  rw [spanCoeffs, dite_eq_left h]
  exact h.choose_spec

variable {k : ℕ}

/-- One step of the approximation process of `mem_span_range_of_order_ge`: kill the coefficient of
`X ^ (N + t)` using the generators of the (stabilized) order-coefficient ideal, shifted up by
`X ^ t`. -/
noncomputable def approxStep (N : ℕ) (a : Fin k → R) (G : Fin k → R⟦X⟧) (t : ℕ) (x : R⟦X⟧) :
    R⟦X⟧ :=
  x - ∑ i, C (spanCoeffs a (coeff (N + t) x) i) * ((X : R⟦X⟧) ^ t * G i)

/-- The successive remainders of `f` under the approximation process. -/
noncomputable def approx (N : ℕ) (a : Fin k → R) (G : Fin k → R⟦X⟧) (f : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => f
  | t + 1 => approxStep N a G t (approx N a G f t)

/-- The coefficient family chosen at step `t` of the approximation process. -/
noncomputable def approxCoeff (N : ℕ) (a : Fin k → R) (G : Fin k → R⟦X⟧) (f : R⟦X⟧) (t : ℕ) :
    Fin k → R :=
  spanCoeffs a (coeff (N + t) (approx N a G f t))

theorem approx_zero (N : ℕ) (a : Fin k → R) (G : Fin k → R⟦X⟧) (f : R⟦X⟧) :
    approx N a G f 0 = f := rfl

theorem approx_succ (N : ℕ) (a : Fin k → R) (G : Fin k → R⟦X⟧) (f : R⟦X⟧) (t : ℕ) :
    approx N a G f (t + 1) =
      approx N a G f t -
        ∑ i, C (approxCoeff N a G f t i) * ((X : R⟦X⟧) ^ t * G i) := rfl

/-- **The limit step.** Suppose `G : Fin k → R⟦X⟧` is a family of members of a left ideal `I`, each
of order `≥ N`, whose `N`-th coefficients `a` generate a left ideal of `R` that contains the
`m`-th coefficient of *every* member of `I` of order `≥ m`, for every `m ≥ N`. Then every `f ∈ I`
of order `≥ N` is an `R⟦X⟧`-linear combination of the `G i`.

Concretely, the approximation process produces coefficients `c t i` with
`f = ∑ i, (mk fun t => c t i) * G i`; this is the point where power series behave *better* than
polynomials — the infinitely many correction terms assemble into honest power series. -/
theorem mem_span_range_of_order_ge {I : Ideal R⟦X⟧} {N : ℕ} {a : Fin k → R} {G : Fin k → R⟦X⟧}
    (hGI : ∀ i, G i ∈ I) (hGord : ∀ i, ∀ j < N, coeff j (G i) = 0)
    (hGa : ∀ i, coeff N (G i) = a i)
    (hstab : ∀ m, N ≤ m → ∀ x ∈ I, (∀ j < m, coeff j x = 0) →
      coeff m x ∈ Submodule.span R (Set.range a))
    {f : R⟦X⟧} (hf : f ∈ I) (hford : ∀ j < N, coeff j f = 0) :
    f ∈ Ideal.span (Set.range G) := by
  obtain ⟨h, c, hh0, hc, hhs⟩ :
      ∃ (h : ℕ → R⟦X⟧) (c : ℕ → Fin k → R), h 0 = f ∧
        (∀ t, c t = spanCoeffs a (coeff (N + t) (h t))) ∧
        (∀ t, h (t + 1) = h t - ∑ i, C (c t i) * ((X : R⟦X⟧) ^ t * G i)) :=
    ⟨approx N a G f, approxCoeff N a G f, approx_zero .., fun _ => rfl, approx_succ N a G f⟩
  -- The invariant: `h t ∈ I` and `h t` has order `≥ N + t`.
  have key : ∀ t, h t ∈ I ∧ ∀ j < N + t, coeff j (h t) = 0 := by
    intro t
    induction t with
    | zero => exact ⟨hh0 ▸ hf, by simpa [hh0] using hford⟩
    | succ t ih =>
      obtain ⟨hI, hord⟩ := ih
      have hmem : coeff (N + t) (h t) ∈ Submodule.span R (Set.range a) :=
        hstab (N + t) (Nat.le_add_right _ _) _ hI hord
      have hsum : ∑ i, c t i * a i = coeff (N + t) (h t) := by
        rw [hc t]; exact sum_spanCoeffs hmem
      refine ⟨?_, fun j hj => ?_⟩
      · rw [hhs t]
        exact I.sub_mem hI
          (Submodule.sum_mem _ fun i _ => I.mul_mem_left _ (I.mul_mem_left _ (hGI i)))
      · rw [hhs t, map_sub, map_sum]
        rcases lt_or_ge j (N + t) with hlt | hge
        · rw [hord j hlt, zero_sub, neg_eq_zero]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [coeff_C_mul]
          rcases lt_or_ge j t with h1 | h1
          · rw [coeff_X_pow_mul_of_lt h1, mul_zero]
          · rw [coeff_X_pow_mul', ite_eq_left h1, hGord i (j - t) (by omega), mul_zero]
        · have hjeq : j = N + t := by omega
          subst hjeq
          rw [sub_eq_zero, ← hsum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [coeff_C_mul, coeff_X_pow_mul', ite_eq_left (Nat.le_add_left t N), Nat.add_sub_cancel,
            hGa i]
  -- The telescoping partial sums.
  have hpart : ∀ t, f = h t + ∑ s ∈ Finset.range t, ∑ i, C (c s i) * ((X : R⟦X⟧) ^ s * G i) := by
    intro t
    induction t with
    | zero => simp [hh0]
    | succ t ih =>
      rw [Finset.sum_range_succ, hhs t]
      rw [ih]
      abel
  have hf_eq : f = ∑ i, (PowerSeries.mk fun t => c t i) * G i := by
    ext d
    have h2 : coeff d (h (d + 1)) = 0 := (key (d + 1)).2 d (by omega)
    rw [hpart (d + 1), map_add, h2, zero_add, map_sum, map_sum]
    have lhs_eq : ∀ s ∈ Finset.range (d + 1),
        coeff d (∑ i, C (c s i) * ((X : R⟦X⟧) ^ s * G i))
          = ∑ i, c s i * coeff (d - s) (G i) := by
      intro s hs
      rw [Finset.mem_range] at hs
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_C_mul, coeff_X_pow_mul', ite_eq_left (by omega)]
    rw [Finset.sum_congr rfl lhs_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun s _ => by rw [coeff_mk]
  rw [hf_eq]
  exact Submodule.sum_mem _ fun i _ =>
    Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- **The Hilbert basis theorem for power series, for a general (possibly noncommutative) ring.**
If `R` is (left) Noetherian then so is `R⟦X⟧`. -/
theorem isNoetherianRing_powerSeries [inst : IsNoetherianRing R] : IsNoetherianRing R⟦X⟧ := by
  rw [isNoetherianRing_iff, isNoetherian_def]
  intro I
  -- Generators of each order-coefficient ideal, and witnesses for them in `I`.
  have hFG : ∀ n : ℕ, ∃ (kn : ℕ) (a : Fin kn → R),
      Submodule.span R (Set.range a) = orderCoeffIdeal I n := fun n =>
    Submodule.fg_iff_exists_fin_generating_family.mp (isNoetherian_def.mp inferInstance _)
  choose k a ha using hFG
  have hw : ∀ (n : ℕ) (i : Fin (k n)), ∃ g : R⟦X⟧,
      g ∈ I ∧ (∀ j < n, coeff j g = 0) ∧ coeff n g = a n i := by
    intro n i
    have : a n i ∈ orderCoeffIdeal I n :=
      ha n ▸ Submodule.subset_span (Set.mem_range_self i)
    exact mem_orderCoeffIdeal.mp this
  choose G hGI hGord hGa using hw
  -- The order-coefficient chain stabilizes.
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance
    ⟨orderCoeffIdeal I, orderCoeffIdeal_mono I⟩
  simp only [OrderHom.coe_mk] at hN
  -- The (finite) candidate generating set.
  set T : Set R⟦X⟧ := ⋃ n ∈ Set.Iic N, Set.range (G n) with hT
  have hTfin : T.Finite := Set.Finite.biUnion (Set.finite_Iic N) fun n _ => Set.finite_range _
  have hGT : ∀ n ≤ N, ∀ i, G n i ∈ T := fun n hn i =>
    Set.mem_biUnion (Set.mem_Iic.mpr hn) (Set.mem_range_self i)
  have hTI : T ⊆ (I : Set R⟦X⟧) := by
    rintro x hx
    simp only [hT, Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨n, -, i, rfl⟩ := hx
    exact hGI n i
  have hspanle : Ideal.span T ≤ I := Ideal.span_le.mpr hTI
  -- Clearing the levels `< N`, one at a time.
  have hclear : ∀ m ≤ N, ∀ f ∈ I, ∃ g ∈ I,
      (∀ j < m, coeff j g = 0) ∧ f - g ∈ Ideal.span T := by
    intro m
    induction m with
    | zero => exact fun _ f hf => ⟨f, hf, by omega, by simp⟩
    | succ m ih =>
      intro hm f hf
      obtain ⟨g, hgI, hgord, hfg⟩ := ih (by omega) f hf
      have hmem : coeff m g ∈ orderCoeffIdeal I m := mem_orderCoeffIdeal.mpr ⟨g, hgI, hgord, rfl⟩
      have hsum : ∑ i, spanCoeffs (a m) (coeff m g) i * a m i = coeff m g :=
        sum_spanCoeffs (by rw [ha m]; exact hmem)
      refine ⟨g - ∑ i, C (spanCoeffs (a m) (coeff m g) i) * G m i,
        I.sub_mem hgI (Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left I _ (hGI m i)),
        fun j hj => ?_, ?_⟩
      · rw [map_sub, map_sum]
        rcases lt_or_ge j m with hlt | hge
        · rw [hgord j hlt, zero_sub, neg_eq_zero]
          exact Finset.sum_eq_zero fun i _ => by
            rw [coeff_C_mul, hGord m i j hlt, mul_zero]
        · have : j = m := by omega
          subst this
          rw [sub_eq_zero]
          exact hsum.symm.trans
            (Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, hGa _ i])
      · have : f - (g - ∑ i, C (spanCoeffs (a m) (coeff m g) i) * G m i)
            = (f - g) + ∑ i, C (spanCoeffs (a m) (coeff m g) i) * G m i := by abel
        rw [this]
        exact Ideal.add_mem _ hfg (Submodule.sum_mem _ fun i _ =>
          Ideal.mul_mem_left _ _ (Ideal.subset_span (hGT m (by omega) i)))
  -- Putting the two halves together.
  have hIeq : I = Ideal.span T := by
    refine le_antisymm (fun f hf => ?_) hspanle
    obtain ⟨g, hgI, hgord, hfg⟩ := hclear N le_rfl f hf
    have hg : g ∈ Ideal.span (Set.range (G N)) := by
      refine mem_span_range_of_order_ge (I := I) (hGI N) (hGord N) (hGa N) ?_ hgI hgord
      intro m hm x hx hxord
      rw [ha N, hN m hm]
      exact mem_orderCoeffIdeal.mpr ⟨x, hx, hxord, rfl⟩
    have hg' : g ∈ Ideal.span T :=
      Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact Ideal.subset_span (hGT N le_rfl i)) hg
    have : f = (f - g) + g := by abel
    rw [this]
    exact Ideal.add_mem _ hfg hg'
  rw [hIeq]
  exact Submodule.fg_span hTfin

end Ring

end DartLean
