module

public import DartLean.Slop.Rings.R_151.Coordinates
public import DartLean.Slop.Dimension.UltrafilterOrdChain
public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.AlephOneBooleanIdeal

@[expose] public section

/-!
# `𝔸_ℚ` has infinite Krull dimension

Every coordinate of the adele ring is a *field*, so the whole of DART's `krull_dim = ∞` for
`RING_000151` is a phenomenon of how infinitely many places interact.  It is seen exactly as for
`Ẑ = ∏_p ℤ_p` (`DartLean/Slop/Rings/R_105/Dimension.lean`): the coordinatewise valuations, read
through a nonprincipal ultrafilter on the set of finite places, give the nonstandard value group
`∏_𝒰 ℤ`, whose infinite chain of convex subgroups pulls back to an infinite chain of primes.  The
general construction is `DartLean/Slop/Dimension/UltrafilterOrdChain.lean`; the only extra bookkeeping for
the adeles is that an element is integral only at *cofinitely many* places, which is exactly what
`UOrd.Data.bdd` asks for (and why the ultrafilter must refine the cofinite filter).
-/

open NumberField IsDedekindDomain Filter Multiplicative

namespace DartLean

namespace R_151

/-! ### Arithmetic of `ℤᵐ⁰ = WithZero (Multiplicative ℤ)` -/

/-- Cancellation in a linearly ordered commutative group: `x * y ≤ A * B` and `B < x` give
`y ≤ A`. -/
theorem grp_cancel {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] {x y A B : G}
    (h : x * y ≤ A * B) (hx : B < x) : y ≤ A := by
  have h2 : B * y < x * y := mul_lt_mul_left hx y
  have h3 : B * y < B * A := by rw [mul_comm B A]; exact lt_of_lt_of_le h2 h
  exact le_of_lt ((mul_lt_mul_iff_left B).mp h3)

/-- Cancellation in `WithZero G`. -/
theorem wz_cancel {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    {x y A B : WithZero G} (hA : A ≠ 0) (hB : B ≠ 0) (h : x * y ≤ A * B) (hx : B < x) : y ≤ A := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact zero_le
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact absurd hx (not_lt_of_ge zero_le)
  lift x to G using hx0
  lift y to G using hy
  lift A to G using hA
  lift B to G using hB
  rw [← WithZero.coe_mul, ← WithZero.coe_mul, WithZero.coe_le_coe] at h
  rw [WithZero.coe_lt_coe] at hx
  rw [WithZero.coe_le_coe]
  exact grp_cancel h hx

/-- For `0 < θ < 1` in `ℤᵐ⁰`, the powers of `θ` decrease strictly. -/
theorem wz_pow_le {θ : WithZero (Multiplicative ℤ)} (h0 : θ ≠ 0) (h1 : θ < 1) {a b : ℕ} :
    θ ^ a ≤ θ ^ b ↔ b ≤ a := by
  lift θ to (Multiplicative ℤ) using h0
  rw [← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_le_coe]
  rw [← WithZero.coe_one, WithZero.coe_lt_coe] at h1
  have hd : Multiplicative.toAdd θ < 0 := h1
  change Multiplicative.toAdd (θ ^ a) ≤ Multiplicative.toAdd (θ ^ b) ↔ b ≤ a
  rw [show Multiplicative.toAdd (θ ^ a) = a * Multiplicative.toAdd θ by simp,
    show Multiplicative.toAdd (θ ^ b) = b * Multiplicative.toAdd θ by simp,
    mul_le_mul_right_of_neg hd]
  exact Nat.cast_le

/-! ### A uniformizer at each finite place -/

/-- The value `|π|_v = p⁻¹` of a uniformizer: `ofAdd (-1)` in `ℤᵐ⁰`. -/
noncomputable def γ : WithZero (Multiplicative ℤ) :=
  ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))

theorem γ_ne_zero : γ ≠ 0 := WithZero.coe_ne_zero

theorem γ_lt_one : γ < 1 := by
  rw [γ, ← WithZero.coe_one, WithZero.coe_lt_coe]
  change (-1 : ℤ) < 0
  norm_num

/-- A uniformizer at `v`: the valuation on `ℚ_v` is surjective onto `ℤᵐ⁰`
(`valuedAdicCompletion_surjective`), so some element has value exactly `γ`. -/
noncomputable def u (v : HeightOneSpectrum ℤ) : v.adicCompletion ℚ :=
  (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective (R := ℤ) (K := ℚ) v γ).choose

@[simp] theorem valued_u (v : HeightOneSpectrum ℤ) : Valued.v (u v) = γ :=
  (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective
    (R := ℤ) (K := ℚ) v γ).choose_spec

theorem γ_pow_le_one (n : ℕ) : γ ^ n ≤ 1 := by
  have := (wz_pow_le γ_ne_zero γ_lt_one (a := n) (b := 0)).mpr (Nat.zero_le n)
  rwa [pow_zero] at this

/-! ### The ultrafilter data on the finite adeles -/

/-- `ord_v (x v) ≥ N` (measured in multiples of `ord_v (u v)`), as a subset of `𝔸ᶠ_ℚ`. -/
def S (v : HeightOneSpectrum ℤ) (N : ℕ) : Set (FiniteAdeleRing ℤ ℚ) :=
  {x | Valued.v (x v) ≤ γ ^ N}

@[simp]
theorem mem_S {v : HeightOneSpectrum ℤ} {N : ℕ} {x : FiniteAdeleRing ℤ ℚ} :
    x ∈ S v N ↔ Valued.v (x v) ≤ γ ^ N := Iff.rfl

/-- The coordinatewise valuations of the finite adeles, with the nonprincipal ultrafilter
`hyperfilter (HeightOneSpectrum ℤ)` on the set of finite places. -/
noncomputable def data : UOrd.Data (FiniteAdeleRing ℤ ℚ) (HeightOneSpectrum ℤ) where
  𝒰 := hyperfilter (HeightOneSpectrum ℤ)
  S := S
  zero_mem := fun v N => by
    rw [mem_S, show ((0 : FiniteAdeleRing ℤ ℚ) v) = 0 from rfl, map_zero]
    exact zero_le
  add_mem := fun v N x y hx hy => by
    rw [mem_S, show ((x + y) v) = x v + y v from rfl]
    exact Valuation.map_add_le _ (mem_S.mp hx) (mem_S.mp hy)
  mul_mem := fun v a b x y hx hy => by
    rw [mem_S, show ((x * y) v) = x v * y v from rfl, map_mul, pow_add]
    exact mul_le_mul' (mem_S.mp hx) (mem_S.mp hy)
  antitone := fun v a b hab x hx =>
    mem_S.mpr (le_trans (mem_S.mp hx) ((wz_pow_le γ_ne_zero γ_lt_one).mpr hab))
  cancel := fun v a b x y hxy hx => by
    rw [mem_S] at hxy ⊢
    rw [show ((x * y) v) = x v * y v from rfl, map_mul, pow_add] at hxy
    refine wz_cancel (pow_ne_zero _ γ_ne_zero) (pow_ne_zero _ γ_ne_zero) hxy ?_
    exact lt_of_not_ge (fun hc => hx (mem_S.mpr hc))
  one_notMem := fun v => by
    rw [mem_S, show ((1 : FiniteAdeleRing ℤ ℚ) v) = 1 from rfl, map_one, pow_one]
    exact not_le_of_gt γ_lt_one
  bdd := fun r => by
    refine Filter.hyperfilter_le_cofinite ?_
    rw [Filter.mem_cofinite]
    refine Set.Finite.subset (FiniteAdeleRing.finite_valued_one_lt r) ?_
    intro v hv
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, mem_S, pow_zero, not_le] at hv
    exact hv

@[simp] theorem data_S : data.S = S := rfl

theorem data_𝒰 : data.𝒰 = hyperfilter (HeightOneSpectrum ℤ) := rfl

/-! ### The chain of growth rates -/

/-- The prime number attached to a finite place. -/
noncomputable def c (v : HeightOneSpectrum ℤ) : ℕ :=
  ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ) v : Nat.Primes) : ℕ)

theorem c_prime (v : HeightOneSpectrum ℤ) : Nat.Prime (c v) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := ℤ) v).property

theorem c_injective : Function.Injective c := fun _ _ h =>
  (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).injective (Nat.Primes.coe_nat_injective h)

/-- The growth rates `g k v = (c v) ^ k`. -/
noncomputable def g (k : ℕ) (v : HeightOneSpectrum ℤ) : ℕ := c v ^ k

/-- The separating adele at level `k`: `u v ^ ((c v) ^ (k+1))` at the place `v`.  It is integral
at *every* place, so it really is a finite adele. -/
noncomputable def sep (k : ℕ) : FiniteAdeleRing ℤ ℚ :=
  ⟨fun v => u v ^ (c v ^ (k + 1)), Filter.Eventually.of_forall fun v => by
    rw [SetLike.mem_coe, IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, map_pow,
      valued_u]
    exact γ_pow_le_one _⟩

@[simp] theorem sep_apply (k : ℕ) (v : HeightOneSpectrum ℤ) :
    sep k v = u v ^ (c v ^ (k + 1)) := rfl

theorem cofinite_ge (m : ℕ) :
    {v : HeightOneSpectrum ℤ | m ≤ c v} ∈ (Filter.cofinite : Filter (HeightOneSpectrum ℤ)) := by
  rw [Filter.mem_cofinite]
  refine Set.Finite.subset (Set.Finite.preimage (f := c) (s := Set.Iio m)
    (fun _ _ _ _ hab => c_injective hab) (Set.finite_Iio m)) ?_
  intro v hv
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hv
  simpa using hv

theorem sep_mem (k : ℕ) : sep k ∈ UOrd.ordIdeal data (g k) := by
  intro m
  have hlarge : {v : HeightOneSpectrum ℤ | m ≤ c v} ∈ (data.𝒰 : Filter (HeightOneSpectrum ℤ)) := by
    rw [data_𝒰]
    exact Filter.hyperfilter_le_cofinite (cofinite_ge m)
  refine Filter.mem_of_superset hlarge ?_
  intro v hv
  have hv' : m ≤ c v := hv
  simp only [Set.mem_ofPred_eq, data_S, mem_S, sep_apply, map_pow, g]
  rw [valued_u, wz_pow_le γ_ne_zero γ_lt_one]
  calc m * c v ^ k ≤ c v * c v ^ k := Nat.mul_le_mul_right _ hv'
    _ = c v ^ (k + 1) := by ring

theorem sep_notMem (k : ℕ) : sep k ∉ UOrd.ordIdeal data (g (k + 1)) := by
  intro h
  have h2 := h 2
  have hempty : {v : HeightOneSpectrum ℤ | sep k ∈ data.S v (2 * g (k + 1) v)} =
      (∅ : Set (HeightOneSpectrum ℤ)) := by
    ext v
    simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, data_S, mem_S, sep_apply,
      map_pow, g]
    rw [valued_u, wz_pow_le γ_ne_zero γ_lt_one]
    have h1 : 1 ≤ c v ^ (k + 1) := Nat.one_le_pow _ _ (c_prime v).pos
    omega
  exact Filter.empty_notMem (data.𝒰 : Filter (HeightOneSpectrum ℤ)) (hempty ▸ h2)

/-- **The finite adele ring of `ℚ` has infinite Krull dimension.** -/
theorem ringKrullDim_finiteAdeleRing : ringKrullDim (FiniteAdeleRing ℤ ℚ) = ⊤ :=
  UOrd.ringKrullDim_eq_top_of_ordChain data g
    (fun _ v => Nat.one_le_pow _ _ (c_prime v).pos)
    (fun k v => Nat.pow_le_pow_right (c_prime v).pos (Nat.le_succ k))
    fun k => ⟨sep k, sep_mem k, sep_notMem k⟩

end R_151

/-- **DART records `RING_000151`'s Krull dimension as `∞`, and it is.**

`𝔸_ℚ = InfiniteAdeleRing ℚ × 𝔸ᶠ_ℚ` and the second projection is surjective, so it is enough to
find arbitrarily long chains of primes in the finite adeles `𝔸ᶠ_ℚ = ∏'_p ℚ_p` (the infinite factor
is a finite product of fields and contributes nothing).  Each coordinate `ℚ_p` is a *field*, so no
chain is visible at any single place; but through a nonprincipal ultrafilter `𝒰` on the places the
valuations `ord_p` combine into a nonstandard `ℤ`, and

  `P_k = {x | ∀ m, ord_p (x p) ≥ m · p^k for 𝒰-almost all p}`,   `P_0 ⊋ P_1 ⊋ P_2 ⊋ ⋯`

is an infinite chain of primes (strict because the adele with `p`-th coordinate `π_p^(p^(k+1))`
lies in `P_k` but not in `P_{k+1}`).  Note the ultrafilter must refine the cofinite filter: that is
what makes `P_k` closed under multiplication by an arbitrary adele, which is integral only at
cofinitely many places.  See `DartLean/Slop/Dimension/UltrafilterOrdChain.lean`. -/
@[dart_ring_fact]
theorem R_151_krullDim_eq : ringClassicalKrullDim R_151 = ⊤ := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine le_antisymm le_top ?_
  have hsurj : Function.Surjective
      (RingHom.snd (InfiniteAdeleRing ℚ) (FiniteAdeleRing ℤ ℚ)) := fun b => ⟨(0, b), rfl⟩
  have hle := ringKrullDim_le_of_surjective _ hsurj
  rw [R_151.ringKrullDim_finiteAdeleRing] at hle
  rwa [ringKrullDim_eq_of_ringEquiv R_151.equiv]

/-- Every completion `ℚ_v` of `ℚ` at a finite place has cardinality `𝔠` (`ℚ_v ≅ ℚ_p`). -/
theorem R_151.mk_adicCompletion (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    Cardinal.mk (v.adicCompletion ℚ) = Cardinal.continuum := by
  rw [(Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toEquiv.cardinal_eq]
  have : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
  exact mk_padic _

/-- **`RING_000151` has cardinality `𝔠`** (`DIM_000003`).  `𝔸_ℚ` embeds in
`∏_{v ∣ ∞} ℚ_v × ∏_p ℚ_p`, a countable product of fields of cardinality at most `𝔠`, and contains
a copy of each `ℚ_p`. -/
@[dart_ring_fact]
theorem R_151_card_eq : Cardinal.mk R_151 = Cardinal.continuum := by
  rw [R_151.equiv.toEquiv.cardinal_eq]
  refine le_antisymm ?_ ?_
  · rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    have hinf : Cardinal.mk (InfiniteAdeleRing ℚ) ≤ Cardinal.continuum :=
      mk_pi_le_continuum _ fun v =>
        (Cardinal.mk_le_of_injective (InfinitePlace.Completion.extensionEmbedding v).injective).trans
          Cardinal.mk_complex.le
    have : Countable (IsDedekindDomain.HeightOneSpectrum ℤ) :=
      Countable.of_equiv _ (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm
    have hfin : Cardinal.mk (FiniteAdeleRing ℤ ℚ) ≤ Cardinal.continuum :=
      (Cardinal.mk_le_of_injective (f := fun x : FiniteAdeleRing ℤ ℚ =>
        fun v : IsDedekindDomain.HeightOneSpectrum ℤ => x v) fun x y h =>
          Subtype.ext (funext fun v => congrFun h v)).trans
        (mk_pi_le_continuum _ fun v => (R_151.mk_adicCompletion v).le)
    exact Cardinal.mul_le_of_le Cardinal.aleph0_le_continuum hinf hfin
  · obtain ⟨v⟩ := (inferInstance : Nonempty (IsDedekindDomain.HeightOneSpectrum ℤ))
    rw [← R_151.mk_adicCompletion v]
    classical
    refine Cardinal.mk_le_of_injective (f := fun c => ((0 : InfiniteAdeleRing ℚ), R_151.fsingle v c))
      fun c d h => ?_
    have := congrArg (fun x : R_151.AB => x.2 v) h
    simpa using this

section

/-!
## `R_151 = 𝔸_ℚ`: `gl.dim ≥ 3` (ZFC)

`x = (1; ϖ_v)_v` (a uniformizer at every finite place) is a non-zero-divisor of `𝔸_ℚ`, and
`𝔸_ℚ / x𝔸_ℚ ≅ ∏_p 𝔽_p / ⊕_p 𝔽_p`.  Partition the finite places into infinitely many infinite
sets `N_k`; the finite adeles `χ_{⋃_{k ∈ T} N_k}` form a Boolean family whose singletons
`χ_{N_k}` avoid `x𝔸_ℚ` (a preimage would be `ϖ_v⁻¹`, non-integral, at the infinitely many
`v ∈ N_k`).  So `gl.dim 𝔸_ℚ ≥ 3` by `three_le_globalDimension_of_family` (Osofsky's Theorem A at
`ℵ₁` plus Kaplansky's first change of rings).  The exact value `n + 2` (`2^ℵ₀ = ℵₙ`) depends on
the continuum.
-/

open NumberField IsDedekindDomain

namespace R_151

open R_151

/-- The uniformizers, as a finite adele (integral everywhere). -/
noncomputable def xf : FiniteAdeleRing ℤ ℚ :=
  ⟨fun v ↦ u v, Filter.Eventually.of_forall fun v ↦ by
    rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers, valued_u]
    exact γ_lt_one.le⟩

/-- `x = (1; ϖ_v)_v`. -/
noncomputable def x : AB := (1, xf)

theorem u_ne_zero (v : HeightOneSpectrum ℤ) : u v ≠ 0 := fun h ↦ γ_ne_zero (by
  rw [← valued_u v, h, map_zero])

theorem x_mem : x ∈ nonZeroDivisors AB := by
  refine mem_nonZeroDivisors_iff_right.mpr fun a ha ↦ ?_
  have h1 : a.1 * 1 = 0 := congrArg Prod.fst ha
  have h2 : a.2 * xf = 0 := congrArg Prod.snd ha
  refine Prod.ext (by simpa using h1) (Subtype.ext (funext fun v ↦ ?_))
  have := congrArg (fun z : FiniteAdeleRing ℤ ℚ ↦ z v) h2
  change a.2 v * u v = 0 at this
  exact (mul_eq_zero.mp this).resolve_right (u_ne_zero v)

/-- A bijection of the finite places with `ℕ × ℕ`; the first coordinate partitions them into
infinitely many infinite sets. -/
noncomputable def pl : HeightOneSpectrum ℤ ≃ ℕ × ℕ := by
  have : Countable (HeightOneSpectrum ℤ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).injective.countable
  exact Classical.choice (nonempty_equiv_of_countable)

open scoped Classical in
/-- The finite adele `χ_{⋃_{k ∈ T} N_k}`. -/
noncomputable def ef (T : Set ℕ) : FiniteAdeleRing ℤ ℚ :=
  ⟨fun v ↦ if (pl v).1 ∈ T then 1 else 0, Filter.Eventually.of_forall fun v ↦ by
    dsimp only
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _⟩

open scoped Classical in
theorem ef_apply (T : Set ℕ) (v : HeightOneSpectrum ℤ) :
    ef T v = if (pl v).1 ∈ T then 1 else 0 := rfl

/-- The Boolean family `(0; χ_{⋃_{k ∈ T} N_k})`. -/
noncomputable def e (T : Set ℕ) : AB := (0, ef T)

open scoped Classical in
theorem e_inter (S T : Set ℕ) : e (S ∩ T) = e S * e T := by
  refine Prod.ext (by simp [e]) (Subtype.ext (funext fun v ↦ ?_))
  change ef (S ∩ T) v = ef S v * ef T v
  rw [ef_apply, ef_apply, ef_apply]
  by_cases hS : (pl v).1 ∈ S <;> by_cases hT : (pl v).1 ∈ T <;> simp [hS, hT]

open scoped Classical in
theorem e_empty : e ∅ = 0 := by
  refine Prod.ext rfl (Subtype.ext (funext fun v ↦ ?_))
  change ef ∅ v = 0
  rw [ef_apply]
  simp

open scoped Classical in
theorem e_singleton_notMem (i : ℕ) : e {i} ∉ Ideal.span {x} := by
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have hfin : {v : HeightOneSpectrum ℤ | 1 < Valued.v (c.2 v)}.Finite :=
    FiniteAdeleRing.finite_valued_one_lt c.2
  have hinf : {v : HeightOneSpectrum ℤ | (pl v).1 = i}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ pl.symm (i, n))
      (fun a b h ↦ by simpa using h) (fun n ↦ by simp)
  refine hinf (hfin.subset fun v hv ↦ ?_)
  have hv1 : (pl v).1 = i := hv
  have hcv := congrArg (fun z : FiniteAdeleRing ℤ ℚ ↦ z v) (congrArg Prod.snd hc)
  change c.2 v * u v = ef {i} v at hcv
  rw [ef_apply, ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hv1))] at hcv
  have hval := congrArg Valued.v hcv
  rw [map_mul, valued_u, map_one] at hval
  change 1 < Valued.v (c.2 v)
  by_contra hle
  have : Valued.v (c.2 v) * γ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left' (not_lt.mp hle)) γ_lt_one
  exact absurd hval this.ne

end R_151

open R_151 in
/-- **`gl.dim 𝔸_ℚ ≥ 3`** (ZFC). -/
theorem three_le_globalDimension_R_151 : (3 : WithBot ℕ∞) ≤ globalDimension.{0} R_151 := by
  rw [globalDimension_eq_of_ringEquiv R_151.equiv]
  exact three_le_globalDimension_of_family x_mem e e_inter e_empty e_singleton_notMem

end

end DartLean
