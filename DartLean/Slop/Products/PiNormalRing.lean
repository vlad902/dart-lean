module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

universe u

namespace DartLean

/-!
# Normal rings are stable under **arbitrary** products

A commutative ring `R` is *normal* (Stacks [037B](https://stacks.math.columbia.edu/tag/037B)) when
`R_𝔭` is an integrally closed domain for every prime `𝔭`.  This file proves that normality is
preserved by products over an arbitrary index type — the `MP_6` half of DART's `PROP_000118`.

The obvious route (`Spec` of a product is the disjoint union of the `Spec`s) only works for
**finite** products: an infinite product acquires "residual" primes coming from non-principal
ultrafilters on the index set, at which the local ring is a localization of an *ultraproduct*
`∏ᵢRᵢ/𝒰` rather than of any single factor.  Rather than build ultraproducts and Łoś's theorem,
this file goes around the model theory by *hand-axiomatizing* normality:

> **`normal_iff`** — `R` is normal **iff** the following two elementwise conditions hold.
>
> * (`LocDomainElt`) for all `a b` with `ab = 0` there are `u v` with `u + v = 1`, `ua = 0`, `vb = 0`;
> * (`LocIntClosedElt`) whenever `αⁿ + ∑_{j<n} cⱼ αʲ βⁿ⁻ʲ = 0` with `n ≥ 1`, there are `u v z` with
>   `u + v = 1`, `uα = zβ` and `vβ = 0`.

The first says the annihilators `Ann(a)`, `Ann(b)` of a zero-divisor pair are comaximal — exactly
"`R_𝔭` is a domain at every `𝔭`"; the second says the colon ideal `(βR : α)` and `Ann(β)` are
comaximal — exactly "if `α/β` is integral over `R_𝔭` then `β ∣ α` in `R_𝔭`, at every `𝔭`".  These
are *first-order `∀∃` sentences with no existential quantification over ideals*, so they transfer
to an arbitrary product by a single coordinatewise `Classical.choice` (`locDomainElt_pi`,
`locIntClosedElt_pi`) — no bound on the index type, no chain condition, no `∑ eᵢ = 1`.

(This is a hands-on substitute for the model-theoretic argument: "integrally closed domain" is
axiomatizable by one sentence per degree, and the two schemas above are precisely the
*localization-free* form of those axioms, which happen to be preserved by direct products.  The
same trick will work for any DART property with a similar `∀𝔭`-local, finitely-axiomatizable
shape.)
-/

namespace NormalElt

open Finset

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The homogeneous integral equation `αⁿ + ∑_{j<n} cⱼ·αʲ·βⁿ⁻ʲ = 0`.

For `β` a nonzerodivisor this says that `α/β` is a root of the monic polynomial
`Xⁿ + ∑_{j<n} cⱼXʲ`. -/
def IntEq (n : ℕ) (c : ℕ → R) (α β : R) : Prop :=
  α ^ n + ∑ j ∈ Finset.range n, c j * α ^ j * β ^ (n - j) = 0

theorem intEq_def (n : ℕ) (c : ℕ → R) (α β : R) :
    IntEq n c α β ↔ α ^ n + ∑ j ∈ Finset.range n, c j * α ^ j * β ^ (n - j) = 0 := Iff.rfl

/-- `IntEq` is homogeneous of degree `n` in `(α, β)`: it survives scaling both by `t`. -/
theorem IntEq.homog {n : ℕ} {c : ℕ → R} {α β : R} (h : IntEq n c α β) (t : R) :
    IntEq n c (t * α) (t * β) := by
  rw [intEq_def] at h ⊢
  have key : ∀ j ∈ Finset.range n, c j * (t * α) ^ j * (t * β) ^ (n - j)
      = t ^ n * (c j * α ^ j * β ^ (n - j)) := by
    intro j hj
    have hj' : j ≤ n := (Finset.mem_range.mp hj).le
    have ht : t ^ j * t ^ (n - j) = t ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hj']
    rw [mul_pow, mul_pow]
    calc c j * (t ^ j * α ^ j) * (t ^ (n - j) * β ^ (n - j))
        = t ^ j * t ^ (n - j) * (c j * α ^ j * β ^ (n - j)) := by ring
      _ = _ := by rw [ht]
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_pow, ← mul_add, h, mul_zero]

/-- Clearing one denominator: if `t` kills the value of the integral expression, then the
*numerator* `t·α` satisfies a new integral equation with the same `β` and rescaled coefficients.
Used twice — once to clear the denominators of the coefficients, once to descend an equation
that only holds after localization back to the base ring. -/
theorem IntEq.scale {n : ℕ} (hn : 0 < n) {c : ℕ → R} {α β t : R}
    (h : t * (α ^ n + ∑ j ∈ Finset.range n, c j * α ^ j * β ^ (n - j)) = 0) :
    IntEq n (fun j => t ^ (n - j) * c j) (t * α) β := by
  rw [intEq_def]
  have key : ∀ j ∈ Finset.range n, t ^ (n - j) * c j * (t * α) ^ j * β ^ (n - j)
      = t ^ n * (c j * α ^ j * β ^ (n - j)) := by
    intro j hj
    have hj' : j ≤ n := (Finset.mem_range.mp hj).le
    have ht : t ^ (n - j) * t ^ j = t ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hj']
    rw [mul_pow]
    calc t ^ (n - j) * c j * (t ^ j * α ^ j) * β ^ (n - j)
        = t ^ (n - j) * t ^ j * (c j * α ^ j * β ^ (n - j)) := by ring
      _ = _ := by rw [ht]
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_pow, ← mul_add]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, mul_assoc, h, mul_zero]

/-- `IntEq` transports along a ring hom (and, read right-to-left, characterizes when the
transported equation holds). -/
theorem IntEq.map_iff (f : R →+* S) {n : ℕ} {c : ℕ → R} {α β : R} :
    IntEq n (fun j => f (c j)) (f α) (f β) ↔
      f (α ^ n + ∑ j ∈ Finset.range n, c j * α ^ j * β ^ (n - j)) = 0 := by
  rw [intEq_def]
  simp

theorem IntEq.map (f : R →+* S) {n : ℕ} {c : ℕ → R} {α β : R} (h : IntEq n c α β) :
    IntEq n (fun j => f (c j)) (f α) (f β) :=
  (IntEq.map_iff f).mpr (by rw [(intEq_def n c α β).mp h, map_zero])

/-! ## The two elementwise conditions -/

/-- Elementwise form of "`R_𝔭` is a domain for every prime `𝔭`": the annihilators of a
zero-divisor pair are comaximal. -/
def LocDomainElt (R : Type*) [CommRing R] : Prop :=
  ∀ a b : R, a * b = 0 → ∃ u v : R, u + v = 1 ∧ u * a = 0 ∧ v * b = 0

/-- Elementwise form of "`R_𝔭` is integrally closed for every prime `𝔭`": whenever `α/β` is
"integral over `R`" in the homogeneous sense, the colon ideal `(βR : α)` and `Ann β` are
comaximal. -/
def LocIntClosedElt (R : Type*) [CommRing R] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (c : ℕ → R) (α β : R), IntEq n c α β →
    ∃ u v z : R, u + v = 1 ∧ u * α = z * β ∧ v * β = 0

/-! ### Arbitrary products: the whole point

Both conditions are `∀∃` with no reference to the ideal lattice, so a coordinatewise
`Classical.choice` proves them for `∏ᵢ Rᵢ` over **any** index type. -/

theorem locDomainElt_pi {ι : Type*} {T : ι → Type*} [∀ i, CommRing (T i)]
    (h : ∀ i, LocDomainElt (T i)) : LocDomainElt (∀ i, T i) := by
  classical
  intro a b hab
  have hab' : ∀ i, a i * b i = 0 := fun i => congrFun hab i
  choose u v huv hu hv using fun i => h i (a i) (b i) (hab' i)
  exact ⟨u, v, funext huv, funext hu, funext hv⟩

theorem locIntClosedElt_pi {ι : Type*} {T : ι → Type*} [∀ i, CommRing (T i)]
    (h : ∀ i, LocIntClosedElt (T i)) : LocIntClosedElt (∀ i, T i) := by
  classical
  intro n hn c α β hEq
  have hEq' : ∀ i, IntEq n (fun j => c j i) (α i) (β i) := by
    intro i
    have := congrFun hEq i
    rw [intEq_def]
    simpa using this
  choose u v z huv hu hv using fun i => h i n hn (fun j => c j i) (α i) (β i) (hEq' i)
  exact ⟨u, v, z, funext huv, funext hu, funext hv⟩

/-! ## Bridging `IntEq` with `IsIntegral` over a fraction field -/

section Bridge

variable {A : Type*} [CommRing A] [IsDomain A] {K : Type*} [Field K] [Algebra A K]
  [IsFractionRing A K]

omit [IsDomain A] [IsFractionRing A K] in
/-- The single algebraic identity behind both directions of the bridge: multiplying a monic
equation for `x = a/b` by `bⁿ` homogenizes it. -/
theorem key_mul {x : K} {a b : A} (hbx : algebraMap A K b * x = algebraMap A K a) (n : ℕ)
    (c : ℕ → A) :
    algebraMap A K b ^ n * (x ^ n + ∑ j ∈ Finset.range n, algebraMap A K (c j) * x ^ j)
      = algebraMap A K (a ^ n + ∑ j ∈ Finset.range n, c j * a ^ j * b ^ (n - j)) := by
  rw [mul_add, Finset.mul_sum, map_add, map_pow, map_sum]
  congr 1
  · rw [← mul_pow, hbx]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := (Finset.mem_range.mp hj).le
    have hb : algebraMap A K b ^ n = algebraMap A K b ^ (n - j) * algebraMap A K b ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj']
    rw [hb]
    simp only [map_mul, map_pow]
    rw [← hbx]
    ring

omit [IsDomain A] in
theorem isIntegral_div_of_intEq {a b : A} (hb : b ≠ 0) {n : ℕ} {c : ℕ → A}
    (h : IntEq n c a b) :
    IsIntegral A (algebraMap A K a / algebraMap A K b) := by
  classical
  have hb' : algebraMap A K b ≠ 0 := fun h0 =>
    hb (IsFractionRing.injective A K (by rw [h0, map_zero]))
  set x : K := algebraMap A K a / algebraMap A K b with hxdef
  have hbx : algebraMap A K b * x = algebraMap A K a := by
    rw [hxdef]; field_simp
  have hdeg : (∑ j ∈ Finset.range n, Polynomial.C (c j) * Polynomial.X ^ j).degree
      < (n : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff ?_).mpr fun j hj => ?_
    · exact bot_lt_iff_ne_bot.mpr (by simp)
    · refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
      exact_mod_cast Finset.mem_range.mp hj
  refine ⟨Polynomial.X ^ n + ∑ j ∈ Finset.range n, Polynomial.C (c j) * Polynomial.X ^ j,
    Polynomial.monic_X_pow_add hdeg, ?_⟩
  have haeval : Polynomial.aeval x
        (Polynomial.X ^ n + ∑ j ∈ Finset.range n, Polynomial.C (c j) * Polynomial.X ^ j)
      = x ^ n + ∑ j ∈ Finset.range n, algebraMap A K (c j) * x ^ j := by
    simp
  have hkey := key_mul (K := K) hbx n c
  rw [← haeval] at hkey
  rw [intEq_def] at h
  rw [h, map_zero] at hkey
  have hz := (mul_eq_zero.mp hkey).resolve_left (pow_ne_zero _ hb')
  rwa [Polynomial.aeval_def] at hz

omit [IsDomain A] in
theorem exists_intEq_of_isIntegral {a b : A} (hb : b ≠ 0)
    (h : IsIntegral A (algebraMap A K a / algebraMap A K b)) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : ℕ → A, IntEq n c a b := by
  classical
  have hb' : algebraMap A K b ≠ 0 := fun h0 =>
    hb (IsFractionRing.injective A K (by rw [h0, map_zero]))
  set x : K := algebraMap A K a / algebraMap A K b with hxdef
  have hbx : algebraMap A K b * x = algebraMap A K a := by
    rw [hxdef]; field_simp
  obtain ⟨f, hmon, hroot⟩ := h
  have hn : 0 < f.natDegree := by
    rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
    · exfalso
      rw [Polynomial.eq_one_of_monic_natDegree_zero hmon h0] at hroot
      simp at hroot
    · exact h0
  refine ⟨f.natDegree, hn, fun j => f.coeff j, ?_⟩
  have haeval : Polynomial.aeval x f
      = x ^ f.natDegree
        + ∑ j ∈ Finset.range f.natDegree, algebraMap A K (f.coeff j) * x ^ j := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, one_smul,
      add_comm]
    simp [Algebra.smul_def]
  have hz : Polynomial.aeval x f = 0 := by rwa [Polynomial.aeval_def]
  have := key_mul (K := K) hbx f.natDegree (fun j => f.coeff j)
  rw [← haeval, hz, mul_zero] at this
  rw [intEq_def]
  exact IsFractionRing.injective A K (by rw [this.symm, map_zero])

end Bridge

/-! ## The characterization -/

/-- The colon ideal `(βR : α) = {u | u * α ∈ βR}`. -/
def colonIdeal (α β : R) : Ideal R where
  carrier := {u | ∃ z, u * α = z * β}
  add_mem' := by
    rintro x y ⟨zx, hzx⟩ ⟨zy, hzy⟩
    exact ⟨zx + zy, by rw [add_mul, hzx, hzy, add_mul]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c x ⟨z, hz⟩
    exact ⟨c * z, by rw [smul_eq_mul, mul_assoc, hz, mul_assoc]⟩

@[simp] theorem mem_colonIdeal {α β u : R} : u ∈ colonIdeal α β ↔ ∃ z, u * α = z * β := Iff.rfl

/-- The predicate DART's `PROP_000118` ("normal") unfolds to. -/
def NormalPred (R : Type*) [CommRing R] : Prop :=
  ∀ (p : Ideal R) [p.IsPrime],
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)

/-! ### Normal ⟹ elementwise -/

theorem locDomainElt_of_normal (h : NormalPred R) : LocDomainElt R := by
  intro a b hab
  have htop : Ideal.torsionOf R R a ⊔ Ideal.torsionOf R R b = ⊤ := by
    by_contra hI
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
    have : m.IsPrime := hm.isPrime
    obtain ⟨hdom, -⟩ := h m
    have := hdom
    have hprod : algebraMap R (Localization.AtPrime m) a
        * algebraMap R (Localization.AtPrime m) b = 0 := by
      rw [← map_mul, hab, map_zero]
    rcases mul_eq_zero.mp hprod with h1 | h1
    · obtain ⟨⟨s, hs⟩, hs2⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ _).mp h1
      exact hs (hIm (Ideal.mem_sup_left (show s ∈ Ideal.torsionOf R R a from hs2)))
    · obtain ⟨⟨s, hs⟩, hs2⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ _).mp h1
      exact hs (hIm (Ideal.mem_sup_right (show s ∈ Ideal.torsionOf R R b from hs2)))
  obtain ⟨u, hu, v, hv, huv⟩ :=
    Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ Ideal.torsionOf R R a ⊔ Ideal.torsionOf R R b)
  exact ⟨u, v, huv, hu, hv⟩

theorem locIntClosedElt_of_normal (h : NormalPred R) : LocIntClosedElt R := by
  intro n hn c α β hEq
  have htop : colonIdeal α β ⊔ Ideal.torsionOf R R β = ⊤ := by
    by_contra hJ
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal _ hJ
    have : m.IsPrime := hm.isPrime
    obtain ⟨hdom, hic⟩ := h m
    have := hdom
    have := hic
    have hb0 : algebraMap R (Localization.AtPrime m) β ≠ 0 := by
      intro h0
      obtain ⟨⟨s, hs⟩, hs2⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ _).mp h0
      exact hs (hJm (Ideal.mem_sup_right (show s ∈ Ideal.torsionOf R R β from hs2)))
    have hEqA : IntEq n (fun j => algebraMap R (Localization.AtPrime m) (c j))
        (algebraMap R (Localization.AtPrime m) α)
        (algebraMap R (Localization.AtPrime m) β) := hEq.map _
    have hint : IsIntegral (Localization.AtPrime m)
        (algebraMap (Localization.AtPrime m) (FractionRing (Localization.AtPrime m))
            (algebraMap R (Localization.AtPrime m) α)
          / algebraMap (Localization.AtPrime m) (FractionRing (Localization.AtPrime m))
            (algebraMap R (Localization.AtPrime m) β)) :=
      isIntegral_div_of_intEq hb0 hEqA
    obtain ⟨y, hy⟩ :=
      (isIntegrallyClosed_iff (FractionRing (Localization.AtPrime m))).mp hic hint
    have hb' : algebraMap (Localization.AtPrime m) (FractionRing (Localization.AtPrime m))
        (algebraMap R (Localization.AtPrime m) β) ≠ 0 := fun h0 =>
      hb0 (IsFractionRing.injective (Localization.AtPrime m)
        (FractionRing (Localization.AtPrime m)) (by rw [h0, map_zero]))
    have hdvd : algebraMap R (Localization.AtPrime m) α
        = algebraMap R (Localization.AtPrime m) β * y := by
      apply IsFractionRing.injective (Localization.AtPrime m)
        (FractionRing (Localization.AtPrime m))
      rw [map_mul, hy]
      field_simp
    obtain ⟨⟨z, s, hs⟩, hzs⟩ := IsLocalization.mk'_surjective m.primeCompl y
    rw [← hzs] at hdvd
    have hmul : algebraMap R (Localization.AtPrime m) (α * s)
        = algebraMap R (Localization.AtPrime m) (β * z) := by
      rw [map_mul, map_mul, hdvd, mul_assoc,
        IsLocalization.mk'_spec (Localization.AtPrime m) z ⟨s, hs⟩]
    have hsub : algebraMap R (Localization.AtPrime m) (α * s - β * z) = 0 := by
      rw [map_sub, hmul, sub_self]
    obtain ⟨⟨w, hw⟩, hw2⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ _).mp hsub
    have hmem : w * s ∈ colonIdeal α β := ⟨w * z, by linear_combination hw2⟩
    exact (m.primeCompl.mul_mem hw hs) (hJm (Ideal.mem_sup_left hmem))
  obtain ⟨u, hu, v, hv, huv⟩ :=
    Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ colonIdeal α β ⊔ Ideal.torsionOf R R β)
  obtain ⟨z, hz⟩ := hu
  exact ⟨u, v, z, huv, hz, hv⟩

/-- Coefficient functions agreeing on `range n` give the same integral equation. -/
theorem IntEq.congr_coeff {n : ℕ} {c c' : ℕ → R} {α β : R}
    (hcc : ∀ j ∈ Finset.range n, c j = c' j) (h : IntEq n c α β) : IntEq n c' α β := by
  rw [intEq_def] at h ⊢
  rw [Finset.sum_congr rfl (fun j hj => by rw [← hcc j hj] :
    ∀ j ∈ Finset.range n, c' j * α ^ j * β ^ (n - j) = c j * α ^ j * β ^ (n - j))]
  exact h

/-! ### Elementwise ⟹ normal -/

/-- `LocDomainElt` makes every localization at a prime a domain. -/
theorem isDomain_localization (hd : LocDomainElt R) (P : Ideal R) [hP : P.IsPrime] :
    IsDomain (Localization.AtPrime P) := by
  have hnzd : NoZeroDivisors (Localization.AtPrime P) := by
    constructor
    intro x y hxy
    obtain ⟨⟨α, s⟩, hx1⟩ := IsLocalization.mk'_surjective P.primeCompl x
    obtain ⟨⟨β, t⟩, hy1⟩ := IsLocalization.mk'_surjective P.primeCompl y
    simp only [] at hx1 hy1
    subst hx1
    subst hy1
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at hxy
    obtain ⟨⟨m, hm⟩, hm2⟩ := hxy
    obtain ⟨u, v, huv, hu, hv⟩ := hd (m * α) β (by linear_combination hm2)
    by_cases hup : u ∈ P
    · have hvp : v ∉ P := by
        intro hvp
        exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr (huv ▸ P.add_mem hup hvp))
      right
      rw [IsLocalization.mk'_eq_zero_iff]
      exact ⟨⟨v, hvp⟩, hv⟩
    · left
      rw [IsLocalization.mk'_eq_zero_iff]
      exact ⟨⟨u * m, P.primeCompl.mul_mem hup hm⟩, by linear_combination hu⟩
  exact NoZeroDivisors.to_isDomain _

/-- The heart of the argument: in a localization `A` of `R` at a prime, `LocIntClosedElt R`
forces the divisibility that integral closedness asks for.  Three denominator-clearing steps:
`IntEq.homog` puts `a` and `b` over a common denominator, `IntEq.scale` clears the denominators
of the coefficients, and `IntEq.scale` again descends the resulting equation from `A` to `R`. -/
theorem dvd_of_locIntClosedElt {A : Type*} [CommRing A] [IsDomain A] [Algebra R A]
    (P : Ideal R) [hP : P.IsPrime] [IsLocalization P.primeCompl A]
    (hi : LocIntClosedElt R) {n : ℕ} (hn : 0 < n) {c : ℕ → A} {a b : A} (hb : b ≠ 0)
    (h : IntEq n c a b) : b ∣ a := by
  classical
  let g : ℕ → A := fun k => match k with
    | 0 => a
    | 1 => b
    | (k + 2) => c k
  obtain ⟨v, hv⟩ :=
    IsLocalization.exist_integer_multiples (M := P.primeCompl) (Finset.range (n + 2)) g
  obtain ⟨A₁, hA₁⟩ := hv 0 (by simp)
  obtain ⟨B₁, hB₁⟩ := hv 1 (by simp)
  have hCex : ∀ j : ℕ, ∃ r : R, j < n → algebraMap R A r = ((v : R) : R) • c j := by
    intro j
    by_cases hj : j < n
    · obtain ⟨r, hr⟩ := hv (j + 2) (by simp; omega)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun hj' => absurd hj' hj⟩
  choose C hC using hCex
  -- notation
  have hvu : IsUnit (algebraMap R A (v : R)) := IsLocalization.map_units A v
  have hv0 : algebraMap R A (v : R) ≠ 0 := hvu.ne_zero
  have hA₁' : algebraMap R A A₁ = algebraMap R A (v : R) * a := by
    rw [hA₁]; exact Algebra.smul_def _ _
  have hB₁' : algebraMap R A B₁ = algebraMap R A (v : R) * b := by
    rw [hB₁]; exact Algebra.smul_def _ _
  have hC' : ∀ j, j < n → algebraMap R A (C j) = algebraMap R A (v : R) * c j := by
    intro j hj; rw [hC j hj]; exact Algebra.smul_def _ _
  -- Step A: put `a` and `b` over the common denominator `v`.
  have hstepA : IntEq n c (algebraMap R A (v : R) * a) (algebraMap R A (v : R) * b) :=
    h.homog _
  -- Step B: clear the denominators of the coefficients.
  have hstepB : IntEq n (fun j => algebraMap R A (v : R) ^ (n - j) * c j)
      (algebraMap R A (v : R) * (algebraMap R A (v : R) * a))
      (algebraMap R A (v : R) * b) := by
    refine IntEq.scale hn ?_
    rw [intEq_def] at hstepA
    rw [hstepA, mul_zero]
  -- Step B': the rescaled coefficients come from `R`.
  set d : ℕ → R := fun j => (v : R) ^ (n - 1 - j) * C j with hd
  have hstepB' : IntEq n (fun j => algebraMap R A (d j))
      (algebraMap R A ((v : R) * A₁)) (algebraMap R A B₁) := by
    have hrw₁ : algebraMap R A ((v : R) * A₁)
        = algebraMap R A (v : R) * (algebraMap R A (v : R) * a) := by rw [map_mul, hA₁']
    rw [hrw₁, hB₁']
    refine hstepB.congr_coeff fun j hj => ?_
    have hj' : j < n := Finset.mem_range.mp hj
    have hexp : n - 1 - j + 1 = n - j := by omega
    rw [hd]
    simp only [map_mul, map_pow]
    rw [hC' j hj', ← mul_assoc, ← pow_succ, hexp]
  -- Step C: descend the equation to `R`.
  have hzero : algebraMap R A ((((v : R) * A₁) ^ n
      + ∑ j ∈ Finset.range n, d j * ((v : R) * A₁) ^ j * B₁ ^ (n - j))) = 0 :=
    (IntEq.map_iff (algebraMap R A)).mp hstepB'
  obtain ⟨⟨w, hw⟩, hw2⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl A _).mp hzero
  have hstepC : IntEq n (fun j => w ^ (n - j) * d j) (w * ((v : R) * A₁)) B₁ :=
    IntEq.scale hn hw2
  -- Step D: apply the elementwise hypothesis and read off the divisibility.
  obtain ⟨u, u', z, huu, hzu, hu'⟩ := hi n hn _ _ _ hstepC
  have hB₁0 : algebraMap R A B₁ ≠ 0 := by
    rw [hB₁']
    exact mul_ne_zero hv0 hb
  have hu'P : u' ∈ P := by
    by_contra hcon
    exact hB₁0 ((IsLocalization.map_eq_zero_iff P.primeCompl A _).mpr ⟨⟨u', hcon⟩, hu'⟩)
  have huP : u ∉ P := by
    intro hcon
    exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr (huu ▸ P.add_mem hcon hu'P))
  -- transport `u * (w * (v * A₁)) = z * B₁` into `A`
  have happ : algebraMap R A u * (algebraMap R A w * (algebraMap R A (v : R)
        * (algebraMap R A (v : R) * a)))
      = algebraMap R A z * (algebraMap R A (v : R) * b) := by
    have hraw := congrArg (algebraMap R A) hzu
    simp only [map_mul] at hraw
    rw [hA₁'] at hraw
    rw [hB₁'] at hraw
    linear_combination hraw
  have hcancel : algebraMap R A (v : R) *
        ((algebraMap R A u * algebraMap R A w * algebraMap R A (v : R)) * a)
      = algebraMap R A (v : R) * (algebraMap R A z * b) := by linear_combination happ
  have hfinal := mul_left_cancel₀ hv0 hcancel
  have hUu : IsUnit (algebraMap R A u * algebraMap R A w * algebraMap R A (v : R)) :=
    ((IsLocalization.map_units (M := P.primeCompl) A ⟨u, huP⟩).mul
      (IsLocalization.map_units (M := P.primeCompl) A ⟨w, hw⟩)).mul hvu
  obtain ⟨U, hU⟩ := hUu
  refine ⟨(U⁻¹ : Aˣ) * algebraMap R A z, ?_⟩
  have : (U : A) * a = algebraMap R A z * b := by rw [hU]; exact hfinal
  calc a = (U⁻¹ : Aˣ) * ((U : A) * a) := by
            rw [← mul_assoc]; simp
    _ = (U⁻¹ : Aˣ) * (algebraMap R A z * b) := by rw [this]
    _ = b * ((U⁻¹ : Aˣ) * algebraMap R A z) := by ring

/-- `LocDomainElt` + `LocIntClosedElt` make every localization at a prime an integrally closed
domain. -/
theorem isIntegrallyClosed_localization (hd : LocDomainElt R) (hi : LocIntClosedElt R)
    (P : Ideal R) [P.IsPrime] :
    IsIntegrallyClosed (Localization.AtPrime P) := by
  have := isDomain_localization hd P
  rw [isIntegrallyClosed_iff (FractionRing (Localization.AtPrime P))]
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Localization.AtPrime P) x
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  obtain ⟨n, hn, c, hc⟩ := exists_intEq_of_isIntegral hb0 hx
  obtain ⟨y, hy⟩ := dvd_of_locIntClosedElt P hi hn hb0 hc
  refine ⟨y, ?_⟩
  rw [hy, map_mul]
  have hb' : algebraMap (Localization.AtPrime P) (FractionRing (Localization.AtPrime P)) b ≠ 0 :=
    fun h0 => hb0 (IsFractionRing.injective _ _ (by rw [h0, map_zero]))
  field_simp

theorem normal_of_elt (hd : LocDomainElt R) (hi : LocIntClosedElt R) : NormalPred R := fun P _ =>
  ⟨isDomain_localization hd P, isIntegrallyClosed_localization hd hi P⟩

/-- **Normality is exactly the two elementwise schemas.** -/
theorem normal_iff : NormalPred R ↔ LocDomainElt R ∧ LocIntClosedElt R :=
  ⟨fun h => ⟨locDomainElt_of_normal h, locIntClosedElt_of_normal h⟩,
    fun h => normal_of_elt h.1 h.2⟩

/-- **A product of normal rings is normal, over an arbitrary index type.** -/
theorem normalPred_pi {ι : Type*} {T : ι → Type*} [∀ i, CommRing (T i)]
    (h : ∀ i, NormalPred (T i)) : NormalPred (∀ i, T i) :=
  normal_of_elt (locDomainElt_pi fun i => locDomainElt_of_normal (h i))
    (locIntClosedElt_pi fun i => locIntClosedElt_of_normal (h i))

end NormalElt

end DartLean
