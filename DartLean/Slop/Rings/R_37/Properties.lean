module

public import DartLean.Slop.Rings.R_37.Def
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Dimension.CatenaryChainBound
public import DartLean.Slop.RingProperties.P_131.Def
public import DartLean.Slop.RingProperties.P_138.Def
public import DartLean.Slop.Rings.R_37.EntireLocal
public import DartLean.Slop.CommutativeAlgebra.FiniteIntegralClosureOfLocal
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_37.Dimension
public import DartLean.Slop.RingProperties.P_166.Def
public import Mathlib.CategoryTheory.Category.Init
public import DartLean.Slop.Rings.R_37.EntireUnitLift
public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.Rings.R_37.Subsets
public import DartLean.Slop.Rings.R_37.EntireBezout
public import DartLean.Slop.Rings.R_37.EntireKrullDim
public import Mathlib.Tactic.ENatToNat

@[expose] public section

/-! # `R_37`: ring-property facts

Proofs of `P_m` facts about `R_37` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- DART records `PROP_000001` (commutative) as **true** for `RING_000037`: entire functions
multiply pointwise. -/
@[dart_ring_property]
theorem P_1_R_37 : P_1 R_37 := by
  dsimp [P_1]
  infer_instance

end

section

/-- DART records `PROP_000006` (semiprimitive) as **true** for `RING_000000037`;
the Jacobson radical computation is `R_37_jacobson_eq` in the ring's `Def.lean`. -/
@[dart_ring_property]
theorem P_6_R_37 : P_6 R_37 := by
  dsimp [P_6]
  refine SetLike.coe_injective ?_
  rw [R_37_jacobson_eq]
  ext x
  simp

end

section

/-! ### `RING_000037` (entire functions) has stable range 1

DART records `PROP_000027 = true` with the citation "T.Y. Lam, *Exercises in Classical Ring
Theory*, p. 286"; classically this is Helmer's theorem (the ring of entire functions is an
adequate Bézout domain, hence an elementary divisor ring, hence of stable range 1).

The proof here is the direct analytic one.  A unit of `R_37` is exactly a nowhere-vanishing
entire function, and `x * a + b = 1` forces `a` and `b` to have no common zero, so the task is:
given entire `a`, `b` with no common zero and `b ≠ 0`, find an entire `y` with `a + y * b`
nowhere zero.  That is `DartLean.R_37.exists_add_mul_ne_zero`
(`DartLean/Slop/Rings/R_37/EntireUnitLift.lean`), which produces `a + y * b = exp ∘ T` for an entire `T`
interpolating the local logarithms of `a` at the zeros of `b` to the order of `b`, by
Mittag-Leffler interpolation (`DartLean.R_37.exists_entire_interp`). -/

/-- `PROP_000027` (stable range 1) for `RING_000037`, the ring of entire functions. -/
@[dart_ring_property]
theorem P_27_R_37 : P_27 R_37 := by
  intro a b x hxab
  have hcoe : ∀ z : ℂ, (x : ℂ → ℂ) z * (a : ℂ → ℂ) z + (b : ℂ → ℂ) z = 1 := by
    intro z
    have h := congrArg (fun f : R_37 => (f : ℂ → ℂ) z) hxab
    simpa using h
  by_cases hb : b = 0
  · refine ⟨0, ?_⟩
    rw [hb] at hxab ⊢
    rw [add_zero] at hxab
    rw [mul_zero, add_zero]
    exact isUnit_iff_exists_inv.mpr ⟨x, by rw [mul_comm]; exact hxab⟩
  · have hb0 : ∃ z, (b : ℂ → ℂ) z ≠ 0 := by
      by_contra h
      push Not at h
      exact hb (R_37.eq_zero_iff.mpr h)
    have hcop : ∀ z, (b : ℂ → ℂ) z = 0 → (a : ℂ → ℂ) z ≠ 0 := by
      intro z hz hza
      have h := hcoe z
      rw [hz, hza] at h
      simp at h
    obtain ⟨y, hyd, hyne⟩ := R_37.exists_add_mul_ne_zero (R_37.differentiable a)
      (R_37.differentiable b) hb0 hcop
    refine ⟨⟨y, hyd⟩, ?_⟩
    have hune : ∀ z, ((a + (⟨y, hyd⟩ : R_37) * b : R_37) : ℂ → ℂ) z ≠ 0 := hyne
    refine isUnit_iff_exists_inv.mpr
      ⟨⟨fun z => (((a + (⟨y, hyd⟩ : R_37) * b : R_37) : ℂ → ℂ) z)⁻¹,
        (R_37.differentiable _).inv hune⟩, ?_⟩
    refine R_37.ext fun z => ?_
    change ((a + (⟨y, hyd⟩ : R_37) * b : R_37) : ℂ → ℂ) z
        * (((a + (⟨y, hyd⟩ : R_37) * b : R_37) : ℂ → ℂ) z)⁻¹ = 1
    exact mul_inv_cancel₀ (hune z)

end

section

open Filter Metric

/-! ### The ring of entire functions is not a Jacobson ring (`PROP_000125`)

**Every nonzero prime `P` of `H = O(ℂ)` lies in a unique maximal
ideal** (`R_37.eq_of_isMaximal_of_le`): if `P ⊆ M₁ ≠ M₂ ⊇ P`, write `a + b = 1` with `a ∈ M₁`,
`b ∈ M₂`, pick `0 ≠ f ∈ P` and factor `f = f_A · f_B · q` (Weierstrass) where `f_A` carries the
zeros of `f` at which `a ≠ 0`, `f_B` those at which `a = 0` (where `b = 1`) and `q` has no zeros.
Some factor lies in `P`; but `(f_A, a)`, `(q, a)` and `(f_B, b)` each have no common zero, so
generate `H` (Wedderburn/Helmer, `R_37.exists_bezout_of_no_common_zero`) — contradicting
`f_A, q, a ∈ M₁` resp. `f_B, b ∈ M₂`.

Since `dim H = ∞` there is a nonzero non-maximal prime `P` (the growth-rate primes of
`DartLean/Slop/Rings/R_37/EntireKrullDim.lean`), and then `P ⊊ M` = the intersection of the maximal ideals
over `P`, so `H` is not Jacobson. -/

namespace R_37

/-- **Wedderburn's lemma, ideal form.** Two entire functions with no common zero cannot both lie
in a proper ideal. -/
theorem not_both_mem {M : Ideal R_37} (hM : M ≠ ⊤) {F G : R_37} (hF : F ∈ M) (hG : G ∈ M)
    (hF0 : ∃ z, (F : ℂ → ℂ) z ≠ 0) (hcop : ∀ z, (F : ℂ → ℂ) z ≠ 0 ∨ (G : ℂ → ℂ) z ≠ 0) :
    False := by
  obtain ⟨a, b, ha, hb, hab⟩ := R_37.exists_bezout_of_no_common_zero (R_37.differentiable F)
    (R_37.differentiable G) hF0 hcop
  have h1 : (⟨a, ha⟩ : R_37) * F + (⟨b, hb⟩ : R_37) * G = 1 :=
    R_37.ext fun z ↦ by simpa using hab z
  exact hM ((Ideal.eq_top_iff_one M).mpr (h1 ▸ M.add_mem (M.mul_mem_left _ hF)
    (M.mul_mem_left _ hG)))

/-- The part of the divisor of `f` on a set `s`, as a locally finite divisor. -/
theorem exists_part (f : R_37) (hf0 : ∃ z, (f : ℂ → ℂ) z ≠ 0) (s : Set ℂ) [DecidablePred (· ∈ s)] :
    ∃ g : R_37, (∃ z, (g : ℂ → ℂ) z ≠ 0) ∧ ∀ w, analyticOrderAt (g : ℂ → ℂ) w
      = ((if w ∈ s then analyticOrderNatAt (f : ℂ → ℂ) w else 0 : ℕ) : ℕ∞) := by
  have hf := R_37.differentiable f
  obtain ⟨g, hg, hg0, hord⟩ := exists_entire_of_divisor
    (fun w ↦ if w ∈ s then analyticOrderNatAt (f : ℂ → ℂ) w else 0) (fun R ↦ by
      refine (R_37.finite_zeros_inter_closedBall hf hf0 R).subset ?_
      rintro w ⟨hw, hwR⟩
      refine ⟨?_, hwR⟩
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hw
      exact (R_37.analyticOrderNatAt_pos_iff hf hf0 w).mp (Nat.pos_of_ne_zero hw.2))
  exact ⟨⟨g, hg⟩, hg0, hord⟩

theorem apply_ne_zero_of_order_eq_zero {g : R_37} (hg0 : ∃ z, (g : ℂ → ℂ) z ≠ 0) {w : ℂ}
    (h : analyticOrderAt (g : ℂ → ℂ) w = 0) : (g : ℂ → ℂ) w ≠ 0 := by
  rw [← R_37.natCast_analyticOrderNatAt (R_37.differentiable g) hg0, Nat.cast_eq_zero,
    R_37.analyticOrderNatAt_eq_zero_iff (R_37.differentiable g) hg0] at h
  exact h

/-- **A nonzero prime of `O(ℂ)` lies in a unique maximal ideal.** -/
theorem eq_of_isMaximal_of_le {P M₁ M₂ : Ideal R_37} [hP : P.IsPrime] (hP0 : P ≠ ⊥)
    (hM₁ : M₁.IsMaximal) (hM₂ : M₂.IsMaximal) (h₁ : P ≤ M₁) (h₂ : P ≤ M₂) : M₁ = M₂ := by
  classical
  by_contra hne
  have hsup : M₁ ⊔ M₂ = ⊤ := hM₁.coprime_of_ne hM₂ hne
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : R_37) ∈ M₁ ⊔ M₂)
  have hbz : ∀ z, (b : ℂ → ℂ) z = 1 - (a : ℂ → ℂ) z := fun z ↦ by
    have := congrArg (fun g : R_37 ↦ (g : ℂ → ℂ) z) hab
    simp only [R_37.coe_add, R_37.coe_one] at this
    linear_combination this
  obtain ⟨f, hfP, hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have hf0 : ∃ z, (f : ℂ → ℂ) z ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (R_37.eq_zero_iff.mpr h)
  set s : Set ℂ := {w | (a : ℂ → ℂ) w ≠ 0}
  obtain ⟨FA, hA0, hA⟩ := exists_part f hf0 s
  obtain ⟨FB, hB0, hB⟩ := exists_part f hf0 sᶜ
  have hfd := R_37.differentiable f
  have hAB0 : FA * FB ≠ 0 := mul_ne_zero
    (fun h ↦ by obtain ⟨z, hz⟩ := hA0; exact hz (by rw [h]; rfl))
    (fun h ↦ by obtain ⟨z, hz⟩ := hB0; exact hz (by rw [h]; rfl))
  have hAB0' : ∃ z, ((FA * FB : R_37) : ℂ → ℂ) z ≠ 0 := by
    by_contra h
    push Not at h
    exact hAB0 (R_37.eq_zero_iff.mpr h)
  have hordAB : ∀ w, analyticOrderAt ((FA * FB : R_37) : ℂ → ℂ) w
      = analyticOrderAt (f : ℂ → ℂ) w := by
    intro w
    have hm : ((FA * FB : R_37) : ℂ → ℂ) = (FA : ℂ → ℂ) * (FB : ℂ → ℂ) := rfl
    rw [hm, R_37.analyticOrderAt_mul (R_37.differentiable FA) (R_37.differentiable FB), hA, hB,
      ← R_37.natCast_analyticOrderNatAt hfd hf0]
    by_cases hw : w ∈ s
    · simp [hw]
    · simp [hw]
  obtain ⟨q, hq, hfq⟩ := R_37.exists_mul_of_analyticOrderAt_le hfd
    (R_37.differentiable (FA * FB)) hAB0' (fun w ↦ (hordAB w).le)
  set Q : R_37 := ⟨q, hq⟩
  have hfQ : f = FA * FB * Q := R_37.ext fun z ↦ congrFun hfq z
  have hQ0 : ∀ z, (Q : ℂ → ℂ) z ≠ 0 := by
    intro z hz
    have hQ0' : ∃ z, (Q : ℂ → ℂ) z ≠ 0 := by
      obtain ⟨z₀, hz₀⟩ := hf0
      refine ⟨z₀, fun h ↦ hz₀ ?_⟩
      rw [hfQ, R_37.coe_mul]
      simp [h]
    have h1 := R_37.analyticOrderAt_mul (R_37.differentiable (FA * FB)) hq z
    rw [← hfq, hordAB, ← R_37.natCast_analyticOrderNatAt hfd hf0,
      ← R_37.natCast_analyticOrderNatAt hq hQ0'] at h1
    have h2 : analyticOrderNatAt q z = 0 := by
      norm_cast at h1
      omega
    exact (R_37.analyticOrderNatAt_eq_zero_iff hq hQ0' z).mp h2 hz
  rw [hfQ] at hfP
  rcases hP.mem_or_mem hfP with hfP' | hQP
  · rcases hP.mem_or_mem hfP' with hAP | hBP
    · refine not_both_mem hM₁.ne_top (h₁ hAP) ha hA0 fun z ↦ ?_
      by_cases haz : (a : ℂ → ℂ) z = 0
      · refine Or.inl (apply_ne_zero_of_order_eq_zero hA0 ?_)
        rw [hA]
        simp [s, haz]
      · exact Or.inr haz
    · refine not_both_mem hM₂.ne_top (h₂ hBP) hb hB0 fun z ↦ ?_
      by_cases haz : (a : ℂ → ℂ) z = 0
      · exact Or.inr (by rw [hbz, haz]; norm_num)
      · refine Or.inl (apply_ne_zero_of_order_eq_zero hB0 ?_)
        rw [hB]
        simp [s, haz]
  · exact not_both_mem hM₁.ne_top (h₁ hQP) ha ⟨0, hQ0 0⟩ fun z ↦ Or.inl (hQ0 z)

end R_37

/-- **The ring of entire functions is not a Jacobson ring** (`PROP_000125`). -/
@[dart_ring_property]
theorem not_P_125_R_37 : ¬ P_125 R_37 := by
  rintro ⟨_, h⟩
  let I : ℕ → Ideal R_37 := fun k ↦
    orderIdeal entireOrder entireOrder_zero entireOrder_mul le_entireOrder_add k
  have hprime : ∀ k, (I k).IsPrime := fun k ↦
    orderIdeal_isPrime entireOrder entireOrder_zero entireOrder_mul le_entireOrder_add
      entireOrder_one k
  have hlt : ∀ k, I (k + 2) < I (k + 1) := fun k ↦
    orderIdeal_succ_lt entireOrder entireOrder_zero entireOrder_mul le_entireOrder_add
      exists_entireOrder_pow k
  have := hprime 2
  have hP0 : I 2 ≠ ⊥ := ne_bot_of_gt (hlt 1)
  have hj := IsJacobsonRing.out' (I 2) (hprime 2).isRadical
  obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal (I 2) (hprime 2).ne_top
  have hMj : M ≤ (I 2).jacobson := by
    intro x hx
    refine Ideal.mem_sInf.mpr fun J ⟨hJ, hJmax⟩ ↦ ?_
    rwa [R_37.eq_of_isMaximal_of_le hP0 hJmax hM hJ hPM]
  rw [hj] at hMj
  have hPmax : (I 2).IsMaximal := le_antisymm hMj hPM ▸ hM
  exact (hlt 0).ne (hPmax.eq_of_le (hprime 1).ne_top (hlt 0).le)

end

section

/-! ### The ring of entire functions is not catenary (`PROP_000131`)

DaRT argues with an ultrafilter construction showing that
no saturated chain joins two particular primes.  In the pair-local reading that `P_131`
formalizes (see `DartLean/Slop/RingProperties/P_131/Def.lean`) much less is needed, exactly as
for `ℝ[x₁, x₂, …]` (`Slop/Rings/R_88/P_131.lean`): the growth-rate primes
`⋯ ⊊ I₃ ⊊ I₂ ⊊ I₁` of `DartLean/Slop/Rings/R_37/EntireKrullDim.lean` give chains
`(0) ⊊ I_{N+1} ⊊ I_N ⊊ ⋯ ⊊ I₁` of every length between the fixed pair `((0), I₁)`, and a catenary
order bounds such chains (`not_isCatenaryOrder_of_unbounded_chains`). -/

/-- **`Spec O(ℂ)` is not catenary.** -/
theorem not_isCatenaryOrder_R_37 : ¬ IsCatenaryOrder (PrimeSpectrum R_37) := by
  let I : ℕ → Ideal R_37 := fun k ↦
    orderIdeal entireOrder entireOrder_zero entireOrder_mul le_entireOrder_add k
  have hprime : ∀ k, (I k).IsPrime := fun k ↦
    orderIdeal_isPrime entireOrder entireOrder_zero entireOrder_mul le_entireOrder_add
      entireOrder_one k
  have hlt : ∀ k, I (k + 2) < I (k + 1) := fun k ↦
    orderIdeal_succ_lt entireOrder entireOrder_zero entireOrder_mul le_entireOrder_add
      exists_entireOrder_pow k
  let q : ℕ → PrimeSpectrum R_37 := fun k ↦ ⟨I k, hprime k⟩
  let p0 : PrimeSpectrum R_37 := ⟨⊥, Ideal.isPrime_bot⟩
  have hq : ∀ k, q (k + 2) < q (k + 1) := hlt
  have hp0 : ∀ k, p0 < q (k + 1) := fun k ↦
    lt_of_le_of_lt (show p0 ≤ q (k + 2) from fun _ hx ↦ (Ideal.mem_bot.mp hx) ▸ Submodule.zero_mem _)
      (hq k)
  refine not_isCatenaryOrder_of_unbounded_chains (p := p0) (q := q 1) fun N ↦ ?_
  let t : LTSeries (PrimeSpectrum R_37) :=
    { length := N + 1
      toFun := fun i ↦ if (i : ℕ) = 0 then p0 else q (N + 2 - i)
      step := fun i ↦ by
        have hc : ((i.castSucc : Fin (N + 2)) : ℕ) = (i : ℕ) := rfl
        have hs : ((i.succ : Fin (N + 2)) : ℕ) = (i : ℕ) + 1 := rfl
        have hle : (i : ℕ) ≤ N := Nat.lt_succ_iff.mp i.isLt
        simp only [hc, hs, Nat.add_one_ne_zero, ite_false]
        by_cases h : (i : ℕ) = 0
        · simp only [h, ite_true]
          simpa using hp0 N
        · simp only [h, ite_false]
          have := hq (N - i)
          rwa [show N - (i : ℕ) + 2 = N + 2 - i by omega,
            show N - (i : ℕ) + 1 = N + 2 - (i + 1) by omega] at this }
  refine ⟨t, ?_, ?_, Nat.le_succ N⟩
  · change (if ((0 : Fin (N + 2)) : ℕ) = 0 then p0 else q (N + 2 - ((0 : Fin (N + 2)) : ℕ)))
      = p0
    simp
  · change (if ((Fin.last (N + 1) : Fin (N + 2)) : ℕ) = 0 then p0 else
      q (N + 2 - ((Fin.last (N + 1) : Fin (N + 2)) : ℕ))) = q 1
    simp only [Fin.val_last, Nat.add_one_ne_zero, ite_false]
    congr 1
    omega

/-- **The ring of entire functions is not catenary** (`PROP_000131`). -/
@[dart_ring_property]
theorem not_P_131_R_37 : ¬ P_131 R_37 := by
  rintro ⟨_, hcat⟩
  exact not_isCatenaryOrder_R_37 hcat

end

section

/-! ### `RING_000037` (entire functions) is **N-2** (`PROP_000138`)

Let `A = R_37`, `K = Frac A` (the meromorphic functions on `ℂ`).  The local rings
`R_37.localAt s` (`s ∈ ℂ`) are PIDs, intersect to `A`, and `A` interpolates against them modulo
any nonzero `d` (Mittag-Leffler) — see `DartLean/Slop/Rings/R_37/EntireLocal.lean`.  These are exactly the
hypotheses of the abstract finiteness theorem `DartLean.finite_integralClosure_of_local`
(`DartLean/Slop/CommutativeAlgebra/FiniteIntegralClosureOfLocal.lean`); every finite extension of `K` is separable
since `K` has characteristic `0`.

This avoids the Riemann-surface route (integral closure = holomorphic functions on a branched
covering, Grauert–Röhrl triviality of vector bundles on open Riemann surfaces): only the point
localizations are used, never the non-point maximal ideals. -/

instance : CharZero R_37 :=
  ⟨fun m n h => by
    have := congrArg (fun f : R_37 => (f : ℂ → ℂ) 0) h
    simpa using this⟩

/-- **The ring of entire functions is N-2 (Japanese).** -/
@[dart_ring_property]
theorem P_138_R_37 : P_138 R_37 := by
  refine ⟨CommMagma.to_isCommutative, inferInstance, ?_⟩
  intro L _ _ _ _ hfin
  have : CharZero (FractionRing R_37) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective R_37 _)
  have : FiniteDimensional (FractionRing R_37) L := hfin
  have : Algebra.IsAlgebraic (FractionRing R_37) L := Algebra.IsAlgebraic.of_finite _ L
  have : Algebra.IsSeparable (FractionRing R_37) L :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact finite_integralClosure_of_local R_37.localAt R_37.mem_range_of_forall_mem_localAt
    R_37.exists_interp_localAt

end

section

/-- DART records `PROP_000149` (countable) as **false** for `RING_000037`: there are `𝔠` entire
functions. -/
@[dart_ring_property]
theorem not_P_149_R_37 : ¬ P_149 R_37 := by
  dsimp [P_149]
  intro h
  have hle : Cardinal.mk R_37 ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr h
  rw [R_37_card_eq] at hle
  exact absurd hle (not_le.mpr Cardinal.aleph0_lt_continuum)

end

section

open Complex Real

/-! ### `RING_000037` (entire functions) is not an `h`-local domain (`PROP_000166`)

`sin` is a nonzero nonunit lying in the kernel of evaluation at `kπ` for every `k : ℤ`; these
kernels are pairwise distinct maximal ideals, so `span {sin}` lies in infinitely many maximal
ideals, contradicting the first clause of `IsHLocal`. -/

namespace R_37

/-- Evaluation at a point, as a ring homomorphism `R_37 →+* ℂ`. -/
def ev (a : ℂ) : R_37 →+* ℂ where
  toFun f := (f : ℂ → ℂ) a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ev_surjective (a : ℂ) : Function.Surjective (ev a) := fun c =>
  ⟨⟨fun _ => c, differentiable_const c⟩, rfl⟩

theorem ker_isMaximal (a : ℂ) : (RingHom.ker (ev a)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (ev_surjective a)

/-- The entire function `z ↦ z - a`. -/
def lin (a : ℂ) : R_37 := ⟨fun z => z - a, (by fun_prop : Differentiable ℂ fun z : ℂ => z - a)⟩

theorem lin_mem_ker_iff {a b : ℂ} : lin a ∈ RingHom.ker (ev b) ↔ a = b := by
  rw [RingHom.mem_ker]
  change b - a = 0 ↔ a = b
  rw [sub_eq_zero]; exact eq_comm

/-- The sine function as an element of `R_37`. -/
noncomputable def sinR : R_37 := ⟨Complex.sin, Complex.differentiable_sin⟩

end R_37

/-- `PROP_000166` (`h`-local domain) fails for `RING_000037`. -/
@[dart_ring_property]
theorem not_P_166_R_37 : ¬ P_166 R_37 := by
  intro h
  have hh : IsDomain R_37 ∧ IsHLocal R_37 := h.2
  have hfin := hh.2.1
  have hne : Ideal.span {R_37.sinR} ≠ ⊥ := by
    intro hbot
    have hmem : R_37.sinR ∈ Ideal.span {R_37.sinR} := Ideal.mem_span_singleton_self _
    rw [hbot, Ideal.mem_bot] at hmem
    have := congrArg (fun f : R_37 => (f : ℂ → ℂ) (π / 2)) hmem
    simp [R_37.sinR] at this
  have hle : ∀ k : ℤ, Ideal.span {R_37.sinR} ≤ RingHom.ker (R_37.ev (k * π)) := fun k => by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact (Complex.sin_int_mul_pi k : Complex.sin (k * π) = 0)
  have hne_top : Ideal.span {R_37.sinR} ≠ ⊤ := fun htop => by
    have := hle 0
    rw [htop, top_le_iff] at this
    exact (R_37.ker_isMaximal _).ne_top this
  have hF := hfin _ hne hne_top
  have hinj : Function.Injective fun k : ℤ =>
      (⟨RingHom.ker (R_37.ev (k * π)), R_37.ker_isMaximal _, hle k⟩ :
        {m : Ideal R_37 | m.IsMaximal ∧ Ideal.span {R_37.sinR} ≤ m}) := by
    intro k l hkl
    have hk : R_37.lin (k * π) ∈ RingHom.ker (R_37.ev (k * π)) :=
      R_37.lin_mem_ker_iff.mpr rfl
    have : RingHom.ker (R_37.ev (k * π)) = RingHom.ker (R_37.ev (l * π)) :=
      congrArg Subtype.val hkl
    rw [this, R_37.lin_mem_ker_iff] at hk
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have := mul_right_cancel₀ hπ hk
    exact_mod_cast this
  have := hF.to_subtype
  have : Finite ℤ := Finite.of_injective _ hinj
  exact not_finite ℤ

end

end DartLean
