module

public import DartLean.Slop.Rings.R_100247.NagataDVR
public import Mathlib.RingTheory.PowerSeries.Expand

@[expose] public section

/-! # The power series ring over Nagata's DVR is not J-2

Let `V ⊆ K⟦t⟧` be Nagata's non-excellent DVR of characteristic `2` (`NagataDVR.lean`),
which is J-2 (`R_100247.NagataDVR.isJ2`). This file proves that `S = R_100247 = V⟦X⟧` is **not** J-2
(`R_100247.NagataDVR.not_isJ2_powerSeries`). Hence J-2 is not inherited by power series rings, even over a
Noetherian (indeed discrete valuation) base.

Put `Ŝ = K⟦t⟧⟦X⟧ ⊇ S`, `aⱼ = t^{j+1}` and

`G = Σᵢ xᵢ₊₁ tⁱ ∏_{j<i} (X - aⱼ) ∈ Ŝ`

(the sum converges `t`-adically; `tsumT`). The finite `S`-algebra is `B = S[G] ⊆ Ŝ`.

* Every square of `Ŝ` lies in `S` (`sq_mem_range`): its coefficients are squares in `K`, and
  `K² ⊆ E 0`. So `G² ∈ S` and `B = S + S·G`.
* `1, G` are `S`-linearly independent (`eq_zero_of_add_mul_G`), because the constant term `G(0)`
  is not in `V` (`constantCoeff_G_notMem`) and `Frac V ∩ K⟦t⟧ = V`.
* For each `n`, `G = cₙ + (X - aₙ) Hₙ` with `cₙ ∈ V` (`exists_G_decomp`): the terms `i > n` are
  divisible by `X - aₙ`, and the finitely many others are a polynomial in `X`.
* `evₙ : Ŝ → K⟦t⟧`, `X ↦ aₙ`, gives primes `Qₙ = ker(evₙ|_B)` of `B`. The local ring `B_{Qₙ}` is
  not normal, hence not regular (`not_mem_regularLocus`): `z = G - cₙ` and `π = X - aₙ` satisfy
  `z² = π² Hₙ²` with `Hₙ² ∈ S`, but `π ∤ z` in `B_{Qₙ}` — writing a would-be quotient as `b / s`
  and comparing the coefficients of `1, G` forces `evₙ(s) = 2 evₙ(cₙ) evₙ(s₁) = 0`.
* The generic point of the domain `B` is regular, while every nonzero `g ∈ Ŝ` has `evₙ(g) ≠ 0`
  for some `n` (`exists_ev_ne_zero`). So no basic open neighbourhood of the generic point lies in
  the regular locus: `Reg(B)` is not open.

This is the classical construction of Nagata's non-J-2 phenomenon over a non-excellent DVR:
H. Matsumura, *Commutative Algebra*, 2nd ed., Benjamin/Cummings 1980, (34.B) Example, p. 260
for `V`. The argument for `V⟦X⟧`: `B` is defined as a
subring of `Ŝ` (so it is a domain for free), and non-regularity is detected by normality instead of
an embedding-dimension count.
-/

namespace DartLean

open PowerSeries

/-- **R_100247**: the power series ring `V⟦X⟧` over Nagata's DVR `V`. -/
abbrev R_100247 : Type := PowerSeries R_100247.NagataDVR.V

/-! ### Evaluating `X ↦ a` on `k⟦t⟧⟦X⟧` -/

namespace R_100247.PowerSeriesEval

open MvPowerSeries

variable (k : Type) [Field k]

theorem optionEquivLeft_symm_C (c : PowerSeries k) :
    (optionEquivLeft Unit k).symm (PowerSeries.C c) = rename (Function.Embedding.some) c := by
  apply (optionEquivLeft Unit k).injective
  rw [AlgEquiv.apply_symm_apply]
  refine PowerSeries.ext fun n => MvPowerSeries.ext fun x => ?_
  rw [coeff_coeff_optionEquivLeft, PowerSeries.coeff_C]
  rcases eq_or_ne n 0 with rfl | hn
  · have : x.optionElim 0 = Finsupp.embDomain Function.Embedding.some x := by
      ext (_|_) <;> simp [Finsupp.embDomain_apply]
    rw [ite_eq_left rfl, this, coeff_embDomain_rename]
  · rw [ite_eq_right hn, coeff_rename_eq_zero, map_zero]
    rintro ⟨y, hy⟩
    have := congrArg (fun z => z none) hy
    rw [Finsupp.mapDomain_of_notMem_range] at this
    · simp at this; exact hn this.symm
    · simp

theorem hasSubst_ev (a : PowerSeries k) (ha : PowerSeries.constantCoeff a = 0) :
    HasSubst (fun o : Option Unit => o.elim a (fun _ => PowerSeries.X)) :=
  hasSubst_of_constantCoeff_zero (by
    rintro (_|_)
    · exact ha
    · exact PowerSeries.constantCoeff_X)

/-- Evaluation `k⟦t⟧⟦X⟧ → k⟦t⟧`, `X ↦ a`, for `a` with zero constant term. -/
noncomputable def ev (a : PowerSeries k) (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries (PowerSeries k) →ₐ[k] PowerSeries k :=
  (substAlgHom (hasSubst_ev k a ha)).comp (optionEquivLeft Unit k).symm.toAlgHom

theorem ev_apply (a : PowerSeries k) (ha : PowerSeries.constantCoeff a = 0) (f) :
    ev k a ha f = subst (fun o : Option Unit => o.elim a (fun _ => PowerSeries.X))
      ((optionEquivLeft Unit k).symm f) := by
  rw [ev, AlgHom.comp_apply, MvPowerSeries.coe_substAlgHom]; rfl

theorem ev_C (a : PowerSeries k) (ha : PowerSeries.constantCoeff a = 0) (c : PowerSeries k) :
    ev k a ha (PowerSeries.C c) = c := by
  rw [ev_apply, optionEquivLeft_symm_C, rename_eq_subst,
    subst_comp_subst_apply (HasSubst.X_comp _) (hasSubst_ev k a ha)]
  have : (fun s => subst (fun o : Option Unit => o.elim a (fun _ => PowerSeries.X))
      ((MvPowerSeries.X ∘ Function.Embedding.some) s : MvPowerSeries (Option Unit) k)) =
      (MvPowerSeries.X : Unit → PowerSeries k) := by
    funext s
    simp only [Function.comp_apply]
    rw [subst_X (hasSubst_ev k a ha)]
    rfl
  rw [this, subst_self]; rfl

theorem ev_X (a : PowerSeries k) (ha : PowerSeries.constantCoeff a = 0) :
    ev k a ha PowerSeries.X = a := by
  rw [ev_apply, ← optionEquivLeft_X_none, AlgEquiv.symm_apply_apply,
    subst_X (hasSubst_ev k a ha)]
  rfl

end R_100247.PowerSeriesEval

/-! ### `t`-adically convergent sums in `k⟦t⟧⟦X⟧` -/

namespace R_100247

variable {k : Type} [CommRing k]

/-- `tsumT T = Σᵢ tⁱ · T i` in `k⟦t⟧⟦X⟧`, defined coefficientwise. -/
noncomputable def tsumT (T : ℕ → PowerSeries (PowerSeries k)) : PowerSeries (PowerSeries k) :=
  PowerSeries.mk fun r => PowerSeries.mk fun e =>
    ∑ i ∈ Finset.range (e + 1), coeff (e - i) (coeff r (T i))

theorem coeff_tsumT (T : ℕ → PowerSeries (PowerSeries k)) (r : ℕ) :
    coeff r (tsumT T) = PowerSeries.mk fun e =>
      ∑ i ∈ Finset.range (e + 1), coeff (e - i) (coeff r (T i)) := coeff_mk _ _

theorem tsumT_eq (T : ℕ → PowerSeries (PowerSeries k)) :
    tsumT T = T 0 + C X * tsumT (fun i => T (i + 1)) := by
  refine PowerSeries.ext fun r => PowerSeries.ext fun e => ?_
  rw [map_add, coeff_C_mul, coeff_tsumT, coeff_tsumT, map_add, coeff_mk]
  cases e with
  | zero => simp
  | succ e =>
    rw [coeff_succ_X_mul, coeff_mk, Finset.sum_range_succ', add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    omega

theorem eq_zero_of_forall_dvd {f : PowerSeries (PowerSeries k)}
    (h : ∀ N, C ((X : PowerSeries k) ^ N) ∣ f) : f = 0 := by
  refine PowerSeries.ext fun r => PowerSeries.ext fun e => ?_
  obtain ⟨y, rfl⟩ := h (e + 1)
  rw [coeff_C_mul, coeff_X_pow_mul', ite_eq_right (by omega)]
  simp

theorem tsumT_mul (f : PowerSeries (PowerSeries k)) (R : ℕ → PowerSeries (PowerSeries k)) :
    tsumT (fun i => f * R i) = f * tsumT R := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_dvd fun N => ?_
  induction N generalizing R with
  | zero => simp
  | succ N ih =>
    rw [tsumT_eq, tsumT_eq R]
    have : f * R 0 + C X * tsumT (fun i => f * R (i + 1)) - f * (R 0 + C X * tsumT (fun i => R (i + 1)))
        = C X * (tsumT (fun i => f * R (i + 1)) - f * tsumT (fun i => R (i + 1))) := by ring
    rw [this, pow_succ', map_mul]
    exact mul_dvd_mul_left _ (ih _)

theorem tsumT_split (T : ℕ → PowerSeries (PowerSeries k)) (N : ℕ) :
    tsumT T = ∑ i ∈ Finset.range N, C ((X : PowerSeries k) ^ i) * T i +
      C ((X : PowerSeries k) ^ N) * tsumT (fun i => T (i + N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, tsumT_eq (fun i => T (i + N)), Finset.sum_range_succ]
    have : (fun i => T (i + 1 + N)) = fun i => T (i + (N + 1)) := by
      funext i; congr 1; omega
    simp only [zero_add, this, pow_succ, map_mul]
    ring

end R_100247

/-! ### The element `G` -/

namespace R_100247.NagataDVR

open R_100247

/-- `Ŝ = K⟦t⟧⟦X⟧`. -/
abbrev Shat : Type := PowerSeries (PowerSeries K)

/-- The inclusion `S = V⟦X⟧ → Ŝ`. -/
noncomputable def ι : R_100247 →+* Shat := PowerSeries.map V.subtype

theorem coeff_ι (f : R_100247) (n : ℕ) : coeff n (ι f) = ((coeff n f : V) : PowerSeries K) := by
  simp [ι]

theorem ι_injective : Function.Injective ι := fun f g h => PowerSeries.ext fun n =>
  Subtype.ext (by rw [← coeff_ι, ← coeff_ι, h])

theorem ι_C (c : V) : ι (C c) = C (c : PowerSeries K) := by simp [ι]

theorem ι_X : ι X = X := by simp [ι]

theorem mem_range_ι {f : Shat} (h : ∀ n, coeff n f ∈ V) : f ∈ Set.range ι :=
  ⟨PowerSeries.mk fun n => ⟨coeff n f, h n⟩, PowerSeries.ext fun n => by
    rw [coeff_ι, coeff_mk]⟩

instance charP_powerSeries : CharP (PowerSeries K) 2 :=
  charP_of_injective_ringHom (f := C) C_injective 2

instance charP_shat : CharP Shat 2 :=
  charP_of_injective_ringHom (f := C) C_injective 2

theorem coeff_sq {R : Type} [CommRing R] [CharP R 2] (f : PowerSeries R) (n : ℕ) :
    coeff n (f ^ 2) = (coeff n (expand 2 two_ne_zero f)) ^ 2 := by
  have : ExpChar R 2 := ExpChar.prime Nat.prime_two
  rw [← map_frobenius_expand, coeff_map, frobenius_def]

theorem sq_mem_V (g : PowerSeries K) : g ^ 2 ∈ V :=
  mem_of_forall_coeff_sq fun i => ⟨_, coeff_sq g i⟩

/-- **Every square of `Ŝ` lies in `S`.** -/
theorem sq_mem_range (f : Shat) : f ^ 2 ∈ Set.range ι :=
  mem_range_ι fun n => by rw [coeff_sq]; exact sq_mem_V _

/-- `aⱼ = t^{j+1}`. -/
noncomputable def a (j : ℕ) : PowerSeries K := X ^ (j + 1)

theorem a_mem (j : ℕ) : a j ∈ V := V.pow_mem X_mem_V _

/-- `∏_{j<i} (X - aⱼ)` as a polynomial. -/
noncomputable def Pp (i : ℕ) : Polynomial (PowerSeries K) :=
  ∏ j ∈ Finset.range i, (Polynomial.X - Polynomial.C (a j))

/-- `Tᵢ = xᵢ₊₁ ∏_{j<i} (X - aⱼ)`. -/
noncomputable def T (i : ℕ) : Shat := C (C (x (i + 1))) * (Pp i : Shat)

/-- `G = Σᵢ tⁱ Tᵢ`. -/
noncomputable def G : Shat := tsumT T

/-- The partial sum `Σ_{i<N} tⁱ xᵢ₊₁ ∏_{j<i} (X - aⱼ)` as a polynomial. -/
noncomputable def pp (N : ℕ) : Polynomial (PowerSeries K) :=
  ∑ i ∈ Finset.range N, Polynomial.C (X ^ i * C (x (i + 1))) * Pp i

theorem coe_pp (N : ℕ) : ((pp N : Polynomial (PowerSeries K)) : Shat) =
    ∑ i ∈ Finset.range N, C ((X : PowerSeries K) ^ i) * T i := by
  rw [pp, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [T, map_mul, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
  ring

theorem eval_pp_mem (N : ℕ) (b : PowerSeries K) (hb : b ∈ V) : (pp N).eval b ∈ V := by
  simp only [pp, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Pp,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  exact V.sum_mem fun i _ => V.mul_mem (V.mul_mem (V.pow_mem X_mem_V _) (C_x_mem_V _))
    (V.prod_mem fun j _ => V.sub_mem hb (a_mem j))

/-- **`G ≡ cₙ mod (X - aₙ)` with `cₙ ∈ V`.** -/
theorem exists_G_decomp (n : ℕ) :
    ∃ c ∈ V, ∃ H : Shat, G = C c + (X - C (a n)) * H := by
  obtain ⟨q, hq⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := a n) (p := pp (n + 1))
  refine ⟨(pp (n + 1)).eval (a n), eval_pp_mem _ _ (a_mem n), ?_⟩
  -- the tail terms are divisible by `X - aₙ`
  set R : ℕ → Shat := fun i => C (C (x (i + (n + 1) + 1))) *
    ((∏ j ∈ (Finset.range (i + (n + 1))).erase n, (Polynomial.X - Polynomial.C (a j)) :
      Polynomial (PowerSeries K)) : Shat)
  have hR : (fun i => T (i + (n + 1))) = fun i => (X - C (a n)) * R i := by
    funext i
    simp only [T, R, Pp]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr (by omega : n < i + (n + 1))),
      Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
    ring
  have hpp : ((pp (n + 1) : Polynomial (PowerSeries K)) : Shat) =
      C ((pp (n + 1)).eval (a n)) + (X - C (a n)) * (q : Shat) := by
    nth_rewrite 1 [eq_add_of_sub_eq' hq]
    rw [Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_mul,
      Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
  refine ⟨(q : Shat) + C ((X : PowerSeries K) ^ (n + 1)) * tsumT R, ?_⟩
  rw [G, tsumT_split T (n + 1), ← coe_pp, hpp, hR, tsumT_mul]
  ring

/-! ### The constant term of `G` is not in `V` -/

/-- `s i = Σ_{j<i} (j + 1)`. -/
def s (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, (j + 1)

theorem strictMono_add_s : StrictMono fun i => i + s i :=
  strictMono_nat_of_lt_succ fun i => by simp only [s, Finset.sum_range_succ]; omega

theorem constantCoeff_T (i : ℕ) :
    coeff 0 (T i) = C (x (i + 1) * (-1) ^ i) * X ^ s i := by
  rw [T, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_C,
    ← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero,
    Pp, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, a]
  rw [Finset.prod_neg, Finset.prod_pow_eq_pow_sum, Finset.card_range, map_mul, map_pow, map_neg,
    map_one]
  simp only [s]
  ring

theorem coeff_constantCoeff_G (N : ℕ) :
    coeff (N + s N) (coeff 0 G) = x (N + 1) * (-1) ^ N := by
  rw [G, coeff_tsumT, coeff_mk, Finset.sum_eq_single N]
  · rw [constantCoeff_T, coeff_C_mul_X_pow, ite_eq_left (by omega)]
  · intro i hi hiN
    rw [constantCoeff_T, coeff_C_mul_X_pow, ite_eq_right]
    intro h
    have hi' : i ≤ N + s N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact hiN (strictMono_add_s.injective (show i + s i = N + s N by omega))
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- **`G(0) ∉ V`.** -/
theorem constantCoeff_G_notMem : coeff 0 G ∉ V := by
  rintro ⟨N, hN⟩
  have h := hN (N + s N)
  rw [coeff_constantCoeff_G] at h
  have h1 : ((-1 : K) ^ N) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have : x (N + 1) ∈ E N := by
    have := (E N).mul_mem h (pow_mem (neg_mem (E N).one_mem) N)
    rwa [mul_assoc, ← pow_two, h1, mul_one] at this
  exact x_notMem_E (by omega) this

/-- **`1, G` are linearly independent over `S`.** -/
theorem eq_zero_of_add_mul_G {α β : R_100247} (h : ι α + ι β * G = 0) : β = 0 := by
  by_contra hβ
  set m := β.order.toNat
  have hc := congrArg (coeff m) h
  rw [map_add, coeff_mul, Finset.sum_eq_single (m, 0), map_zero] at hc
  · have hm : (coeff m β : V) ≠ 0 := by
      have := constantCoeff_divXPowOrder_eq_zero_iff (f := β)
      rw [constantCoeff_divXPowOrder] at this
      exact fun h0 => hβ (this.mp h0)
    have hmK : ((coeff m β : V) : PowerSeries K) ≠ 0 := fun h0 => hm (Subtype.ext h0)
    rw [coeff_ι, coeff_ι] at hc
    apply constantCoeff_G_notMem
    refine mem_of_mul_mem (coeff m β).property hmK ?_
    rw [eq_neg_of_add_eq_zero_right hc]
    exact V.neg_mem (coeff m α).property
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hi : i < m := by
      rcases Nat.lt_or_ge i m with h | h
      · exact h
      · exact absurd (Prod.ext (by simp; omega) (by simp; omega)) hne
    rw [coeff_ι, coeff_of_lt_order_toNat _ hi]
    simp
  · simp

/-! ### Evaluations -/

theorem constantCoeff_a (n : ℕ) : PowerSeries.constantCoeff (a n) = 0 := by
  simp [a]

/-- `evₙ : Ŝ → K⟦t⟧`, `X ↦ aₙ`. -/
noncomputable def ev (n : ℕ) : Shat →+* PowerSeries K :=
  (R_100247.PowerSeriesEval.ev K (a n) (constantCoeff_a n)).toRingHom

theorem ev_C (n : ℕ) (c : PowerSeries K) : ev n (C c) = c := R_100247.PowerSeriesEval.ev_C _ _ _ _

theorem ev_X (n : ℕ) : ev n X = a n := R_100247.PowerSeriesEval.ev_X _ _ _

theorem ev_sub (n : ℕ) : ev n (X - C (a n)) = 0 := by
  rw [map_sub, ev_C, ev_X, sub_self]

/-- **Every nonzero `f ∈ Ŝ` survives some evaluation `evₙ`.** -/
theorem exists_ev_ne_zero {f : Shat} (hf : f ≠ 0) : ∃ n, ev n f ≠ 0 := by
  have hg : PowerSeries.constantCoeff (divXPowOrder f) ≠ 0 := by
    rwa [Ne, constantCoeff_divXPowOrder_eq_zero_iff]
  obtain ⟨e, he⟩ := PowerSeries.exists_coeff_ne_zero_iff_ne_zero.mpr hg
  refine ⟨e, ?_⟩
  rw [← X_pow_order_mul_divXPowOrder (f := f), map_mul, map_pow, ev_X]
  refine mul_ne_zero (pow_ne_zero _ (by simp [a])) ?_
  rw [eq_shift_mul_X_add_const (divXPowOrder f), map_add, map_mul, ev_X, ev_C]
  intro h0
  apply he
  have := congrArg (coeff e) h0
  rwa [map_add, mul_comm, a, coeff_X_pow_mul', ite_eq_right (by omega), zero_add, map_zero] at this

/-! ### The algebra `B = S[G]` -/

/-- `Ŝ` as an `S`-algebra. -/
@[instance_reducible]
noncomputable def algS : Algebra (R_100247) Shat := ι.toAlgebra

attribute [local instance] algS

theorem algebraMap_eq : algebraMap (R_100247) Shat = ι := rfl

/-- `B = S[G] ⊆ Ŝ`. -/
noncomputable def B : Subalgebra (R_100247) Shat := Algebra.adjoin (R_100247) {G}

theorem G_sq : ∃ F : R_100247, G ^ 2 = ι F := by
  obtain ⟨F, hF⟩ := sq_mem_range G
  exact ⟨F, hF.symm⟩

theorem exists_decomp_of_mem_B {y : Shat} (hy : y ∈ B) :
    ∃ y₀ y₁ : R_100247, y = ι y₀ + ι y₁ * G := by
  obtain ⟨F, hF⟩ := G_sq
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact ⟨0, 1, by simp [hx]⟩
  | algebraMap r => exact ⟨r, 0, by simp [algebraMap_eq]⟩
  | add x y _ _ hx hy =>
    obtain ⟨x₀, x₁, rfl⟩ := hx
    obtain ⟨y₀, y₁, rfl⟩ := hy
    exact ⟨x₀ + y₀, x₁ + y₁, by simp only [map_add]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x₀, x₁, rfl⟩ := hx
    obtain ⟨y₀, y₁, rfl⟩ := hy
    refine ⟨x₀ * y₀ + x₁ * y₁ * F, x₀ * y₁ + x₁ * y₀, ?_⟩
    simp only [map_add, map_mul]
    linear_combination ι x₁ * ι y₁ * hF

instance : Algebra.FiniteType (R_100247) B :=
  Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton G)

/-- `evₙ` restricted to `B`. -/
noncomputable def φ (n : ℕ) : B →+* PowerSeries K := (ev n).comp (B.val : B →+* Shat)

instance (n : ℕ) : (RingHom.ker (φ n)).IsPrime := RingHom.ker_isPrime _

/-- The prime `Qₙ = ker(evₙ|_B)`. -/
noncomputable def Q (n : ℕ) : PrimeSpectrum B := ⟨RingHom.ker (φ n), RingHom.ker_isPrime _⟩

/-- If `z² = π² h` in a domain whose localization at `P` is an integrally closed domain, then
`π` divides `z` after multiplying by an element outside `P`. -/
private theorem exists_mul_eq_of_sq_eq {R : Type*} [CommRing R] [NoZeroDivisors R]
    (P : Ideal R) [P.IsPrime] [IsDomain (Localization.AtPrime P)]
    [IsIntegrallyClosed (Localization.AtPrime P)] {z π h : R} (hrel : z ^ 2 = π ^ 2 * h) :
    ∃ b s : R, s ∈ P.primeCompl ∧ z * s = π * b := by
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (R := Localization.AtPrime P)
    (a := algebraMap R _ π) (b := algebraMap R _ z) two_ne_zero).mp
    ⟨algebraMap R _ h, by rw [← map_pow, hrel, map_mul, map_pow]⟩
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
  have hinj : Function.Injective (algebraMap R (Localization.AtPrime P)) :=
    IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors P)
  refine ⟨b, s, s.property, hinj ?_⟩
  rw [map_mul, hy, map_mul, mul_assoc, IsLocalization.mk'_spec]

/-- **`B_{Qₙ}` is not regular**: it is not even integrally closed. -/
theorem not_mem_regularLocus (n : ℕ) : Q n ∉ regularLocus B := by
  intro hreg
  change IsRegularLocalRing (Localization.AtPrime (RingHom.ker (φ n))) at hreg
  set L := Localization.AtPrime (RingHom.ker (φ n))
  have : IsDomain L := isDomain_of_isRegularLocalRing L
  have : IsIntegrallyClosed L := IsRegularLocalRing.isIntegrallyClosed L
  obtain ⟨c, hcV, H, hG⟩ := exists_G_decomp n
  obtain ⟨F, hF⟩ := G_sq
  obtain ⟨h', hh'⟩ := sq_mem_range H
  set c' : R_100247 := C ⟨c, hcV⟩
  set π' : R_100247 := X - C ⟨a n, a_mem n⟩
  have hc' : ι c' = C c := ι_C _
  have hπ' : ι π' = X - C (a n) := by rw [RingHom.map_sub, ι_X, ι_C]
  have hGB : G ∈ B := Algebra.subset_adjoin rfl
  let zB : B := ⟨G - C c, B.sub_mem hGB (by rw [← hc']; exact B.algebraMap_mem c')⟩
  have hrel : zB ^ 2 = (algebraMap (R_100247) B π') ^ 2 * algebraMap (R_100247) B h' := by
    apply Subtype.ext
    change (G - C c) ^ 2 = (ι π') ^ 2 * ι h'
    rw [hπ', hh', hG]
    ring
  obtain ⟨b, s, hsP, heqB⟩ := exists_mul_eq_of_sq_eq (RingHom.ker (φ n)) hrel
  have heq : (G - C c) * (s : Shat) = ι π' * (b : Shat) := congrArg Subtype.val heqB
  obtain ⟨s₀, s₁, hs⟩ := exists_decomp_of_mem_B s.property
  obtain ⟨b₀, b₁, hb⟩ := exists_decomp_of_mem_B b.property
  have hlin : ι (s₁ * F - c' * s₀ - π' * b₀) + ι (s₀ - c' * s₁ - π' * b₁) * G = 0 := by
    rw [hs, hb, ← hc'] at heq
    simp only [map_sub, map_mul]
    linear_combination heq - ι s₁ * hF
  have h0 := eq_zero_of_add_mul_G hlin
  have hs0 : s₀ = c' * s₁ + π' * b₁ := by linear_combination h0
  apply hsP
  change ev n (s : Shat) = 0
  have hevG : ev n G = ev n (C c) := by rw [hG, map_add, map_mul, ev_sub, zero_mul, add_zero]
  have hevπ : ev n (ι π') = 0 := by rw [hπ', ev_sub]
  rw [hs, hs0]
  simp only [map_add, map_mul, hevπ, hevG, hc', zero_mul, add_zero]
  have h2 : (2 : PowerSeries K) = 0 := CharP.cast_eq_zero _ 2
  linear_combination (ev n (C c) * ev n (ι s₁)) * h2

/-- The generic point of `B` is regular. -/
theorem bot_mem_regularLocus : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum B) ∈ regularLocus B := by
  change IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal B))
  have : IsFractionRing B (Localization.AtPrime (⊥ : Ideal B)) := by
    simpa [Ideal.primeCompl_bot] using Localization.isLocalization (M := (⊥ : Ideal B).primeCompl)
  let : Field (Localization.AtPrime (⊥ : Ideal B)) := IsFractionRing.toField B
  infer_instance

/-- **`V⟦X⟧` is not J-2**, where `V` is Nagata's DVR. -/
theorem not_isJ2_powerSeries : ¬ IsJ2 (R_100247) := by
  intro h
  have hopen : IsOpen (regularLocus B) :=
    isClosed_compl_iff.mp (h B inferInstance)
  obtain ⟨_, ⟨g, rfl⟩, hmem, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      bot_mem_regularLocus hopen
  have hg : (g : Shat) ≠ 0 := by
    intro h0
    apply hmem
    change g ∈ (⊥ : Ideal B)
    rw [Ideal.mem_bot]
    exact Subtype.ext h0
  obtain ⟨n, hn⟩ := exists_ev_ne_zero hg
  exact not_mem_regularLocus n (hsub (show g ∉ RingHom.ker (φ n) from hn))

end R_100247.NagataDVR

end DartLean
