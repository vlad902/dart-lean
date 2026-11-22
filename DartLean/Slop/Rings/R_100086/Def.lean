module

public import DartLean.Slop.Idealization.TrivSqZeroExtComm
public import DartLean.Slop.RingTheorems.T_165
public import DartLean.Slop.Framework.RingRelation
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

/-! # A uniform ring whose power series ring has infinite uniform dimension

`A := ℚ[y]`, `E := ℚ[y, y⁻¹] ⧸ ℚ[y]` the `y`-Prüfer module, modelled as `ℕ →₀ ℚ` (coordinate
`t` = coefficient of `z_{t+1} = y^{-(t+1)}`) with `y` acting as the shift `(y·e) t = e (t + 1)`,
and `R := A ⋉ E`.

* `R` is **uniform** (`P_105_left_R`): `E` is faithful and every nonzero `e ∈ E` has an
  `A`-multiple equal to the socle generator `z₁`, so `inr z₁` lies in every nonzero ideal.
* `R⟦X⟧` has **infinite uniform dimension** (`not_P_85_left_RX`): for `r ≥ 1` let
  `V_r := Σ_t (0, z_{t+1}) X^{r t}`.  Then `(y, 0)·V_r = X^r·V_r`, and the principal ideals
  `R⟦X⟧·V_r` are independent.  For `W` in `R⟦X⟧·V_r` write `λ_{j,t}(W)` for the
  `z_{t+1}`-coordinate of the `X^j`-coefficient; `y W = X^r W` gives the shift rule
  `λ_{j,t}(W) = [r t ≤ j] λ_{j - r t, 0}(W)`.  If `Σ_r W_r = 0` with some `W_r ≠ 0`, take the
  least such `r₀`, the least `o` with `λ_{o,0}(W_{r₀}) ≠ 0`, and `t = o + 1`: at
  `j = r₀ t + o` only `W_{r₀}` contributes to `λ_{j,t}`, a contradiction.

Hence `MP_14` (power series) fails for both `P_85` and `P_105`.
-/

noncomputable section

namespace DartLean

namespace R_100086

open TrivSqZeroExt

/-- `A = ℚ[y]`. -/
abbrev A : Type := Polynomial ℚ

/-- The shift `(S e) t = e (t + 1)`, i.e. multiplication by `y` on the Prüfer module. -/
def S : Module.End ℚ (ℕ →₀ ℚ) := Finsupp.lcomapDomain (· + 1) (add_left_injective 1)

theorem S_apply (e : ℕ →₀ ℚ) (t : ℕ) : S e t = e (t + 1) := rfl

theorem S_pow_apply (i : ℕ) (e : ℕ →₀ ℚ) (t : ℕ) : (S ^ i) e t = e (t + i) := by
  induction i generalizing e with
  | zero => rfl
  | succ i ih => rw [pow_succ, mul_apply_eq_comp, ih, S_apply, add_assoc]

/-- The `y`-Prüfer module `ℚ[y, y⁻¹] ⧸ ℚ[y]` (type synonym for `ℕ →₀ ℚ`). -/
def E : Type := ℕ →₀ ℚ

instance : AddCommGroup E := inferInstanceAs (AddCommGroup (ℕ →₀ ℚ))

/-- Identity, `E → ℕ →₀ ℚ`. -/
def ofE (x : E) : ℕ →₀ ℚ := x

/-- Identity, `ℕ →₀ ℚ → E`. -/
def toE (x : ℕ →₀ ℚ) : E := x

theorem ofE_injective : Function.Injective ofE := fun _ _ h => h

theorem ofE_add (x y : E) : ofE (x + y) = ofE x + ofE y := rfl

theorem ofE_zero : ofE 0 = 0 := rfl

theorem ofE_toE (x : ℕ →₀ ℚ) : ofE (toE x) = x := rfl

instance : SMul A E := ⟨fun f e => toE (Polynomial.aeval S f (ofE e))⟩

theorem ofE_smul (f : A) (e : E) : ofE (f • e) = Polynomial.aeval S f (ofE e) := rfl

instance : Module A E where
  one_smul e := by apply ofE_injective; rw [ofE_smul, map_one]; rfl
  mul_smul f g e := by apply ofE_injective; rw [ofE_smul, ofE_smul, ofE_smul, map_mul]; rfl
  smul_zero f := by apply ofE_injective; rw [ofE_smul, ofE_zero, map_zero]
  smul_add f x y := by apply ofE_injective; rw [ofE_smul, ofE_add, map_add]; rfl
  add_smul f g e := by apply ofE_injective; rw [ofE_smul, map_add]; rfl
  zero_smul e := by apply ofE_injective; rw [ofE_smul, map_zero]; rfl

instance : Module Aᵐᵒᵖ E := oppositeModuleOfComm _ _
instance : IsCentralScalar A E := ⟨fun _ _ => rfl⟩

theorem X_smul_apply (e : E) (t : ℕ) : ofE ((Polynomial.X : A) • e) t = ofE e (t + 1) := by
  rw [ofE_smul, Polynomial.aeval_X, S_apply]

theorem smul_apply (f : A) (e : E) (t : ℕ) :
    ofE (f • e) t = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * ofE e (t + i) := by
  rw [ofE_smul, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Finsupp.smul_apply, S_pow_apply, smul_eq_mul]

/-- The socle generator `z₁`. -/
def m₀ : E := toE (Finsupp.single 0 1)

theorem m₀_ne_zero : m₀ ≠ 0 := fun h => by
  have := congrArg (fun x => ofE x 0) h
  simp [m₀, ofE_toE, ofE_zero] at this

/-- Every nonzero `e ∈ E` has an `A`-multiple equal to `z₁`. -/
theorem exists_smul_eq_m₀ {e : E} (he : e ≠ 0) : ∃ f : A, f • e = m₀ := by
  have hs : (ofE e).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => he (ofE_injective h)
  set n := (ofE e).support.max' hs
  have hn : ofE e n ≠ 0 := Finsupp.mem_support_iff.mp ((ofE e).support.max'_mem hs)
  refine ⟨Polynomial.C (ofE e n)⁻¹ * Polynomial.X ^ n, ofE_injective (Finsupp.ext fun t => ?_)⟩
  rw [mul_smul, ofE_smul (Polynomial.C _), Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, one_apply_eq_self, Finsupp.smul_apply, ofE_smul,
    map_pow, Polynomial.aeval_X, S_pow_apply, m₀, ofE_toE, Finsupp.single_apply]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [zero_add, smul_eq_mul, inv_mul_cancel₀ hn, ite_eq_left rfl]
  · have : ofE e (t + n) = 0 := Finsupp.notMem_support_iff.mp fun hm =>
      absurd ((ofE e).support.le_max' _ hm) (by omega)
    rw [this, smul_zero, ite_eq_right (by omega)]

/-- `E` is faithful. -/
theorem exists_smul_ne_zero {f : A} (hf : f ≠ 0) : ∃ m : E, f • m ≠ 0 := by
  refine ⟨toE (Finsupp.single f.natDegree 1), fun h => ?_⟩
  have := congrArg (fun x => ofE x 0) h
  simp only [smul_apply, ofE_toE, zero_add, Finsupp.single_apply, ofE_zero,
    Finsupp.coe_zero, Pi.zero_apply, mul_ite, mul_one, mul_zero] at this
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.self_mem_range_succ _)] at this
  exact hf (Polynomial.leadingCoeff_eq_zero.mp this)

/-- `R = A ⋉ E = ℚ[y] ⋉ (ℚ[y, y⁻¹] ⧸ ℚ[y])`. -/
abbrev R : Type := TrivSqZeroExt A E

theorem mul_inr (z : R) (m : E) : z * inr m = inr (z.fst • m) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_mul, fst_inr, mul_zero, fst_inr]
  · rw [snd_mul, snd_inr, fst_inr, MulOpposite.op_zero, zero_smul, add_zero, snd_inr]

theorem inr_m₀_ne_zero : (inr m₀ : R) ≠ 0 := fun h =>
  m₀_ne_zero (by simpa using congrArg TrivSqZeroExt.snd h)

/-- **Every nonzero ideal of `R` contains `(0, z₁)`.** -/
theorem inr_m₀_mem (I : Ideal R) (hI : I ≠ ⊥) : inr m₀ ∈ I := by
  have key : ∀ e : E, e ≠ 0 → inr e ∈ I → inr m₀ ∈ I := fun e he heI => by
    obtain ⟨f, hf⟩ := exists_smul_eq_m₀ he
    have : (inl f : R) * inr e ∈ I := I.mul_mem_left _ heI
    rwa [mul_inr, fst_inl, hf] at this
  obtain ⟨z, hzI, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  by_cases hfz : z.fst = 0
  · have hsnd : z.snd ≠ 0 := fun h => hz (TrivSqZeroExt.ext (by rw [hfz, fst_zero])
      (by rw [h, snd_zero]))
    have hzeq : z = inr z.snd := TrivSqZeroExt.ext (by rw [hfz, fst_inr]) (by rw [snd_inr])
    exact key _ hsnd (hzeq ▸ hzI)
  · obtain ⟨m, hm⟩ := exists_smul_ne_zero hfz
    have : z * inr m ∈ I := I.mul_mem_right _ hzI
    rw [mul_inr] at this
    exact key _ hm this

instance : Nontrivial R := ⟨⟨inr m₀, 0, inr_m₀_ne_zero⟩⟩

/-- **`R = ℚ[y] ⋉ E` is uniform.** -/
theorem P_105_left_R : P_105.left R :=
  ⟨inferInstance, fun I J hI hJ h => inr_m₀_ne_zero (by
    have : inr m₀ ∈ I ⊓ J := ⟨inr_m₀_mem I hI, inr_m₀_mem J hJ⟩
    rwa [h, Ideal.mem_bot] at this)⟩

/-- **`R` has finite (indeed unit) uniform dimension.** -/
theorem P_85_left_R : P_85.left R := T_165 P_105_left_R

/-! ### The power series ring `R⟦X⟧` -/

open PowerSeries

/-- `λ_{j,t}(W)`: the `z_{t+1}`-coordinate of the `X^j`-coefficient of `W`. -/
def lam (j t : ℕ) : R⟦X⟧ →+ ℚ :=
  AddMonoidHom.mk' (fun W => ofE (coeff j W).snd t) fun W W' => by
    rw [map_add, snd_add, ofE_add, Finsupp.add_apply]

theorem lam_apply (j t : ℕ) (W : R⟦X⟧) : lam j t W = ofE (coeff j W).snd t := rfl

/-- `y` as a constant power series. -/
def Y : R⟦X⟧ := PowerSeries.C (inl Polynomial.X)

theorem lam_Y_mul (j t : ℕ) (W : R⟦X⟧) : lam j t (Y * W) = lam j (t + 1) W := by
  rw [lam_apply, lam_apply, Y, coeff_C_mul, inl_mul_eq_smul, snd_smul, X_smul_apply]

theorem lam_X_pow_mul (r j t : ℕ) (W : R⟦X⟧) :
    lam j t (X ^ r * W) = if r ≤ j then lam (j - r) t W else 0 := by
  rw [lam_apply, coeff_X_pow_mul']
  split_ifs
  · rfl
  · rfl

/-- The `A⟦X⟧`-cyclic generator `V_r := Σ_t (0, z_{t+1}) X^{r t}`. -/
def eE (r j : ℕ) : E := toE (if r ∣ j then Finsupp.single (j / r) 1 else 0)

theorem eE_apply {r : ℕ} (hr : 0 < r) (j t : ℕ) :
    ofE (eE r j) t = if j = r * t then 1 else 0 := by
  rw [eE, ofE_toE]
  split_ifs with h1 h2 h2
  · obtain ⟨c, rfl⟩ := h1
    obtain rfl := Nat.eq_of_mul_eq_mul_left hr h2
    rw [Nat.mul_div_cancel_left _ hr, Finsupp.single_eq_same]
  · obtain ⟨c, rfl⟩ := h1
    rw [Nat.mul_div_cancel_left _ hr, Finsupp.single_apply, ite_eq_right]
    rintro rfl; exact h2 rfl
  · exact absurd ⟨t, h2⟩ h1
  · rfl

/-- `V_r`. -/
def V (r : ℕ) : R⟦X⟧ := PowerSeries.mk fun j => inr (eE r j)

theorem Y_mul_V {r : ℕ} (hr : 0 < r) : Y * V r = X ^ r * V r := by
  refine PowerSeries.ext fun j => ?_
  rw [Y, coeff_C_mul, coeff_X_pow_mul', V, coeff_mk, inl_mul_inr]
  refine TrivSqZeroExt.ext ?_ ?_
  · split_ifs <;> simp
  · apply ofE_injective
    ext t
    change ofE ((Polynomial.X : A) • eE r j) t = ofE (snd (ite _ _ _)) t
    rw [X_smul_apply, eE_apply hr]
    have hm : r * (t + 1) = r * t + r := mul_add_one r t
    by_cases hj : r ≤ j
    · rw [ite_eq_left hj, coeff_mk, snd_inr, eE_apply hr]
      exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl
    · rw [ite_eq_right hj, snd_zero, ofE_zero, Finsupp.coe_zero, Pi.zero_apply, ite_eq_right]
      omega

theorem V_ne_zero {r : ℕ} (hr : 0 < r) : V r ≠ 0 := fun h => by
  have := congrArg (lam 0 0) h
  rw [map_zero, lam_apply, V, coeff_mk, snd_inr, eE_apply hr, ite_eq_left (by simp)] at this
  exact one_ne_zero this

/-- The two properties of elements of `R⟦X⟧·V_r` that the independence argument uses. -/
structure Good (r : ℕ) (W : R⟦X⟧) : Prop where
  fst_eq : ∀ j, (coeff j W).fst = 0
  Y_mul : Y * W = X ^ r * W

theorem good_of_mem {r : ℕ} (hr : 0 < r) {W : R⟦X⟧} (hW : W ∈ Ideal.span {V r}) : Good r W := by
  obtain ⟨G, rfl⟩ := Ideal.mem_span_singleton'.mp hW
  refine ⟨fun j => ?_, by rw [mul_left_comm, Y_mul_V hr, mul_left_comm]⟩
  rw [coeff_mul, fst_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [fst_mul, V, coeff_mk, fst_inr, mul_zero]

/-- The shift rule `λ_{j,t}(W) = [r t ≤ j] λ_{j - r t, 0}(W)`. -/
theorem lam_shift {r : ℕ} {W : R⟦X⟧} (hW : Good r W) (t j : ℕ) :
    lam j t W = if r * t ≤ j then lam (j - r * t) 0 W else 0 := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    rw [← lam_Y_mul, hW.Y_mul, lam_X_pow_mul]
    split_ifs with h1 h2 h2
    · rw [ih, ite_eq_left (by rw [Nat.mul_succ] at h2; omega)]
      congr 2
      rw [Nat.mul_succ]; omega
    · rw [ih, ite_eq_right (by rw [Nat.mul_succ] at h2; omega)]
    · exact absurd h2 (by rw [Nat.mul_succ]; omega)
    · rfl

theorem eq_zero_of_lam {r : ℕ} {W : R⟦X⟧} (hW : Good r W) (h : ∀ m, lam m 0 W = 0) :
    W = 0 := by
  refine PowerSeries.ext fun j => ?_
  refine TrivSqZeroExt.ext (by rw [hW.fst_eq, map_zero, fst_zero])
    (ofE_injective (Finsupp.ext fun t => ?_))
  change lam j t W = ofE (snd (coeff j 0)) t
  rw [map_zero, snd_zero, ofE_zero, Finsupp.coe_zero, Pi.zero_apply, lam_shift hW]
  split_ifs
  · exact h _
  · rfl

/-- **Main lemma.**  If `W_n ∈ R⟦X⟧·V_{n+1}` for `n ∈ s` and `Σ_{n ∈ s} W_n = 0`, then every
`W_n = 0` (leading-term argument). -/
theorem eq_zero_of_sum_eq_zero (s : Finset ℕ) (W : ℕ → R⟦X⟧)
    (hW : ∀ n ∈ s, Good (n + 1) (W n)) (hsum : ∑ n ∈ s, W n = 0) : ∀ n ∈ s, W n = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  set s' := s.filter fun n => ∃ m, lam m 0 (W n) ≠ 0
  have hs' : s'.Nonempty := by
    obtain ⟨n, hn, hne⟩ := hcon
    refine ⟨n, Finset.mem_filter.mpr ⟨hn, ?_⟩⟩
    by_contra h
    push Not at h
    exact hne (eq_zero_of_lam (hW n hn) h)
  set n₀ := s'.min' hs'
  have hn₀ : n₀ ∈ s' := s'.min'_mem hs'
  have hn₀s : n₀ ∈ s := (Finset.mem_filter.mp hn₀).1
  have hex : ∃ m, lam m 0 (W n₀) ≠ 0 := (Finset.mem_filter.mp hn₀).2
  set o := Nat.find hex
  have ho : lam o 0 (W n₀) ≠ 0 := Nat.find_spec hex
  have key := congrArg (lam ((n₀ + 1) * (o + 1) + o) (o + 1)) hsum
  rw [map_zero, map_sum, Finset.sum_eq_single_of_mem n₀ hn₀s] at key
  · rw [lam_shift (hW n₀ hn₀s), ite_eq_left (by omega), Nat.add_sub_cancel_left] at key
    exact ho key
  · intro n hn hne
    rw [lam_shift (hW n hn)]
    split_ifs with hle
    · by_cases hn' : n ∈ s'
      · have : n₀ ≤ n := s'.min'_le n hn'
        have : n₀ + 1 ≤ n := by omega
        have : (n₀ + 2) * (o + 1) ≤ (n + 1) * (o + 1) := Nat.mul_le_mul_right _ (by omega)
        exfalso
        rw [add_mul, add_mul] at this hle
        omega
      · have : ¬ ∃ m, lam m 0 (W n) ≠ 0 := fun h => hn' (Finset.mem_filter.mpr ⟨hn, h⟩)
        push Not at this
        exact this _
    · rfl

/-- **`R⟦X⟧` has infinite uniform dimension**: the principal ideals `R⟦X⟧·V_{n+1}` are an
independent family of nonzero ideals. -/
theorem not_P_85_left_RX : ¬ P_85.left R⟦X⟧ := by
  dsimp only [P_85, RingProperty.left]
  refine not_not.mpr ⟨fun n => Ideal.span {V (n + 1)}, fun n h => ?_, ?_⟩
  · exact V_ne_zero n.succ_pos (Ideal.span_singleton_eq_bot.mp h)
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum
    exact eq_zero_of_sum_eq_zero s v (fun n hn => good_of_mem n.succ_pos (hv n hn)) hsum

/-- **`R⟦X⟧` is not uniform.** -/
theorem not_P_105_left_RX : ¬ P_105.left R⟦X⟧ := fun h => not_P_85_left_RX (T_165 h)

theorem powerSeriesOf : PowerSeriesOf R⟦X⟧ R := ⟨RingEquiv.refl _⟩

end R_100086

end DartLean
