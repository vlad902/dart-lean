module

public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.RingProperties.P_170.Def
public import DartLean.Slop.Rings.R_115.DischingerMullerRing
public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.PI.AbstractMatrixUnitPI
public import DartLean.Slop.PI.PISurjective
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.Divisibility.ACCPChain

@[expose] public section

/-! # `R_115`: ring-property facts

Proofs of `P_m` facts about `R_115` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

namespace R_115

open _root_.TrivSqZeroExt SkewInversePoly LeftSkewPowerSeries

variable (prm : R_115.Param.{u})

/-- `(0, X⁻¹c) · (dX, 0) = (0, X⁰ β(c d))`, Dischinger–Müller (5). -/
theorem inr_single_one_mul_inl_monomial (c d : R_115.Coeffs prm) :
    (inr (single 1 c) * inl (monomial 1 d) :
        TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))
      = inr (single 0 (R_115.beta prm (c * d))) := by
  rw [inr_mul_inl]
  exact congrArg inr (rightAct_single_one_monomial_one c d)

theorem inr_single_mul_inl_C (i : ℕ) (c k : R_115.Coeffs prm) :
    (inr (single i c) * inl (C k) : TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))
      = inr (single i (c * k)) := by
  rw [inr_mul_inl]
  exact congrArg inr (rightAct_single_C i c k)

end R_115

/-- **`RING_000115` is not semicommutative** (`PROP_000032`).  Take `0 ≠ u ∈ U = ker β`,
`a = (0, X⁻¹u)`, `b = (X, 0)`.  By Dischinger–Müller (5), `ab = (0, X⁰β(u)) = 0`, while
`a (u⁻¹, 0) b = (0, X⁻¹)(X, 0) = (0, X⁰β(1)) = (0, X⁰) ≠ 0`. -/
@[dart_ring_property]
theorem not_P_32_R_115 (prm : R_115.Param.{u}) : ¬ P_32 (R_115 prm) := by
  change ¬ ∀ a b : TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm), a * b = 0 → ∀ x, a * x * b = 0
  intro h
  obtain ⟨u, hu, hbu⟩ := R_115.exists_ker_beta prm
  have hab := h (TrivSqZeroExt.inr (SkewInversePoly.single 1 u))
    (TrivSqZeroExt.inl (LeftSkewPowerSeries.monomial 1 1)) (by
      rw [R_115.inr_single_one_mul_inl_monomial, mul_one, hbu]
      ext <;> simp)
    (TrivSqZeroExt.inl (LeftSkewPowerSeries.C u⁻¹))
  rw [R_115.inr_single_mul_inl_C, mul_inv_cancel₀ hu,
    R_115.inr_single_one_mul_inl_monomial, mul_one, R_115.beta_one] at hab
  exact DartLean.R_115.P78.inr_single_ne_zero prm hab

end

section

namespace R_115

open _root_.TrivSqZeroExt

variable (prm : R_115.Param.{u})

local notation "Rg" => TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)

/-- The square-zero ideal `0 ⋉ E = ker fst`. -/
noncomputable def N : TwoSidedIdeal Rg := TwoSidedIdeal.ker (R_115.fstHom prm)

theorem mem_N (x : Rg) : x ∈ N prm ↔ x.fst = 0 := by
  simp [N, TwoSidedIdeal.mem_ker]

/-- `0 ⋉ E` lies in every prime ideal: `x (·) x = 0` for `x ∈ 0 ⋉ E`. -/
theorem N_le {Q : TwoSidedIdeal Rg} (hQ : IsPrimeIdeal Q) : N prm ≤ Q := by
  intro x hx
  rw [mem_N] at hx
  have hx' : x = inr x.snd := TrivSqZeroExt.ext hx rfl
  have key : ∀ r : Rg, x * r * x ∈ Q := fun r => by
    have : x * r * x = 0 := by
      rw [hx', mul_assoc]
      refine TrivSqZeroExt.ext ?_ ?_
      · simp
      · simp
    rw [this]; exact Q.zero_mem
  exact (hQ.2 x x key).elim id id

/-- `0 ⋉ E` is prime, since `R / (0 ⋉ E) ≅ S` is a domain. -/
theorem N_prime : IsPrimeIdeal (N prm) := by
  refine ⟨fun h => ?_, fun a b hab => ?_⟩
  · have : (1 : Rg) ∈ N prm := by rw [h]; trivial
    rw [mem_N] at this
    exact one_ne_zero (α := R_115.Series prm) this
  · have h1 := (mem_N prm _).1 (hab 1)
    rw [mul_one, fst_mul] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact Or.inl ((mem_N prm _).2 h)
    · exact Or.inr ((mem_N prm _).2 h)

end R_115

/-- **`RING_000115` is 2-primal** (`PROP_000034`).  The nilpotent ideal `0 ⋉ E` (square zero) lies
in every prime ideal, and is itself prime because `R/(0 ⋉ E) ≅ S = K[[X; α]]` is a domain
(`LeftSkewPowerSeries.noZeroDivisors`).  So `0 ⋉ E` is the unique minimal prime, and it is
completely prime. -/
@[dart_ring_property]
theorem P_34_R_115 (prm : R_115.Param.{u}) : P_34 (R_115 prm) := by
  change ∀ P : TwoSidedIdeal (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)),
    Minimal IsPrimeIdeal P → P.asIdeal.IsPrime
  intro P hP
  have hNP := R_115.N_le prm hP.1
  have hPN := hP.2 (R_115.N_prime prm) hNP
  have hmem : ∀ x, x ∈ P ↔ x.fst = 0 := fun x =>
    ⟨fun h => (R_115.mem_N prm x).1 (hPN h), fun h => hNP ((R_115.mem_N prm x).2 h)⟩
  refine Ideal.isPrime_iff.2 ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have : (1 : TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)) ∈ P.asIdeal := by
      rw [h]; trivial
    rw [TwoSidedIdeal.mem_asIdeal, hmem] at this
    exact one_ne_zero (α := R_115.Series prm) this
  · rw [TwoSidedIdeal.mem_asIdeal, hmem, TrivSqZeroExt.fst_mul] at hab
    rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_asIdeal, hmem, hmem]
    exact mul_eq_zero.mp hab

end

section

namespace R_115

open LeftSkewPowerSeries

variable (prm : R_115.Param.{u})

/-- `Yᵃ` as a Laurent series. -/
noncomputable abbrev Yp (a : ℤ) : R_115.Coeffs prm := HahnSeries.single a (1 : prm.L)

theorem monomial_mul_monomial (a b : ℕ) (c d : R_115.Coeffs prm) :
    (monomial a c : R_115.Series prm) * monomial b d
      = monomial (a + b) (c * (⇑(R_115.alpha prm))^[a] d) := by
  ext m
  rw [coeff_monomial_mul, coeff_monomial, coeff_monomial]
  split_ifs <;> first | rfl | omega | rw [_root_.iterate_map_zero, mul_zero]

theorem iterate_alpha_Yp (t : ℕ) (e : ℤ) :
    (⇑(R_115.alpha prm))^[t] (Yp prm e) = Yp prm ((prm.n : ℤ) ^ t * e) := by
  induction t generalizing e with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, Yp, R_115.alpha_single, ← Yp, ih, pow_succ, mul_assoc]

/-- The substitution `xⱼ ↦ Yʲ Xᵗ`. -/
noncomputable def sub (t k : ℕ) (j : Fin k) : R_115.Series prm := monomial t (Yp prm (j : ℕ))

/-- A word `v` evaluates to `Y^{e(v)} X^{t|v|}`, `e(v) = ∑ vᵢ (nᵗ)ⁱ` (base-`nᵗ` digits). -/
theorem prod_sub (t k : ℕ) (l : List (Fin k)) :
    (l.map (sub prm t k)).prod
      = monomial (t * l.length)
          (Yp prm ((Nat.ofDigits (prm.n ^ t) (l.map Fin.val) : ℕ) : ℤ)) := by
  induction l with
  | nil =>
    ext m
    simp [coeff_monomial, Yp, HahnSeries.single_zero_one]
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, ih, sub, monomial_mul_monomial, iterate_alpha_Yp, Yp, Yp,
      HahnSeries.single_mul_single, one_mul, List.length_cons, List.map_cons, Nat.ofDigits_cons]
    rw [show t + t * l.length = t * (l.length + 1) by ring]
    congr 2

end R_115

open LeftSkewPowerSeries in
/-- **`RING_000115` is not PI** (`PROP_000051`).  It maps onto `S = K[[X; α]]`, so it suffices that
`S` satisfies no monic identity.  Substituting `xⱼ ↦ YʲXᵗ` with `t` larger than the number of
variables, a word `v` evaluates to `Y^{e(v)} X^{t|v|}` with `e(v)` the integer whose base-`nᵗ`
digits are the letters of `v` (`α(Y) = Yⁿ`); so the coefficient functional
`s ↦ [Y^{e(w)}] s_{t|w|}` separates the monic word `w` from every other word of length `≤ |w|`. -/
@[dart_ring_property]
theorem not_P_51_R_115 (prm : R_115.Param.{u}) : ¬ P_51 (R_115 prm) := by
  change ¬ P_51 (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))
  refine P51.not_P_51_of_surjective (R_115.fstHom prm)
    (fun s => ⟨TrivSqZeroExt.inl s, rfl⟩) ?_
  refine P51.not_P_51_of_separatingFunctional (A := prm.L) fun k w => ?_
  set t := k + 1 with ht
  set N := prm.n ^ t with hN
  have hkN : k < N := by
    have h1 : k < 2 ^ t := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega)
      (by omega))
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_left prm.two_le t)
  set dig : FreeMonoid (Fin k) → ℕ :=
    fun v => Nat.ofDigits N (v.toList.map Fin.val) with hdig
  let ψ : R_115.Series prm →+ prm.L :=
    { toFun := fun s => (s.coeff (t * w.toList.length)).coeff (dig w : ℤ)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hlift : ∀ v : FreeMonoid (Fin k), FreeMonoid.lift (R_115.sub prm t k) v
      = monomial (t * v.toList.length) (R_115.Yp prm (dig v : ℤ)) := fun v => by
    rw [FreeMonoid.lift_apply, R_115.prod_sub]
  refine ⟨R_115.sub prm t k, ψ, ?_, fun v hv hvw => ?_⟩
  · simp [ψ, hlift, coeff_monomial, R_115.Yp]
  · simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hlift, coeff_monomial]
    split_ifs with hl
    · have hlen : v.toList.length = w.toList.length := by
        have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < t) hl
        omega
      rw [R_115.Yp, HahnSeries.coeff_single]
      split_ifs with hd
      swap; · rfl
      exfalso
      have hd' : dig w = dig v := by exact_mod_cast hd
      refine hvw ?_
      have hlists := Nat.ofDigits_inj_of_len_eq (b := N)
        (lt_of_lt_of_le prm.two_le (Nat.le_self_pow (by omega) _))
        (L1 := v.toList.map Fin.val) (L2 := w.toList.map Fin.val)
        (by simpa using hlen)
        (fun l hl => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl
          exact lt_trans j.isLt hkN)
        (fun l hl => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl
          exact lt_trans j.isLt hkN) hd'.symm
      exact FreeMonoid.ext
        (List.map_injective_iff.2 Fin.val_injective hlists)
    · rfl

end

section

namespace R_115

open _root_.TrivSqZeroExt SkewInversePoly LeftSkewPowerSeries

variable (prm : R_115.Param.{u})

/-- `X · X⁻⁽ⁿ⁺¹⁾ = X⁻ⁿ`, Dischinger–Müller (4). -/
theorem leftAct_X_single (n : ℕ) :
    leftAct (X : R_115.Series prm) (single (n + 1) 1 : R_115.Cogen prm) = single n 1 := by
  ext m
  rw [coeff_leftAct_single, coeff_single]
  by_cases hm : m ≤ n + 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hm), coeff_X, mul_one]
    by_cases hmn : m = n
    · subst hmn; simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hmn)), _root_.iterate_map_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hm), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- `X⁻⁽ⁿ⁺¹⁾ · X = X⁻ⁿ β(1) = X⁻ⁿ`, Dischinger–Müller (5). -/
theorem rightAct_single_X (n : ℕ) :
    rightAct (single (n + 1) 1 : R_115.Cogen prm) (X : R_115.Series prm) = single n 1 := by
  ext m
  rw [coeff_rightAct_single, coeff_single]
  by_cases hm : m ≤ n + 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hm), coeff_X, one_mul]
    by_cases hmn : m = n
    · subst hmn
      simp [R_115.beta_one]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hmn)), AlphaSection.iterate_map_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hm), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem coeff_single_succ_ne (n : ℕ) {e : R_115.Cogen prm}
    (he : ∀ j, n < j → e.coeff j = 0) : e ≠ single (n + 1) 1 := by
  intro h
  have := he (n + 1) (by omega)
  rw [h] at this
  simp at this

end R_115

/-- **`RING_000115` is not left ACCP** (`PROP_000088`, left side).  By Dischinger–Müller (4),
`X · X⁻⁽ᵐ⁺¹⁾ = X⁻ᵐ`, so `R(0, X⁻¹) ⊆ R(0, X⁻²) ⊆ ⋯`, and the chain is strict because
`R(0, X⁻ᵐ) = 0 ⋉ S X⁻ᵐ` and the left action never raises the `X⁻¹`-degree. -/
@[dart_ring_property]
theorem not_P_88_left_R_115 (prm : R_115.Param.{u}) : ¬ P_88.left (R_115 prm) := by
  change ¬ WellFoundedGT
    {I : Ideal (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)) // I.IsPrincipal}
  refine not_wellFoundedGT_isPrincipal_of_span_chain
    (fun n => TrivSqZeroExt.inr (SkewInversePoly.single n 1)) (fun n => ?_) (fun n => ?_)
  · refine Ideal.mem_span_singleton'.2 ⟨TrivSqZeroExt.inl LeftSkewPowerSeries.X, ?_⟩
    rw [TrivSqZeroExt.inl_mul_inr]
    exact congrArg TrivSqZeroExt.inr (R_115.leftAct_X_single prm n)
  · rintro hmem
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hmem
    have hs := congrArg TrivSqZeroExt.snd hr
    rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
      MulOpposite.op_zero, zero_smul, add_zero, TrivSqZeroExt.snd_inr,
      SkewInversePoly.smul_def] at hs
    refine R_115.coeff_single_succ_ne prm n (fun j hj => ?_) hs
    exact SkewInversePoly.coeff_leftAct_eq_zero _
      (fun i hi => by simp [SkewInversePoly.coeff_single, show n ≠ i by omega]) hj

/-- **`RING_000115` is not right ACCP** (`PROP_000088`, right side).  By Dischinger–Müller (5),
`X⁻⁽ᵐ⁺¹⁾ · X = X⁻ᵐ β(1) = X⁻ᵐ`, so `(0, X⁻¹)R ⊆ (0, X⁻²)R ⊆ ⋯`, strict because the right
action never raises the `X⁻¹`-degree. -/
@[dart_ring_property]
theorem not_P_88_right_R_115 (prm : R_115.Param.{u}) : ¬ P_88.right (R_115 prm) := by
  change ¬ WellFoundedGT
    {I : Ideal (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ // I.IsPrincipal}
  refine not_wellFoundedGT_isPrincipal_of_span_chain
    (fun n => MulOpposite.op (TrivSqZeroExt.inr (SkewInversePoly.single n 1)))
    (fun n => ?_) (fun n => ?_)
  · refine Ideal.mem_span_singleton'.2
      ⟨MulOpposite.op (TrivSqZeroExt.inl LeftSkewPowerSeries.X), ?_⟩
    rw [← MulOpposite.op_mul, TrivSqZeroExt.inr_mul_inl]
    exact congrArg (fun e => MulOpposite.op (TrivSqZeroExt.inr e))
      (R_115.rightAct_single_X prm n)
  · rintro hmem
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hmem
    have hs := congrArg (fun y => (MulOpposite.unop y).snd) hr
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, zero_smul, zero_add] at hs
    rw [SkewInversePoly.op_smul_def] at hs
    refine R_115.coeff_single_succ_ne prm n (fun j hj => ?_) hs
    exact SkewInversePoly.coeff_rightAct_eq_zero _
      (fun i hi => by simp [SkewInversePoly.coeff_single, show n ≠ i by omega]) hj

end

section

/-! ### `RING_000115` is right uniform (`PROP_000105`, right side)

Dischinger–Müller, *Left PF is not right PF*, Comm. Algebra **14**
(1986), 1223–1227, (7) p. 1225: `soc(E_S) = X⁰K`.  In fact every nonzero **right** ideal of
`R = S ⋉ E` contains `(0, X⁰)`, the same element that lies in every nonzero *left* ideal
(`R_115.P78.inr_single_mem`):

* if `(s, e) ∈ I` with `s ≠ 0` of order `d`, then `(s, e) · (0, X⁻ᵈ s_d⁻¹) = (0, s · X⁻ᵈ s_d⁻¹)
  = (0, X⁰)` by (4), since `s_j = 0` for `j < d`;
* if `(0, e) ∈ I` with `e ≠ 0` of top index `h`, then `(0, e) · (e_h⁻¹ Xʰ, 0) = (0, e · e_h⁻¹ Xʰ) = (0, X⁰ βʰ(1)) = (0, X⁰)` by (5), using `β(1) = 1`.

So any two nonzero right ideals meet in a nonzero element. -/

namespace R_115

open LeftSkewPowerSeries SkewInversePoly _root_.TrivSqZeroExt

variable (prm : R_115.Param.{u})

/-- Every nonzero right ideal of `R_115` contains `(0, X⁰)`: the right socle `0 ⋉ X⁰K` is simple
and essential (Dischinger–Müller (7), p. 1225). -/
theorem op_inr_single_mem
    (I : Ideal (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ) (hI : I ≠ ⊥) :
    MulOpposite.op (inr (single 0 1) : TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))
      ∈ I := by
  classical
  obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  set x := y.unop with hxdef
  have hyx : y = MulOpposite.op x := rfl
  have hx0 : x ≠ 0 := fun h => hy0 (by rw [hyx, h, MulOpposite.op_zero])
  -- right multiplication `x ↦ x * a` is left multiplication by `op a` in `Rᵐᵒᵖ`
  have hmul : ∀ a, MulOpposite.op (x * a) ∈ I := fun a => by
    have := I.mul_mem_left (MulOpposite.op a) hyI
    rwa [hyx, ← MulOpposite.op_mul] at this
  by_cases hs : x.fst = 0
  · -- `x = (0, e)`: multiply on the right by `(e_h⁻¹ Xʰ, 0)` for the top index `h` of `e`.
    set e := x.snd with he
    have he0 : e ≠ 0 := fun h => hx0 (TrivSqZeroExt.ext hs h)
    have hP : ∃ h, ∀ j, h < j → e.coeff j = 0 :=
      ⟨e.bound, fun j hj => coeff_eq_zero_of_bound_lt hj⟩
    set h0 := Nat.find hP
    have htop : ∀ j, h0 < j → e.coeff j = 0 := Nat.find_spec hP
    have hne : e.coeff h0 ≠ 0 := by
      intro hz
      rcases Nat.eq_zero_or_pos h0 with h00 | hpos
      · refine he0 (SkewInversePoly.ext fun j => ?_)
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · rw [← h00]; simpa using hz
        · simpa using htop j (by omega)
      · refine Nat.find_min hP (show h0 - 1 < h0 by omega) fun j hj => ?_
        rcases (show j = h0 ∨ h0 < j by omega) with rfl | hj'
        · exact hz
        · exact htop j hj'
    have hm := hmul (inl (LeftSkewPowerSeries.monomial h0 (e.coeff h0)⁻¹ :
      R_115.Series prm))
    convert hm using 2
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [hs]
    · rw [snd_inr, snd_mul, snd_inl, fst_inl, hs, zero_smul, zero_add, ← he, op_smul_def]
      refine SkewInversePoly.ext fun m => ?_
      rw [coeff_rightAct (N := h0) _ htop, coeff_single,
        Finset.sum_eq_single h0 (fun d _ hd => by simp [coeff_monomial, hd])
          (fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self h0)) h)]
      simp only [coeff_monomial, ↓reduceIte]
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp [mul_inv_cancel₀ hne, Function.iterate_fixed (R_115.beta_one prm)]
      · rw [htop (m + h0) (by omega), zero_mul, AlphaSection.iterate_map_zero]
        simp [show (0 : ℕ) ≠ m by omega]
  · -- `x = (s, e)` with `s ≠ 0`: multiply on the right by `(0, X⁻ᵈ s_d⁻¹)`, `d` the order of `s`.
    have hP : ∃ d, x.fst.coeff d ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hs (LeftSkewPowerSeries.ext fun d => by simpa using hcon d)
    set d := Nat.find hP
    have hd : x.fst.coeff d ≠ 0 := Nat.find_spec hP
    have hlow : ∀ j < d, x.fst.coeff j = 0 := fun j hj => by
      by_contra hne
      exact Nat.find_min hP hj hne
    have hm := hmul (inr (single d (x.fst.coeff d)⁻¹) :
      TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))
    convert hm using 2
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · rw [snd_inr, snd_mul, snd_inr, fst_inr, MulOpposite.op_zero, zero_smul, add_zero, smul_def]
      refine SkewInversePoly.ext fun m => ?_
      rw [coeff_leftAct_single, coeff_single]
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp [mul_inv_cancel₀ hd]
      · have h0m : (0 : ℕ) ≠ m := by omega
        simp only [h0m, ↓reduceIte]
        split_ifs with hmd
        · rw [hlow (d - m) (by omega), iterate_map_zero, zero_mul]
        · rfl

theorem op_inr_single_ne_zero :
    MulOpposite.op (inr (single 0 1) : TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))
      ≠ 0 :=
  MulOpposite.op_ne_zero_iff _ |>.2 (R_115.P78.inr_single_ne_zero prm)

end R_115

/-- **`RING_000115` is right uniform** (`PROP_000105`, right side).  Every nonzero right ideal of
`R = S ⋉ E` contains `(0, X⁰)` (`R_115.op_inr_single_mem`, Dischinger–Müller (7):
`soc(E_S) = X⁰K` is simple and essential), so any two nonzero right ideals meet in a nonzero
element. -/
@[dart_ring_property]
theorem P_105_right_R_115 (prm : R_115.Param.{u}) : P_105.right (R_115 prm) := by
  change Nontrivial (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ ∧ _
  refine ⟨inferInstance, fun I J hI hJ hIJ => R_115.op_inr_single_ne_zero prm ?_⟩
  have h : _ ∈ I ⊓ J :=
    Submodule.mem_inf.2 ⟨R_115.op_inr_single_mem prm I hI,
      R_115.op_inr_single_mem prm J hJ⟩
  rwa [hIJ, Submodule.mem_bot] at h

end

section

namespace R_115

open _root_.TrivSqZeroExt SkewInversePoly LeftSkewPowerSeries

variable (prm : R_115.Param.{u})

/-- The right ideal `I_m = ⊕_{i ≥ m} vᵢXⁱ⁺¹ S` of `S` (Dischinger–Müller (2)), as an ideal of
`Sᵐᵒᵖ`. -/
noncomputable def Iright (v : R_115.Coeffs prm) (m : ℕ) : Ideal (R_115.Series prm)ᵐᵒᵖ :=
  Submodule.span (R_115.Series prm)ᵐᵒᵖ
    ((dmFam (α := R_115.alpha prm) v) '' {i | m ≤ i})

/-- The partSum sums `∑_{i<m} vᵢXⁱ⁺¹`. -/
noncomputable def partSum (v : R_115.Coeffs prm) (m : ℕ) : (R_115.Series prm)ᵐᵒᵖ :=
  ∑ i ∈ Finset.range m, dmFam (α := R_115.alpha prm) v i

theorem partial_sub_mem (v : R_115.Coeffs prm) {m M : ℕ} (h : m ≤ M) :
    partSum prm v M - partSum prm v m ∈ Iright prm v m := by
  rw [partSum, partSum, ← Finset.sum_range_add_sum_Ico _ h, add_sub_cancel_left]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.subset_span ⟨i, (Finset.mem_Ico.1 hi).1, rfl⟩

/-- **The congruences `y ≡ ∑_{i<m} vᵢXⁱ⁺¹ (mod I_m)` have no common solution**, by freeness of
`⊕ vᵢXⁱ⁺¹S` (`SkewInversePoly.dmFam_linearCombination_injective`). -/
theorem no_solution {v : R_115.Coeffs prm} (hv : v ≠ 0) (hbv : R_115.beta prm v = 0)
    (y : (R_115.Series prm)ᵐᵒᵖ) (hy : ∀ m, y - partSum prm v m ∈ Iright prm v m) : False := by
  classical
  have hinj := dmFam_linearCombination_injective (β := R_115.beta prm)
    (R_115.alpha_injective prm) (R_115.beta_one prm) hv hbv
  have h0 := hy 0
  rw [partSum, Finset.range_zero, Finset.sum_empty, sub_zero, Iright,
    Finsupp.mem_span_image_iff_linearCombination] at h0
  obtain ⟨l0, -, hl0⟩ := h0
  set M := l0.support.sup id + 2 with hM
  have h1 := hy M
  rw [Iright, Finsupp.mem_span_image_iff_linearCombination] at h1
  obtain ⟨l1, hl1s, hl1⟩ := h1
  set T : ℕ →₀ (R_115.Series prm)ᵐᵒᵖ := ∑ i ∈ Finset.range M, Finsupp.single i 1 with hT
  have hTlc : Finsupp.linearCombination (R_115.Series prm)ᵐᵒᵖ
      (dmFam (α := R_115.alpha prm) v) T = partSum prm v M := by
    rw [hT, map_sum, partSum]
    exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.linearCombination_single, one_smul]
  have key : Finsupp.linearCombination (R_115.Series prm)ᵐᵒᵖ
      (dmFam (α := R_115.alpha prm) v) (l0 - l1 - T) = 0 := by
    rw [map_sub, map_sub, hl0, hl1, hTlc]
    abel
  have hzero : l0 - l1 - T = 0 := hinj (by rw [key, map_zero])
  have hev := congrArg (fun l : ℕ →₀ (R_115.Series prm)ᵐᵒᵖ => l (M - 1)) hzero
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at hev
  have hl0M : l0 (M - 1) = 0 := by
    rw [← Finsupp.notMem_support_iff]
    intro hmem
    have := Finset.le_sup (f := id) hmem
    simp only [id] at this
    omega
  have hl1M : l1 (M - 1) = 0 := by
    by_contra hne
    have := hl1s (Finsupp.mem_support_iff.2 hne)
    simp only [Set.mem_ofPred_eq] at this
    omega
  have hTM : T (M - 1) = 1 := by
    rw [hT, Finsupp.finsetSum_apply, Finset.sum_eq_single (M - 1)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  rw [hl0M, hl1M, hTM, sub_zero, zero_sub, neg_eq_zero] at hev
  exact one_ne_zero hev

end R_115

/-- **`RING_000115` is not right linearly compact** (`PROP_000170`, right side).  With
`I_m = ⊕_{i ≥ m} vᵢXⁱ⁺¹S` (Dischinger–Müller (2), `vᵢ = αⁱ(u)`, `0 ≠ u ∈ ker β`), the right
ideals `A_m = I_m ⋉ E` and `c_m = (∑_{i<m} vᵢXⁱ⁺¹, 0)` give finitely solvable congruences
`x ≡ c_m (mod A_m)` (take `x = c_M` for `M` the largest index) with no solution: a solution would
give a nontrivial relation among the free generators `vᵢXⁱ⁺¹`. -/
@[dart_ring_property]
theorem not_P_170_right_R_115 (prm : R_115.Param.{u}) : ¬ P_170.right (R_115 prm) := by
  change ¬ ∀ (ι : Type u) (I : ι → Ideal (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ)
    (c : ι → (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ),
    (∀ s : Finset ι, ∃ x, ∀ i ∈ s, x - c i ∈ I i) → ∃ x, ∀ i, x - c i ∈ I i
  intro h
  obtain ⟨v, hv, hbv⟩ := R_115.exists_ker_beta prm
  set φ : (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ →+* (R_115.Series prm)ᵐᵒᵖ :=
    RingHom.op (R_115.fstHom prm) with hφ
  set c : ULift.{u} ℕ → (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ :=
    fun m => MulOpposite.op (TrivSqZeroExt.inl (MulOpposite.unop (R_115.partSum prm v m.down)))
  have hφc : ∀ m, φ (c m) = R_115.partSum prm v m.down := fun m => rfl
  obtain ⟨x, hx⟩ := h (ULift.{u} ℕ) (fun m => Ideal.comap φ (R_115.Iright prm v m.down)) c
    (fun s => ⟨c ⟨s.sup (fun m => m.down)⟩, fun m hm => by
      rw [Ideal.mem_comap, map_sub, hφc, hφc]
      exact R_115.partial_sub_mem prm v (Finset.le_sup (f := fun m : ULift ℕ => m.down) hm)⟩)
  refine R_115.no_solution prm hv hbv (φ x) fun m => ?_
  have := hx ⟨m⟩
  rwa [Ideal.mem_comap, map_sub, hφc] at this

end

end DartLean
