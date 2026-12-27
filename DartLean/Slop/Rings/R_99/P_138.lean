module

public import DartLean.Slop.RingProperties.P_138.Def
public import DartLean.Slop.Rings.R_99.Dimension
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

@[expose] public section

namespace DartLean

/-! # `RING_000099 × PROP_000138` (N-2): **lacks**

`R` is the valuation ring of `v : K → ℤⁿ ∪ {∞}` (lex, `n ≥ 2`), `F = Frac R`.  Take `a ∈ R` with
`v a = e₀ = (1, 0, …, 0)` and a prime `q ∈ {2, 3}` that is a unit of `R`.  `a` is not a `q`-th
power (`q ∤ 1`), so `L = F[b]`, `b^q = a`, is a field of degree `q`.  Let `B` be the integral
closure of `R` in `L` and `pr₁ : L → F` the `b`-coordinate.

* `Good d :⟺ v(d)₀ ≥ 0` (first coordinate; `R_{p₁}`).  For `Good t`, `(t b)^q = t^q a ∈ R`, so
  `t b ∈ B` and `pr₁(t b) = t`.
* `Tr(x · b^{q-1}) = q a · pr₁ x`.  For `x ∈ B` and `Good s`, `s b^{q-1} ∈ B`, so
  `q a s · pr₁ x = Tr(x · s b^{q-1}) ∈ R`; letting `v(s)` run down `{0} × ℤ^{n-1}` forces
  `Good (pr₁ x)`.
* So `pr₁(B) = {Good}`, which is not a finitely generated `R`-module (a finitely generated
  submodule of `F` has an element of least value, and `{Good}` has none).

Hence `B` is not a finite `R`-module, and `R` is not N-2 (Lyu, *J. Algebra* 2025,
arXiv:2502.12357, Lemma 18; the proof here uses only a trace computation). -/

namespace R_99.N2

open Polynomial R_99.Dim

variable (prm : R_99.Param.{u})

/-- The valuation ring. -/
abbrev A : Type u := ↥(addValuationRing prm.v)

/-- Its fraction field. -/
abbrev F : Type u := FractionRing (A prm)

/-- `F ≃ K`. -/
noncomputable def φ : F prm ≃+* prm.K :=
  letI := isFractionRing_addValuationRing prm.v
  (FractionRing.algEquiv (A prm) prm.K).toRingEquiv

theorem φ_algebraMap (r : A prm) : φ prm (algebraMap (A prm) (F prm) r) = (r : prm.K) := by
  let := isFractionRing_addValuationRing prm.v
  exact (FractionRing.algEquiv (A prm) prm.K).commutes r

/-- The valuation transported to `F`. -/
noncomputable def w : AddValuation (F prm) (WithTop (Lex (Fin prm.n → ℤ))) :=
  prm.v.comap (φ prm).toRingHom

theorem w_apply (d : F prm) : w prm d = prm.v (φ prm d) := rfl

theorem w_algebraMap (r : A prm) : w prm (algebraMap (A prm) (F prm) r) = prm.v (r : prm.K) := by
  rw [w_apply, φ_algebraMap]

theorem exists_w_eq (g : Lex (Fin prm.n → ℤ)) : ∃ d : F prm, w prm d = g := by
  obtain ⟨c, hc⟩ := prm.value_group g
  exact ⟨(φ prm).symm c, by rw [w_apply, RingEquiv.apply_symm_apply, hc]⟩

/-- `d ∈ R` iff `w d ≥ 0`. -/
theorem mem_range_iff (d : F prm) :
    (∃ r : A prm, algebraMap (A prm) (F prm) r = d) ↔ 0 ≤ w prm d := by
  constructor
  · rintro ⟨r, rfl⟩
    rw [w_algebraMap]
    exact r.property
  · intro h
    refine ⟨⟨φ prm d, h⟩, (φ prm).injective ?_⟩
    rw [φ_algebraMap]

/-- The first index. -/
def i0 : Fin prm.n := ⟨0, by have := prm.one_lt_n; omega⟩

/-- The second index. -/
def i1 : Fin prm.n := ⟨1, prm.one_lt_n⟩

theorem lt_of_first {x y : Fin prm.n → ℤ} (h : x (i0 prm) < y (i0 prm)) : toLex x < toLex y :=
  ⟨i0 prm, fun j hj => absurd hj (by simp [i0, Fin.lt_def]), h⟩

theorem lt_of_second {x y : Fin prm.n → ℤ} (h0 : x (i0 prm) = y (i0 prm))
    (h : x (i1 prm) < y (i1 prm)) : toLex x < toLex y := by
  refine ⟨i1 prm, fun j hj => ?_, h⟩
  have : j = i0 prm := Fin.ext (by simp [i1, Fin.lt_def] at hj; simp [i0, hj])
  rw [this]; exact h0

/-- `Good d`: the first coordinate of `v d` is `≥ 0` (vacuous for `d = 0`). -/
def Good (d : F prm) : Prop :=
  ∀ g : Fin prm.n → ℤ, w prm d = ((toLex g : Lex (Fin prm.n → ℤ)) : WithTop _) → 0 ≤ g (i0 prm)

theorem w_eq_toLex {d : F prm} (hd : d ≠ 0) :
    ∃ g : Fin prm.n → ℤ, w prm d = ((toLex g : Lex (Fin prm.n → ℤ)) : WithTop _) := by
  have hne : w prm d ≠ ⊤ := by
    rw [Ne, AddValuation.top_iff]; exact hd
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp hne
  exact ⟨ofLex g, by rw [← hg]; rfl⟩

theorem coe_add (g h : Fin prm.n → ℤ) :
    ((toLex g : Lex (Fin prm.n → ℤ)) : WithTop (Lex (Fin prm.n → ℤ))) + ((toLex h : Lex _) : WithTop _)
      = ((toLex (g + h) : Lex _) : WithTop _) := by
  rw [← WithTop.coe_add, toLex_add]

theorem coe_nsmul (k : ℕ) (g : Fin prm.n → ℤ) :
    k • ((toLex g : Lex (Fin prm.n → ℤ)) : WithTop (Lex (Fin prm.n → ℤ)))
      = ((toLex (k • g) : Lex _) : WithTop _) := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, ih, coe_add, succ_nsmul]

theorem zero_eq_coe :
    (0 : WithTop (Lex (Fin prm.n → ℤ))) =
      (((toLex (0 : Fin prm.n → ℤ)) : Lex (Fin prm.n → ℤ)) : WithTop (Lex (Fin prm.n → ℤ))) :=
  rfl

theorem nonneg_of_first {g : Fin prm.n → ℤ} (h : 0 < g (i0 prm)) :
    (0 : WithTop (Lex (Fin prm.n → ℤ))) ≤ ((toLex g : Lex _) : WithTop _) := by
  rw [zero_eq_coe]
  exact WithTop.coe_le_coe.mpr (lt_of_first prm (x := 0) h).le

/-- The element `a` with `v a = e₀`. -/
noncomputable def a : F prm := algebraMap (A prm) (F prm) (b prm (i0 prm))

theorem w_a : w prm (a prm) = ((toLex (eFun prm (i0 prm)) : Lex _) : WithTop _) := by
  rw [a, w_algebraMap]
  exact v_bK prm (i0 prm)

theorem a_ne_zero : a prm ≠ 0 := by
  intro h
  have := w_a prm
  rw [h, AddValuation.map_zero] at this
  exact WithTop.top_ne_coe this

/-- `a` is not a `k`-th power for `k ≥ 2`. -/
theorem not_pow_eq_a {k : ℕ} (hk : 2 ≤ k) (c : F prm) : c ^ k ≠ a prm := by
  intro h
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at h
    exact a_ne_zero prm h.symm
  obtain ⟨g, hg⟩ := w_eq_toLex prm hc
  have := congrArg (w prm) h
  rw [AddValuation.map_pow, hg, coe_nsmul, w_a, WithTop.coe_inj] at this
  have h0 := congrFun (toLex.injective this) (i0 prm)
  rw [Pi.smul_apply, eFun_self, nsmul_eq_mul] at h0
  have : (k : ℤ) * g (i0 prm) = 1 := by exact_mod_cast h0
  have hk' : (2 : ℤ) ≤ k := by exact_mod_cast hk
  rcases lt_trichotomy (g (i0 prm)) 0 with hlt | heq | hgt
  · nlinarith
  · rw [heq, mul_zero] at this; exact zero_ne_one this
  · nlinarith

/-- For `Good s`, `m ≥ 1` and `k ≥ 1`, `s^k a^m ∈ R`. -/
theorem nonneg_pow_mul_pow {s : F prm} (hs : Good prm s) {k m : ℕ} (hm : 1 ≤ m) :
    0 ≤ w prm (s ^ k * a prm ^ m) := by
  by_cases hs0 : s = 0
  · by_cases hk : k = 0
    · subst hk; rw [pow_zero, one_mul, AddValuation.map_pow, w_a, coe_nsmul]
      refine nonneg_of_first prm ?_
      rw [Pi.smul_apply, eFun_self, nsmul_eq_mul]; omega
    · rw [hs0, zero_pow hk, zero_mul, AddValuation.map_zero]; exact le_top
  obtain ⟨g, hg⟩ := w_eq_toLex prm hs0
  have hg0 := hs g hg
  rw [AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hg, w_a, coe_nsmul,
    coe_nsmul, coe_add]
  refine nonneg_of_first prm ?_
  have hval : (k • g + m • eFun prm (i0 prm)) (i0 prm) = k * g (i0 prm) + m := by
    simp [eFun_self]
  rw [hval]
  have : (0 : ℤ) ≤ k * g (i0 prm) := mul_nonneg (by positivity) hg0
  omega

/-- If `a s d ∈ R` for every `Good s`, then `Good d`. -/
theorem good_of_forall {d : F prm} (h : ∀ s, Good prm s → 0 ≤ w prm (a prm * s * d)) :
    Good prm d := by
  intro g hg
  by_contra hneg
  push Not at hneg
  set hf : Fin prm.n → ℤ := fun i => if i = i0 prm then 0 else if i = i1 prm then -(g i) - 1
    else -(g i)
  obtain ⟨s, hs⟩ := exists_w_eq prm (toLex hf)
  have hgood : Good prm s := by
    intro g' hg'
    rw [hs, WithTop.coe_inj] at hg'
    rw [← toLex.injective hg']
    simp [hf]
  have hnn := h s hgood
  rw [AddValuation.map_mul, AddValuation.map_mul, w_a, hs, hg, coe_add, coe_add, zero_eq_coe,
    WithTop.coe_le_coe] at hnn
  have hi10 : i1 prm ≠ i0 prm := by simp [i1, i0, Fin.ext_iff]
  have hf0 : hf (i0 prm) = 0 := by simp [hf]
  have hf1 : hf (i1 prm) = -(g (i1 prm)) - 1 := by simp [hf, hi10]
  have v0 : (eFun prm (i0 prm) + hf + g) (i0 prm) = 1 + g (i0 prm) := by
    simp only [Pi.add_apply, eFun_self, hf0]; ring
  have v1 : (eFun prm (i0 prm) + hf + g) (i1 prm) = -1 := by
    simp only [Pi.add_apply, eFun_of_ne prm _ _ hi10, hf1]; ring
  refine absurd hnn (not_le.mpr ?_)
  rcases lt_or_eq_of_le (show g (i0 prm) + 1 ≤ 0 by omega) with hlt | heq
  · refine lt_of_first prm ?_
    rw [v0]; simp only [Pi.zero_apply]; omega
  · refine lt_of_second prm ?_ ?_
    · rw [v0]; simp only [Pi.zero_apply]; omega
    · rw [v1]; simp only [Pi.zero_apply]; omega

/-- No finitely generated `R`-submodule of `F` is `{Good}`. -/
theorem not_fg {M : Submodule (A prm) (F prm)} (hM : ∀ d, d ∈ M ↔ Good prm d) : ¬ M.FG := by
  classical
  rintro ⟨S, hS⟩
  set γ := S.inf (w prm)
  have hbound : ∀ x ∈ M, γ ≤ w prm x := by
    intro x hx
    rw [← hS] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Finset.inf_le hx
    | zero => rw [AddValuation.map_zero]; exact le_top
    | add x y _ _ hx hy => exact le_trans (le_min hx hy) (AddValuation.map_add _ _ _)
    | smul r x _ hx =>
      rw [Algebra.smul_def, AddValuation.map_mul]
      have : (0 : WithTop (Lex (Fin prm.n → ℤ))) ≤ w prm (algebraMap (A prm) (F prm) r) :=
        (mem_range_iff prm _).mp ⟨r, rfl⟩
      calc γ ≤ w prm x := hx
        _ ≤ _ := le_add_of_nonneg_left this
  have h1good : Good prm 1 := by
    intro g hg
    rw [AddValuation.map_one, zero_eq_coe, WithTop.coe_inj] at hg
    rw [← toLex.injective hg]; rfl
  have hγ : γ ≠ ⊤ := by
    intro htop
    have := hbound 1 ((hM 1).mpr h1good)
    rw [htop, AddValuation.map_one] at this
    exact absurd (top_le_iff.mp this) WithTop.zero_ne_top
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact hγ (by simp [γ, hne])
  obtain ⟨d, hdS, hdγ⟩ := Finset.exists_mem_eq_inf S hSne (w prm)
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at hdγ
    exact hγ hdγ
  obtain ⟨c, hc⟩ := w_eq_toLex prm hd0
  have hdM : d ∈ M := by rw [← hS]; exact Submodule.subset_span hdS
  have hc0 := (hM d).mp hdM c hc
  set tf : Fin prm.n → ℤ := fun i => if i = i0 prm then 0 else if i = i1 prm then c i - 1
    else c i
  obtain ⟨t, ht⟩ := exists_w_eq prm (toLex tf)
  have htgood : Good prm t := by
    intro g' hg'
    rw [ht, WithTop.coe_inj] at hg'
    rw [← toLex.injective hg']
    simp [tf]
  have hle := hbound t ((hM t).mpr htgood)
  have hdγ' : γ = w prm d := hdγ
  rw [hdγ', hc, ht, WithTop.coe_le_coe] at hle
  have hi10 : i1 prm ≠ i0 prm := by simp [i1, i0, Fin.ext_iff]
  have tf0 : tf (i0 prm) = 0 := by simp [tf]
  have tf1 : tf (i1 prm) = c (i1 prm) - 1 := by simp [tf, hi10]
  refine absurd hle (not_le.mpr ?_)
  rcases lt_or_eq_of_le hc0 with hlt | heq
  · exact lt_of_first prm (by rw [tf0]; exact hlt)
  · refine lt_of_second prm (by rw [tf0]; exact heq) ?_
    rw [tf1]
    omega

/-! ### The prime `q` -/

open Classical in
/-- `q = 2` if `2` is a unit of `R`, else `q = 3`. -/
noncomputable def q : ℕ := if IsUnit (2 : A prm) then 2 else 3

theorem q_prime : (q prm).Prime := by
  unfold q; split_ifs
  exacts [Nat.prime_two, Nat.prime_three]

theorem two_le_q : 2 ≤ q prm := by
  unfold q; split_ifs <;> norm_num

theorem isUnit_q : IsUnit ((q prm : ℕ) : A prm) := by
  have : PreValuationRing (A prm) := preValuationRing_addValuationRing prm.v
  have : IsLocalRing (A prm) := inferInstance
  unfold q
  split_ifs with h
  · exact_mod_cast h
  · have h3 : (3 : A prm) + (-2) = 1 := by norm_num
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one h3 with h' | h'
    · exact_mod_cast h'
    · exact absurd (by simpa using h'.neg) h

theorem w_q : w prm ((q prm : ℕ) : F prm) = 0 := by
  rw [← map_natCast (algebraMap (A prm) (F prm)), w_algebraMap]
  exact (val_eq_zero_iff_isUnit prm.v _).mpr (isUnit_q prm)

/-! ### The extension `L = F[b]`, `b^q = a` -/

/-- `X^q − a`. -/
noncomputable def f : (F prm)[X] := X ^ q prm - C (a prm)

theorem f_ne_zero : f prm ≠ 0 := (monic_X_pow_sub_C _ (by have := two_le_q prm; omega)).ne_zero

theorem natDegree_f : (f prm).natDegree = q prm := natDegree_X_pow_sub_C _

theorem fact_irreducible : Fact (Irreducible (f prm)) :=
  ⟨irreducible_X_pow_sub_C_of_prime (q_prime prm) fun c => not_pow_eq_a prm (two_le_q prm) c⟩

attribute [local instance] fact_irreducible

/-- `L = F[X]/(X^q − a)`. -/
abbrev L : Type u := AdjoinRoot (f prm)

/-- The power basis `1, b, …, b^{q-1}`. -/
noncomputable def pb : PowerBasis (F prm) (L prm) := AdjoinRoot.powerBasis (f_ne_zero prm)

theorem pb_dim : (pb prm).dim = q prm := natDegree_f prm

/-- The root `b`. -/
noncomputable abbrev bb : L prm := AdjoinRoot.root (f prm)

theorem pb_gen : (pb prm).gen = bb prm := rfl

theorem bb_pow_q : bb prm ^ q prm = algebraMap (F prm) (L prm) (a prm) := by
  have h0 : aeval (bb prm) (f prm) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have h : aeval (bb prm) (X ^ q prm - C (a prm)) = 0 := h0
  rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
  exact h

theorem pb_basis_apply (i : Fin (pb prm).dim) : (pb prm).basis i = bb prm ^ (i : ℕ) := by
  rw [PowerBasis.coe_basis]; rfl

/-- `b^k` as a basis vector, `k < q`. -/
theorem repr_pow {k : ℕ} (hk : k < q prm) :
    (pb prm).basis.repr (bb prm ^ k) = Finsupp.single ⟨k, by rw [pb_dim]; exact hk⟩ 1 := by
  rw [← pb_basis_apply prm ⟨k, by rw [pb_dim]; exact hk⟩, (pb prm).basis.repr_self]

/-- The `b`-coordinate. -/
noncomputable def pr1 : L prm →ₗ[F prm] F prm :=
  (pb prm).basis.coord ⟨1, by rw [pb_dim]; have := two_le_q prm; omega⟩

theorem pr1_pow {k : ℕ} (hk : k < q prm) : pr1 prm (bb prm ^ k) = if k = 1 then 1 else 0 := by
  rw [pr1, (pb prm).basis.coord_apply, repr_pow prm hk, Finsupp.single_apply]
  by_cases h : k = 1
  · simp [h]
  · simp [h, Ne.symm h]

theorem finrank_L : Module.finrank (F prm) (L prm) = q prm := by
  rw [(pb prm).finrank, pb_dim]

/-- `Tr(b^m) = 0` for `0 < m < q`. -/
theorem trace_pow {m : ℕ} (hm0 : 0 < m) (hmq : m < q prm) :
    Algebra.trace (F prm) (L prm) (bb prm ^ m) = 0 := by
  classical
  rw [Algebra.trace_eq_matrix_trace (pb prm).basis, Matrix.trace]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, pb_basis_apply, ← pow_add]
  have hi : (i : ℕ) < q prm := i.isLt.trans_eq (pb_dim prm)
  by_cases hlt : m + i < q prm
  · rw [repr_pow prm hlt, Finsupp.single_apply, ite_eq_right]
    intro h; rw [Fin.ext_iff] at h; simp at h; omega
  · have hsplit : bb prm ^ (m + (i : ℕ)) =
        (a prm) • bb prm ^ (m + (i : ℕ) - q prm) := by
      rw [Algebra.smul_def, ← bb_pow_q, ← pow_add]
      congr 1; omega
    rw [hsplit, LinearEquiv.map_smul, repr_pow prm (by omega), smul_apply,
      Finsupp.single_apply, ite_eq_right, smul_zero]
    intro h; rw [Fin.ext_iff] at h; simp at h; omega

theorem trace_one : Algebra.trace (F prm) (L prm) 1 = (q prm : F prm) := by
  have := (pb prm).finite
  have : Module.Free (F prm) (L prm) := Module.Free.of_basis (pb prm).basis
  rw [← map_one (algebraMap (F prm) (L prm)), Algebra.trace_algebraMap, finrank_L, nsmul_eq_mul,
    mul_one]

/-- **`Tr(x · b^{q-1}) = q a · pr₁ x`.** -/
theorem trace_mul_pow (x : L prm) :
    Algebra.trace (F prm) (L prm) (x * bb prm ^ (q prm - 1)) = (q prm : F prm) * a prm * pr1 prm x := by
  have hq := two_le_q prm
  have hlin : ((Algebra.trace (F prm) (L prm)).comp
      (LinearMap.mulRight (F prm) (bb prm ^ (q prm - 1)))) =
      ((q prm : F prm) * a prm) • pr1 prm := by
    refine (pb prm).basis.ext fun i => ?_
    have hi : (i : ℕ) < q prm := i.isLt.trans_eq (pb_dim prm)
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smul_apply, smul_eq_mul,
      pb_basis_apply]
    rw [pr1_pow prm hi]
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
    · rw [h0, pow_zero, one_mul, trace_pow prm (by omega) (by omega)]
      simp
    · have hsplit : bb prm ^ (i : ℕ) * bb prm ^ (q prm - 1) =
          (a prm) • bb prm ^ ((i : ℕ) - 1) := by
        rw [Algebra.smul_def, ← bb_pow_q, ← pow_add, ← pow_add]
        congr 1; omega
      rw [hsplit, LinearMap.map_smul, smul_eq_mul]
      by_cases h1 : (i : ℕ) = 1
      · rw [h1, Nat.sub_self, pow_zero, trace_one, ite_eq_left rfl]; ring
      · rw [trace_pow prm (by omega) (by omega), ite_eq_right h1]; ring
  have := LinearMap.congr_fun hlin x
  simpa [mul_assoc] using this

/-! ### The integral closure -/

theorem finiteDimensional_L : FiniteDimensional (F prm) (L prm) := (pb prm).finite

/-- `y` with `y^q ∈ R` is integral. -/
theorem isIntegral_of_pow_eq {y : L prm} {r : A prm}
    (h : y ^ q prm = algebraMap (A prm) (L prm) r) : IsIntegral (A prm) y := by
  refine IsIntegral.of_pow (n := q prm) (by have := two_le_q prm; omega) ?_
  rw [h]
  exact isIntegral_algebraMap

/-- For `Good t`, `t b` is integral. -/
theorem isIntegral_mul_bb {t : F prm} (ht : Good prm t) :
    IsIntegral (A prm) (algebraMap (F prm) (L prm) t * bb prm) := by
  obtain ⟨r, hr⟩ := (mem_range_iff prm _).mpr (nonneg_pow_mul_pow prm ht (k := q prm) le_rfl)
  refine isIntegral_of_pow_eq prm (r := r) ?_
  rw [mul_pow, bb_pow_q, ← map_pow, ← map_mul, pow_one] at *
  rw [IsScalarTower.algebraMap_apply (A prm) (F prm) (L prm), hr]

/-- For `Good s`, `s b^{q-1}` is integral. -/
theorem isIntegral_mul_bb_pow {s : F prm} (hs : Good prm s) :
    IsIntegral (A prm) (algebraMap (F prm) (L prm) s * bb prm ^ (q prm - 1)) := by
  have hq := two_le_q prm
  obtain ⟨r, hr⟩ := (mem_range_iff prm _).mpr
    (nonneg_pow_mul_pow prm hs (k := q prm) (m := q prm - 1) (by omega))
  refine isIntegral_of_pow_eq prm (r := r) ?_
  rw [mul_pow, ← pow_mul, mul_comm (q prm - 1) (q prm), pow_mul, bb_pow_q, ← map_pow, ← map_pow,
    ← map_mul, IsScalarTower.algebraMap_apply (A prm) (F prm) (L prm), hr]

/-- `pr₁` maps the integral closure onto `{Good}`. -/
theorem mem_image_iff (d : F prm) :
    (∃ x ∈ integralClosure (A prm) (L prm), pr1 prm x = d) ↔ Good prm d := by
  have := finiteDimensional_L prm
  have hq := two_le_q prm
  have : ValuationRing (A prm) := { toPreValuationRing := preValuationRing_addValuationRing prm.v }
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine good_of_forall prm fun s hs => ?_
    have hint : IsIntegral (A prm)
        (Algebra.trace (F prm) (L prm) (x * (algebraMap (F prm) (L prm) s * bb prm ^ (q prm - 1)))) :=
      Algebra.isIntegral_trace (hx.mul (isIntegral_mul_bb_pow prm hs))
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    have hnn := (mem_range_iff prm _).mp ⟨r, hr⟩
    have htr : Algebra.trace (F prm) (L prm) (x * (algebraMap (F prm) (L prm) s * bb prm ^ (q prm - 1)))
        = (q prm : F prm) * (a prm * s * pr1 prm x) := by
      rw [mul_left_comm, ← Algebra.smul_def, LinearMap.map_smul, trace_mul_pow, smul_eq_mul]
      ring
    rw [htr, AddValuation.map_mul, w_q, zero_add] at hnn
    exact hnn
  · intro ht
    refine ⟨_, isIntegral_mul_bb prm ht, ?_⟩
    rw [← Algebra.smul_def, LinearMap.map_smul, ← pow_one (bb prm), pr1_pow prm (by omega),
      ite_eq_left rfl, smul_eq_mul, mul_one]

/-- **The integral closure of `R` in `L` is not a finite `R`-module.** -/
theorem not_finite_integralClosure :
    ¬ Module.Finite (A prm) (integralClosure (A prm) (L prm)) := by
  intro hfin
  set φ : integralClosure (A prm) (L prm) →ₗ[A prm] F prm :=
    ((pr1 prm).restrictScalars (A prm)).comp (integralClosure (A prm) (L prm)).val.toLinearMap
  refine not_fg prm (M := LinearMap.range φ) (fun d => ?_) ?_
  · rw [← mem_image_iff]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  · rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map _

/-- **`RING_000099` is not N-2.** -/
@[dart_ring_property]
theorem _root_.DartLean.not_P_138_R_99 (prm : R_99.Param.{u}) : ¬ P_138 (R_99 prm) := by
  intro hP
  have hA : P_138 (A prm) := hP
  obtain ⟨_, _, h⟩ := hA
  have := finiteDimensional_L prm
  exact not_finite_integralClosure prm (h (L prm) inferInstance)

end R_99.N2

end DartLean
