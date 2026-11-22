module

public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.Rings.R_212.Frohn
public import Mathlib.RingTheory.LocalProperties.Reduced
public import DartLean.Slop.Dimension.CatenaryChainBound
public import DartLean.Slop.RingProperties.P_131.Def
public import DartLean.Slop.ChainConditions.SemiNoetherianCommutative
public import DartLean.Slop.Rings.R_212.Semilocal
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.Rings.R_100222.Def
public import DartLean.Slop.Rings.R_212.ZeroDivisorPair

@[expose] public section

/-! # `R_212`: ring-property facts

Proofs of `P_m` facts about `R_212` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000001` ("commutative") holds for `RING_000212`.** -/
@[dart_ring_property]
theorem P_1_R_212 (prm : R_212.Param) : P_1 (R_212 prm) := by
  dsimp [P_1]
  infer_instance

end

section

universe u

/-! ### `RING_000212` is reduced (`PROP_000010`)

Frohn's decomposition `I = ⋂ᵢ P_i` into primes (`R_212.eq_zero_of_forall_mem_frohnPrime`) makes
`R₀ = K[A, B]/I` reduced (`R_212.isReduced_base`), and a localization of a reduced ring is
reduced. -/

/-- **`RING_000212` is reduced.** -/
@[dart_ring_property]
theorem P_10_R_212 (prm : R_212.Param.{u}) : P_10 (R_212 prm) := by
  have := R_212.isReduced_base prm
  exact inferInstanceAs (IsReduced (Localization (S_212 prm)))

end

section

universe u

/-! ### `RING_000212` is not co-Hopfian (`PROP_000083`)

`y₀` is not killed by the `Q`-point (`evQ(y₀) = 1`), so it is a nonzerodivisor of `R_212`
(`R_212.mem_nonZeroDivisors_of_evQ'_ne_zero`), but it lies in `M·R` (`evM(y₀) = 0`), so it is not
a unit. -/

/-- **`RING_000212` is not (left) co-Hopfian.** -/
@[dart_ring_property]
theorem not_P_83_left_R_212 (prm : R_212.Param.{u}) : ¬ P_83.left (R_212 prm) := by
  intro h
  set y := algebraMap (R_212Base prm) (R_212 prm) (y_212 prm 0) with hy
  have hQ : evQ_212' prm y = 1 := by simp [hy, y_212, φ_212]
  have hM : evM_212' prm y = 0 := by simp [hy, y_212]
  have hnzd := R_212.mem_nonZeroDivisors_of_evQ'_ne_zero prm (r := y) (by rw [hQ]; exact one_ne_zero)
  have hu := h y fun z hz => (mem_nonZeroDivisors_iff_right.mp hnzd) z hz
  have := (hu.map (evM_212' prm)).ne_zero
  exact this hM

end

section

universe u

/-! ### `RING_000212` satisfies ACC on principal ideals (`PROP_000088`)

DaRT records `has_on_left = true` / `has_on_right = true` with citation `CITE_000695` — Daniel
Frohn, *A counterexample concerning ACCP in power series rings*, Comm. Algebra **30** (2002),
no. 6, 2961–2966.  This is the positive half of Frohn's example: `R = R_212` has ACCP (in fact
pan-acc, his part 3) while `R[[x]] = R_213` does not (his part 2).

**What is formalized.**  Frohn proves the stronger pan-acc, citing Heinzer–Lantz's criterion
[HL 1983, Prop. 2.1] applied to the two localizations `R_M` and `R_Q` and every finitely
generated `J`.  For ACCP alone (`n = 1`, i.e. `J = 0`) the criterion collapses to the two
statements about the adic filtrations of `R₀` proved in `Separation.lean`/`Semilocal.lean`, and
the proof below is self-contained — it does not go through `R_M`, `R_Q` or Krull's intersection
theorem.

**The argument.**  Let `(a) ⊊ (b)`, so `a = b·c` with `c` a non-unit, i.e. (unit criterion
`R_212.isUnit_iff`) `c ∈ M·R` or `c ∈ Q·R`.  Measure a principal ideal by the pair of adic
orders `(ord_M, ord_Q)`, lexicographically.  Passing to a *larger* ideal never increases either
order (`idealOrder_anti`), and:

* if `c ∈ Q·R`, then `ord_Q` strictly drops, because `ord_Q (b) < ⊤`: this is the separation
  `⋂ₙ (Q·R)ⁿ = 0` (`R_212.sepQ_loc`), which holds because `I` is homogeneous for the grading
  centred at `Q`;
* if `c ∉ Q·R`, then `c ∈ M·R` and `ord_M` strictly drops, because `ord_M (b) < ⊤`.  Here
  `⋂ₙ (M·R)ⁿ` is *not* zero (`a₀ = a₀b₀ⁿ`), but `R_212.sepM_loc` says each of its elements is
  annihilated by some `t ∉ M·R`.  If `b` were such an element, the conductor `(a) : (b)` would
  contain both `t ∉ M·R` and `c ∉ Q·R`, hence be contained in neither maximal ideal, hence be
  all of `R` (`R_212.le_or_le_of_ne_top`) — i.e. `b ∈ (a)`, contradicting strictness.

So the lexicographic measure strictly decreases, and `ℕ∞ ×ₗ ℕ∞` is well-founded. -/

/-- **ACC on principal ideals for `RING_000212`.** -/
theorem wellFoundedGT_isPrincipal_R_212 (prm : R_212.Param.{u}) :
    WellFoundedGT {I : Ideal (R_212 prm) // Submodule.IsPrincipal I} := by
  set M' : Ideal (R_212 prm) := RingHom.ker (evM_212' prm) with hM'
  set Q' : Ideal (R_212 prm) := RingHom.ker (evQ_212' prm) with hQ'
  refine wellFoundedGT_of_measure
    (fun I : {I : Ideal (R_212 prm) // Submodule.IsPrincipal I} =>
      toLex (idealOrder M' I.val, idealOrder Q' I.val)) ?_
  rintro ⟨I, hI⟩ ⟨J, hJ⟩ hlt
  have hlt' : I < J := hlt
  suffices hsuff : toLex (idealOrder M' J, idealOrder Q' J)
      < toLex (idealOrder M' I, idealOrder Q' I) from hsuff
  set a := Submodule.IsPrincipal.generator (R := R_212 prm) I with ha
  set b := Submodule.IsPrincipal.generator (R := R_212 prm) J with hb
  have hIa : I = Ideal.span {a} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hJb : J = Ideal.span {b} := (Submodule.IsPrincipal.span_singleton_generator J).symm
  obtain ⟨c, hcab⟩ : ∃ c, a = b * c := by
    have hmem : a ∈ J := hlt'.le (by rw [hIa]; exact Ideal.subset_span rfl)
    rw [hJb, Ideal.mem_span_singleton'] at hmem
    obtain ⟨d, hd⟩ := hmem
    exact ⟨d, by rw [← hd]; ring⟩
  have hcnonunit : ¬ IsUnit c := by
    intro hu
    exact hlt'.ne (by rw [hIa, hJb, hcab, Ideal.span_singleton_mul_right_unit hu])
  have hbI : b ∉ I := by
    intro hbmem
    refine hlt'.ne (le_antisymm hlt'.le ?_)
    rw [hJb, Ideal.span_le, Set.singleton_subset_iff]
    exact hbmem
  have hJbot : J ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hlt')
  -- the `Q`-adic order of the bigger ideal is finite
  have hQfin : idealOrder Q' J ≠ ⊤ := by
    intro htop
    refine hJbot ?_
    have hb0 : b = 0 := by
      refine R_212.sepQ_loc prm b fun n => ?_
      have : J ≤ Q' ^ n := (le_pow_iff_lt_idealOrder Q' J n).mpr (htop ▸ (by simp))
      exact this (by rw [hJb]; exact Ideal.subset_span rfl)
    rw [hJb, hb0]
    simp
  have hMle : idealOrder M' J ≤ idealOrder M' I := idealOrder_anti hlt'.le
  rw [Prod.Lex.toLex_lt_toLex']
  by_cases hcQ : evQ_212' prm c = 0
  · -- `c ∈ Q·R`: the `Q`-adic order strictly drops
    refine ⟨hMle, fun _ => ?_⟩
    rw [hIa, hJb]
    exact idealOrder_lt_of_mul_mem hcab (RingHom.mem_ker.mpr hcQ) (hJb ▸ hQfin)
  · -- `c ∈ M·R`: the `M`-adic order strictly drops
    have hcM : evM_212' prm c = 0 := by
      by_contra hcM
      exact hcnonunit ((R_212.isUnit_iff prm c).mpr ⟨hcM, hcQ⟩)
    have hMfin : idealOrder M' J ≠ ⊤ := by
      intro htop
      have hbn : ∀ n : ℕ, b ∈ M' ^ n := by
        intro n
        have : J ≤ M' ^ n := (le_pow_iff_lt_idealOrder M' J n).mpr (htop ▸ (by simp))
        exact this (by rw [hJb]; exact Ideal.subset_span rfl)
      obtain ⟨t, htM, htb⟩ := R_212.sepM_loc prm b hbn
      set C : Ideal (R_212 prm) := Submodule.colon I {b} with hC
      have htC : t ∈ C := by
        rw [hC, Submodule.mem_colon_singleton, smul_eq_mul, htb]
        exact Ideal.zero_mem _
      have hcC : c ∈ C := by
        rw [hC, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, ← hcab, hIa]
        exact Ideal.subset_span rfl
      have hCtop : C ≠ ⊤ := by
        intro htopC
        refine hbI ?_
        have h1 : (1 : R_212 prm) ∈ C := htopC ▸ Submodule.mem_top
        rw [hC, Submodule.mem_colon_singleton, one_smul] at h1
        exact h1
      rcases R_212.le_or_le_of_ne_top prm C hCtop with hle | hle
      · exact htM (RingHom.mem_ker.mp (hle htC))
      · exact hcQ (RingHom.mem_ker.mp (hle hcC))
    have hMlt : idealOrder M' J < idealOrder M' I := by
      rw [hIa, hJb]
      exact idealOrder_lt_of_mul_mem hcab (RingHom.mem_ker.mpr hcM) (hJb ▸ hMfin)
    exact ⟨le_of_lt hMlt, fun heq => absurd heq (ne_of_lt hMlt)⟩

/-- **`PROP_000088` ("ACC principal") holds for `RING_000212`.** -/
@[dart_ring_property]
theorem P_88_left_R_212 (prm : R_212.Param.{u}) : P_88.left (R_212 prm) :=
  wellFoundedGT_isPrincipal_R_212 prm

end

section

universe u

/-! ### `RING_000212` fails DCC on annihilators (`PROP_000090`)

Let `f_i = x_i(y_{i−1} − 1)` (`i ≥ 1`).  For `i < j` the factor `x_i(y_{j−1} − 1)` of `f_i f_j`
is a defining relation (`i ≤ j − 1`), so `f_i f_j = 0`; but `f_i ∉ P_i` (Frohn's prime
`P_i = 𝔓 (V i)` contains neither `a_i` nor `b_{i−1} − 1`), so `f_i² ≠ 0`.  Hence
`ann{f_1, …, f_n}` decreases strictly (`not_P_90_of_orth`). -/

namespace R_212

variable (prm : R_212.Param.{u})

/-- `f_{n+1} = x_{n+1}(y_n − 1)` in `R₀`. -/
noncomputable def fOrth (n : ℕ) : R_212Base prm := x_212 prm (n + 1) * (y_212 prm n - 1)

theorem fOrth_mul_fOrth {m n : ℕ} (h : m ≠ n) : fOrth prm n * fOrth prm m = 0 := by
  have hre : fOrth prm n * fOrth prm m
      = (x_212 prm (n + 1) * (y_212 prm m - 1)) * (x_212 prm (m + 1) * (y_212 prm n - 1)) := by
    simp only [fOrth]; ring
  rw [hre]
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · rw [x_mul_y_sub_one prm (show m + 1 ≤ n by omega), mul_zero]
  · rw [x_mul_y_sub_one prm (show n + 1 ≤ m by omega), zero_mul]

theorem fOrth_mul_self_ne_zero (n : ℕ) : fOrth prm n * fOrth prm n ≠ 0 := by
  intro h0
  have hP := isPrime_frohnPrime prm (W := V (n + 1))
  have hx : x_212 prm (n + 1) ∉ frohnPrime prm (V (n + 1)) := by
    rw [x_mem_frohnPrime_iff prm (good_V _)]; simp
  have hy : y_212 prm n - 1 ∉ frohnPrime prm (V (n + 1)) := by
    rw [y_sub_one_mem_frohnPrime_iff prm (good_V _)]; simp
  have hf : fOrth prm n ∉ frohnPrime prm (V (n + 1)) := fun hm =>
    (hP.mem_or_mem hm).elim hx hy
  exact hf ((hP.mem_or_mem (h0 ▸ Ideal.zero_mem _)).elim id id)

end R_212

/-- **`RING_000212` fails DCC on (left) annihilators.** -/
@[dart_ring_property]
theorem not_P_90_left_R_212 (prm : R_212.Param.{u}) : ¬ P_90.left (R_212 prm) := by
  set g : ℕ → R_212 prm := fun n => algebraMap (R_212Base prm) (R_212 prm) (R_212.fOrth prm n)
  refine R_100222.not_P_90_of_orth g g (fun m n h => ?_) (fun n h => ?_)
  · simp only [g]
    rw [← map_mul, R_212.fOrth_mul_fOrth prm h, map_zero]
  · simp only [g] at h
    rw [← map_mul] at h
    exact R_212.fOrth_mul_self_ne_zero prm n
      (R_212.algebraMap_injective prm (h.trans (map_zero _).symm))

end

section

universe u

/-! ### `RING_000212` is not catenary (`PROP_000131`)

For a `Good` set of variables `W` the prime `𝔓 W` of `R₀` lies in `Q`, so it survives in
`R_212`.  With `W_i = {A_n} ∪ {B_n : n < i}` the primes
`P = 𝔓 W_0 ⊊ 𝔓 W_1 ⊊ ⋯ ⊊ 𝔓 W_L ⊊ Q = 𝔓 (all)` (`y_i − 1` separates consecutive terms) give
chains of every length between the two fixed primes `P·R` and `Q·R`, which a catenary ring
forbids (`not_isCatenaryOrder_of_unbounded_chains`).  (DaRT's write-up uses the analogous chain
`P ⊊ P + (B₀) ⊊ ⋯ ⊆ M`.) -/

namespace R_212

variable (prm : R_212.Param.{u})

theorem frohnPrime_mono {W W' : Set (ℕ ⊕ ℕ)} (hW : Good W) (hW' : Good W') (h : W ⊆ W') :
    frohnPrime prm W ≤ frohnPrime prm W' := by
  intro f hf
  obtain ⟨F, rfl⟩ := π_212_surjective prm f
  rw [mem_frohnPrime_iff prm hW] at hf
  rw [mem_frohnPrime_iff prm hW']
  exact Ideal.span_mono (Set.image_mono h) hf

/-- The point `𝔓 W · R_212` of `Spec R_212`. -/
noncomputable def specPt (W : Set (ℕ ⊕ ℕ)) (hW : Good W) : PrimeSpectrum (R_212 prm) :=
  ⟨frohnPrime' prm W, by have := Fact.mk hW; infer_instance⟩

theorem specPt_lt {W W' : Set (ℕ ⊕ ℕ)} (hW : Good W) (hW' : Good W') (h : W ⊆ W') {n : ℕ}
    (hn : Sum.inr n ∈ W') (hn' : Sum.inr n ∉ W) : specPt prm W hW < specPt prm W' hW' := by
  have := Fact.mk hW
  have := Fact.mk hW'
  refine lt_of_le_of_ne ?_ ?_
  · change frohnPrime' prm W ≤ frohnPrime' prm W'
    exact Ideal.map_mono (frohnPrime_mono prm hW hW' h)
  · intro heq
    have h2 : frohnPrime' prm W = frohnPrime' prm W' := congrArg PrimeSpectrum.asIdeal heq
    have h3 := congrArg (Ideal.comap (algebraMap (R_212Base prm) (R_212 prm))) h2
    rw [comap_frohnPrime', comap_frohnPrime'] at h3
    have hy : y_212 prm n - 1 ∈ frohnPrime prm W' :=
      (y_sub_one_mem_frohnPrime_iff prm hW' n).mpr hn
    rw [← h3, y_sub_one_mem_frohnPrime_iff prm hW n] at hy
    exact hn' hy

/-- `W^L_i = {A_n} ∪ {B_n : n < i}` for `i ≤ L`, and all variables for `i = L + 1`. -/
def chainSet (L i : ℕ) : Set (ℕ ⊕ ℕ) := {j | Sum.elim (fun _ => True) (fun n => n < i ∨ L < i) j}

theorem good_chainSet (L i : ℕ) : Good (chainSet L i) := fun _ _ _ => Or.inl trivial

/-- The chain `P·R = 𝔓 W_0 < ⋯ < 𝔓 W_L < Q·R` of length `L + 1`. -/
noncomputable def chain (L : ℕ) : LTSeries (PrimeSpectrum (R_212 prm)) where
  length := L + 1
  toFun i := specPt prm (chainSet L i) (good_chainSet L i)
  step i := by
    refine specPt_lt prm _ _ ?_ (n := i) ?_ ?_
    · rintro (_k | n) hj
      · trivial
      · simp only [chainSet, Set.mem_ofPred_eq, Sum.elim_inr, Fin.val_castSucc,
          Fin.val_succ] at hj ⊢
        omega
    · simp only [chainSet, Set.mem_ofPred_eq, Sum.elim_inr, Fin.val_succ]
      omega
    · simp only [chainSet, Set.mem_ofPred_eq, Sum.elim_inr, Fin.val_castSucc]
      have := i.isLt
      omega

/-- The fixed lower end `P·R`. -/
def lowSet : Set (ℕ ⊕ ℕ) := {j | Sum.elim (fun _ => True) (fun _ => False) j}

theorem good_lowSet : Good lowSet := fun _ _ _ => Or.inl trivial

theorem good_univ : Good (Set.univ : Set (ℕ ⊕ ℕ)) := fun _ _ _ => Or.inl trivial

theorem chain_head (L : ℕ) : (chain prm L).head = specPt prm lowSet good_lowSet := by
  have : chainSet L 0 = lowSet := by
    ext (k | n) <;> simp [chainSet, lowSet]
  simp only [RelSeries.head, chain, Fin.val_zero]
  congr 1

theorem chain_last (L : ℕ) : (chain prm L).last = specPt prm Set.univ good_univ := by
  have : chainSet L (L + 1) = Set.univ := by
    ext (k | n) <;> simp [chainSet]
  simp only [RelSeries.last, chain, Fin.val_last]
  congr 1

end R_212

/-- **`RING_000212` is not catenary.** -/
@[dart_ring_property]
theorem not_P_131_R_212 (prm : R_212.Param.{u}) : ¬ P_131 (R_212 prm) := by
  rintro ⟨_, hcat⟩
  exact not_isCatenaryOrder_of_unbounded_chains
    (p := R_212.specPt prm R_212.lowSet R_212.good_lowSet)
    (q := R_212.specPt prm Set.univ R_212.good_univ)
    (fun L => ⟨R_212.chain prm L, R_212.chain_head prm L, R_212.chain_last prm L,
      by simp [R_212.chain]⟩) hcat

end

section

universe u

/-! ### `RING_000212` is semi-Noetherian (`PROP_000176`)

`R_212` has exactly the two maximal ideals `M·R = ker evM'` and `Q·R = ker evQ'`
(`R_212.le_or_le_of_ne_top`), and `J(R)ⁿ ⊆ (Q·R)ⁿ` with `⋂ₙ (Q·R)ⁿ = 0` (`R_212.sepQ_loc`), so
`P_176_of_finite_maximal_of_separated` applies.  `R_212` is commutative, so the left and right
versions agree. -/

namespace R_212

variable (prm : R_212.Param.{u})

theorem ker_evQ'_isMaximal : (RingHom.ker (evQ_212' prm)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (evQ_212'_surjective prm)

theorem ker_evM'_isMaximal : (RingHom.ker (evM_212' prm)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (evM_212'_surjective prm)

/-- The maximal ideals of `R_212` are `ker evM'` and `ker evQ'`. -/
theorem isMaximal_eq (m : Ideal (R_212 prm)) (hm : m.IsMaximal) :
    m = RingHom.ker (evM_212' prm) ∨ m = RingHom.ker (evQ_212' prm) := by
  rcases le_or_le_of_ne_top prm m hm.ne_top with h | h
  · exact Or.inl (hm.eq_of_le (ker_evM'_ne_top prm) h)
  · exact Or.inr (hm.eq_of_le (ker_evQ'_ne_top prm) h)

theorem P_176_left : P_176.left (R_212 prm) := by
  refine P_176_of_finite_maximal_of_separated ?_ ?_
  · refine ((Set.finite_singleton (RingHom.ker (evQ_212' prm))).insert (RingHom.ker (evM_212' prm))).subset ?_
    intro m hm
    rcases isMaximal_eq prm m hm with h | h
    · exact Or.inl h
    · exact Or.inr h
  · intro x hx
    have hJ : Ring.jacobson (R_212 prm) ≤ RingHom.ker (evQ_212' prm) := by
      rw [Ring.jacobson_eq_sInf_isMaximal]
      exact sInf_le (ker_evQ'_isMaximal prm)
    exact sepQ_loc prm x fun n => Ideal.pow_right_mono hJ n (hx n)

end R_212

/-- **`RING_000212` is (right) semi-Noetherian.** -/
@[dart_ring_property]
theorem P_176_right_R_212 (prm : R_212.Param.{u}) : P_176.right (R_212 prm) :=
  (RingProperty.left_iff_right_of_isMulCommutative ⟨⟨mul_comm⟩⟩).mp (R_212.P_176_left prm)

end

end DartLean
