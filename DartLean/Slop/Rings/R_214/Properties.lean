module

public import DartLean.Slop.Rings.R_214.NilpotentMaximalNotAnalyticallyUnramified
public import DartLean.Slop.Rings.R_214.P_155
public import DartLean.Slop.Rings.R_214.PrimeQuotients
public import DartLean.Slop.CommutativeAlgebra.PrimeQuotientCover
public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.ChainConditions.SemiNoetherianCommutative
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Regular.DomainNotField
public import DartLean.Slop.Rings.R_214.Basis
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_90.Def

@[expose] public section

/-! # `R_214`: ring-property facts

Proofs of `P_m` facts about `R_214` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_214 (prm : R_214.Param.{u}) : P_1 (R_214 prm) := by
  dsimp [P_1, R_214]
  infer_instance

end

section

/-- **`PROP_000023` (local) holds for `RING_000214`**: the ring is `Localization.AtPrime (m_214
prm)`, which is local by construction (already an instance, see `Slop/Rings/R_214/Def.lean`). -/
@[dart_ring_property]
theorem P_23_R_214 (prm : R_214.Param.{u}) : P_23 (R_214 prm) := by
  dsimp [P_23]
  infer_instance

end

section

universe u

/-! ### `RING_000214` is not co-Hopfian (`PROP_000083`)

`x₁` is a nonzerodivisor (Heinzer–Lantz's basis `x₁ᵉ x_F`, `R_214.mul_x_one_eq_zero_loc`) lying in
the maximal ideal, hence a regular non-unit. -/

/-- **`RING_000214` is not (left) co-Hopfian.** -/
@[dart_ring_property]
theorem not_P_83_left_R_214 (prm : R_214.Param.{u}) : ¬ P_83.left (R_214 prm) :=
  not_P_83_of_regular_nonunit (fun _ hy => R_214.mul_x_one_eq_zero_loc prm hy)
    ((IsLocalRing.mem_maximalIdeal _).mp (R_214.x_one_mem_maximalIdeal prm))

/-- **`RING_000214` is not right co-Hopfian.** -/
@[dart_ring_property]
theorem not_P_83_right_R_214 (prm : R_214.Param.{u}) : ¬ P_83.right (R_214 prm) := fun h =>
  not_P_83_left_R_214 prm
    ((RingProperty.left_iff_right_of_isMulCommutative ⟨⟨mul_comm⟩⟩).mpr h)

end

section

universe u

/-! ### `RING_000214` fails DCC on annihilators (`PROP_000090`)

`C_n = ann{x_j − x_{j+1} : j ≤ n + 1}` is a decreasing chain of annihilators.  It contains
`a_n = x₂ ⋯ x_{n+2}` because `x_{j+1}(x_j − x_{j+1}) = 0`, but
`a_n (x_{n+2} − x_{n+3}) = x₁x₂ ⋯ x_{n+2} − x₂ ⋯ x_{n+3}` is a difference of two distinct
Heinzer–Lantz basis elements, hence nonzero, so `a_n ∉ C_{n+1}`. -/

namespace R_214

variable (prm : R_214.Param.{u})

/-- `a_n = x₂ ⋯ x_{n+2}` kills `x_{i+1} − x_{i+2}` for `i ≤ n`. -/
theorem mono_Icc_mul_eq_zero {n i : ℕ} (hi : i ≤ n) :
    mono prm (0, Finset.Icc 1 (n + 1)) * (xs prm i - xs prm (i + 1)) = 0 := by
  have hmem : i + 1 ∈ Finset.Icc 1 (n + 1) := by simp; omega
  rw [mono, ← Finset.mul_prod_erase _ _ hmem]
  have := xs_rel prm i
  linear_combination (-(xs prm 0 ^ (0, Finset.Icc 1 (n + 1)).1 *
    ∏ j ∈ (Finset.Icc 1 (n + 1)).erase (i + 1), xs prm j)) * this

theorem mono_Icc_mul_ne_zero (n : ℕ) :
    mono prm (0, Finset.Icc 1 (n + 1)) * (xs prm (n + 1) - xs prm (n + 2)) ≠ 0 := by
  rw [mul_sub, mono_mul_xs, mono_mul_xs, ins_Icc le_rfl,
    ins_succ_of_notMem (b := (0, _)) (by simp)]
  refine mono_sub_mono_ne_zero prm (by simp) (by simp) (by simp)

end R_214

/-- **`RING_000214` fails DCC on (left) annihilators** (`PROP_000090`). -/
@[dart_ring_property]
theorem not_P_90_left_R_214 (prm : R_214.Param.{u}) : ¬ P_90.left (R_214 prm) := by
  intro h
  set ι := algebraMap (R_214Base prm) (R_214 prm)
  set X : ℕ → Set (R_214 prm) := fun n =>
    {y | ∃ i ≤ n, y = ι (R_214.xs prm i - R_214.xs prm (i + 1))}
  obtain ⟨n, hn⟩ := h (fun n => {a | ∀ x ∈ X n, a * x = 0}) (fun n => ⟨X n, rfl⟩)
    (fun n a ha x ⟨i, hi, hx⟩ => ha x ⟨i, by omega, hx⟩)
  have ha : ι (R_214.mono prm (0, Finset.Icc 1 (n + 1)))
      ∈ {a : R_214 prm | ∀ x ∈ X n, a * x = 0} := by
    rintro x ⟨i, hi, rfl⟩
    rw [← map_mul, R_214.mono_Icc_mul_eq_zero prm hi, map_zero]
  have h1 := hn ha _ ⟨n + 1, le_rfl, rfl⟩
  rw [← map_mul] at h1
  exact R_214.mono_Icc_mul_ne_zero prm n (R_214.algebraMap_injective prm (by rw [h1, map_zero]))

end

section

universe u

/-! ### `RING_000214` has infinite uniform dimension (`PROP_000085` fails)

`u_k = x₂ ⋯ x_{k+1} (x_{k+1} − x_{k+2})` (`u₀ = x₁ − x₂`).  These are pairwise orthogonal
(`u_j u_k = 0` for `j < k`, since `u_k` contains the factor `x_{j+2}` killing `x_{j+1} − x_{j+2}`),
nonzero (a difference of two Heinzer–Lantz basis elements), and `u_k² = x₁^{k+1} u_k` with `x₁` a
nonzerodivisor, so `u_k (u_k s) = 0 ⟹ u_k s = 0`.  Orthogonal elements with this property generate
an independent family of principal ideals: an element `u_k s` of `u_k R ∩ Σ_{j ≠ k} u_j R` is
killed by `u_k`.  (This replaces DaRT's free-module/shift argument with the same family `w_k`.) -/

/-- **Orthogonal "semiprime" elements give infinite uniform dimension.**  If `c i ≠ 0`,
`c i c j = 0` for `i ≠ j`, and `c i (c i s) = 0 ⟹ c i s = 0`, then the principal ideals `c i R`
are independent. -/
theorem not_P_85_left_of_orthogonal {R : Type u} [CommRing R] (c : ℕ → R) (hne : ∀ i, c i ≠ 0)
    (horth : ∀ i j, i ≠ j → c i * c j = 0) (hsp : ∀ i s, c i * (c i * s) = 0 → c i * s = 0) :
    ¬ P_85.left R := by
  intro h
  apply h
  refine ⟨fun i => Ideal.span {c i}, fun i hi => hne i ?_, ?_⟩
  · simpa using hi
  · intro i
    rw [Submodule.disjoint_def]
    intro y hy hy'
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    have hle : (⨆ j, ⨆ (_ : j ≠ i), Ideal.span {c j}) ≤ LinearMap.ker (LinearMap.mulLeft R (c i)) := by
      refine iSup_le fun j => iSup_le fun hj => ?_
      rw [Ideal.span_le, Set.singleton_subset_iff]
      simp [horth i j (Ne.symm hj)]
    have h0 : c i * (s * c i) = 0 := hle hy'
    rw [mul_comm s] at h0 ⊢
    exact hsp i s h0

namespace R_214

variable (prm : R_214.Param.{u})

/-- `u_k = x₂ ⋯ x_{k+1} (x_{k+1} − x_{k+2})`. -/
noncomputable def u (k : ℕ) : R_214Base prm :=
  mono prm (0, Finset.Icc 1 k) * (xs prm k - xs prm (k + 1))

theorem u_eq (k : ℕ) : u prm k = mono prm (1, Finset.Icc 1 k) - mono prm (0, Finset.Icc 1 (k + 1)) := by
  have hI : insert (k + 1) (Finset.Icc 1 k) = Finset.Icc 1 (k + 1) := by ext; simp; omega
  rw [u, mul_sub, mono_mul_xs, mono_mul_xs, ins_Icc le_rfl, ins_succ_of_notMem (b := (0, _)) (by simp)]
  simp only [zero_add, hI]

theorem u_ne_zero (k : ℕ) : u prm k ≠ 0 := by
  rw [u_eq]
  exact mono_sub_mono_ne_zero prm (by simp) (by simp) (by simp)

theorem u_mul_u {j k : ℕ} (hjk : j < k) : u prm j * u prm k = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h := mono_Icc_mul_eq_zero prm (n := n) (i := j) (by omega)
  rw [u, u]
  linear_combination (mono prm (0, Finset.Icc 1 j) * (xs prm (n + 1) - xs prm (n + 1 + 1))) * h

theorem mono_mul_prod (e k : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range (k + 1)) :
    mono prm (e, Finset.Icc 1 k) * ∏ i ∈ s, xs prm i = mono prm (e + s.card, Finset.Icc 1 k) := by
  induction s using Finset.induction_on generalizing e with
  | empty => simp
  | insert i s hi ih =>
    have hik : i ≤ k := by have := hs (Finset.mem_insert_self _ _); simp at this; omega
    rw [Finset.prod_insert hi, mul_left_comm, ih e ((Finset.subset_insert _ _).trans hs),
      mul_comm, mono_mul_xs, ins_Icc hik, Finset.card_insert_of_notMem hi]
    ring_nf

theorem mono_sq (k : ℕ) :
    mono prm (0, Finset.Icc 1 k) * mono prm (0, Finset.Icc 1 k)
      = xs prm 0 ^ k * mono prm (0, Finset.Icc 1 k) := by
  have hm : mono prm (0, Finset.Icc 1 k) = ∏ i ∈ Finset.Icc 1 k, xs prm i := by simp [mono]
  nth_rewrite 2 [hm]
  rw [mono_mul_prod prm 0 k _ (fun i hi => by simp at hi ⊢; omega), Nat.card_Icc, hm]
  simp [mono]

theorem u_sq (k : ℕ) : u prm k * u prm k = xs prm 0 ^ (k + 1) * u prm k := by
  have r := xs_rel prm k
  have hm : mono prm (0, Finset.Icc 1 k) * xs prm k = xs prm 0 * mono prm (0, Finset.Icc 1 k) := by
    rw [mono_mul_xs, ins_Icc le_rfl]
    simp [mono]
  have hsq := mono_sq prm k
  rw [u]
  linear_combination (mono prm (0, Finset.Icc 1 k) * mono prm (0, Finset.Icc 1 k)) * r
    + (xs prm k - xs prm (k + 1)) * mono prm (0, Finset.Icc 1 k) * hm
    + xs prm 0 * (xs prm k - xs prm (k + 1)) * hsq

end R_214

/-- **`RING_000214` has infinite (left) uniform dimension** (`PROP_000085` fails). -/
@[dart_ring_property]
theorem not_P_85_left_R_214 (prm : R_214.Param.{u}) : ¬ P_85.left (R_214 prm) := by
  set ι := algebraMap (R_214Base prm) (R_214 prm)
  refine not_P_85_left_of_orthogonal (fun k => ι (R_214.u prm k)) (fun k h => R_214.u_ne_zero prm k
    (R_214.algebraMap_injective prm (by rw [h, map_zero]))) (fun i j hij => ?_) (fun i s hs => ?_)
  · rcases lt_or_gt_of_ne hij with h | h
    · rw [← map_mul, R_214.u_mul_u prm h, map_zero]
    · rw [mul_comm, ← map_mul, R_214.u_mul_u prm h, map_zero]
  · have hx : ∀ n : ℕ, ∀ y : R_214 prm, ι (R_214.xs prm 0) ^ n * y = 0 → y = 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro y hy
        refine ih y (R_214.mul_x_one_eq_zero_loc prm ?_)
        rw [pow_succ] at hy
        have : ι (R_214.xs prm 0) = ι (x_214 prm 1) := rfl
        rw [← this]
        linear_combination hy
    refine hx (i + 1) _ ?_
    rw [← mul_assoc, ← map_pow, ← map_mul, ← R_214.u_sq, map_mul, mul_assoc]
    exact hs

/-- **`RING_000214` has infinite right uniform dimension** (`PROP_000085` fails on the right). -/
@[dart_ring_property]
theorem not_P_85_right_R_214 (prm : R_214.Param.{u}) : ¬ P_85.right (R_214 prm) := fun h =>
  not_P_85_left_R_214 prm ((RingProperty.left_iff_right_of_isMulCommutative ⟨⟨mul_comm⟩⟩).mpr h)

end

section

universe u

/-! ### `RING_000214` is not analytically unramified (`PROP_000120`)

`R_214` is local with `⋂ₙ 𝔪ⁿ = 0` (`R_214.sep_loc`), so it embeds in its `𝔪`-adic completion,
and `v = x₃(x₁ − x₂)` is a nonzero nilpotent (`v² = 0`; `v ≠ 0` since even `v · x₅(x₃ − x₄) ≠ 0`,
`R_214.v3_mul_v5_ne_zero`).  `not_P_120_of_not_isReduced` finishes. -/

/-- **`RING_000214` is not analytically unramified** (`PROP_000120`). -/
@[dart_ring_property]
theorem not_P_120_R_214 (prm : R_214.Param.{u}) : ¬ P_120 (R_214 prm) := by
  have : IsHausdorff (IsLocalRing.maximalIdeal (R_214 prm)) (R_214 prm) := by
    refine ⟨fun x hx => R_214.sep_loc prm x fun n => ?_⟩
    have := (SModEq.zero).mp (hx n)
    simpa [smul_eq_mul, Ideal.mul_top] using this
  refine not_P_120_of_not_isReduced (R_214 prm) fun hred => ?_
  set v := x_214 prm 3 * (x_214 prm 1 - x_214 prm 2)
  have hnil : IsNilpotent (algebraMap (R_214Base prm) (R_214 prm) v) :=
    ⟨2, by
      have h : v ^ 2 = 0 := R_214.v_sq_zero prm 1
      rw [← map_pow, h, map_zero]⟩
  have h0 := hred.eq_zero _ hnil
  apply R_214.v3_mul_v5_ne_zero prm
  apply R_214.algebraMap_injective prm
  rw [map_mul, h0, zero_mul, map_zero]

end

section

universe u

/-! ### `RING_000214` is universally catenary (`PROP_000132`)

Every prime `P` contains `ker f_k` for a surjection `f_k : R_214 → K[t]_{M_k}` onto a localization of
`K[t]` (`R_214.exists_Q_le_one`, `R_214.ker_fk_le`), and `K[t]_{M_k}` is universally catenary, so
`P_132_of_forall_isPrime_exists_quotient` applies.  (DaRT's argument: every non-maximal prime has
quotient `K[t]_{(t)}`.) -/

/-- **`RING_000214` is universally catenary** (`PROP_000132`). -/
@[dart_ring_property]
theorem P_132_R_214 (prm : R_214.Param.{u}) : P_132 (R_214 prm) := by
  refine P_132_of_forall_isPrime_exists_quotient fun P hP => ?_
  obtain ⟨k, hk, hkP⟩ := R_214.exists_Q_le_one prm P
  exact ⟨_, (R_214.ker_fk_le prm k).trans hkP, isUniversallyCatenaryRing_quotient_ker _
    (R_214.fk_surjective prm hk) (R_214.isUniversallyCatenaryRing_loc prm k)⟩

end

section

universe u

/-! ### `RING_000214` is universally Japanese (`PROP_000139`)

Every prime `P` contains `ker f_k` for a surjection `f_k : R_214 → K[t]_{M_k}` onto a localization of
`K[t]` (`R_214.exists_Q_le_one`, `R_214.ker_fk_le`), which is universally Japanese (a localization of
a finite-type algebra over a field), so `P_139_of_forall_isPrime_exists_quotient` applies. -/

/-- **`RING_000214` is universally Japanese** (`PROP_000139`). -/
@[dart_ring_property]
theorem P_139_R_214 (prm : R_214.Param.{u}) : P_139 (R_214 prm) := by
  refine P_139_of_forall_isPrime_exists_quotient fun P hP => ?_
  obtain ⟨k, hk, hkP⟩ := R_214.exists_Q_le_one prm P
  exact ⟨_, (R_214.ker_fk_le prm k).trans hkP, P_139_quotient_ker _
    (R_214.fk_surjective prm hk) (R_214.P_139_loc prm k)⟩

end

section

universe u

/-! ### `RING_000214` is not J-1 (`PROP_000141`)

`Q_∞` is a regular point (`R_{Q_∞}` is a field, `R_214.isRegularLocalRing_Qtop`), so an open
regular locus would be a nonempty open set of regular points, which does not exist
(`R_214.not_subset_regularLocus`).  The regular locus is exactly `{Q_∞}`. -/

/-- **`RING_000214` is not J-1** (`PROP_000141`). -/
@[dart_ring_property]
theorem not_P_141_R_214 (prm : R_214.Param.{u}) : ¬ P_141 (R_214 prm) := by
  rintro ⟨_, hopen⟩
  exact R_214.not_subset_regularLocus prm _ hopen
    ⟨⟨R_214.Q prm ⊤, inferInstance⟩, R_214.isRegularLocalRing_Qtop prm⟩ le_rfl

end

section

universe u

/-! ### `RING_000214` is not J-0 (`PROP_000142`)

Every nonempty open subset of `Spec R_214` contains one of the non-regular minimal primes `Q_N`,
`1 ≤ N < ∞` (`R_214.not_subset_regularLocus`): a basic open `D(f) ∋ p` has `θ_k f ≠ 0` for the
`Q_k ⊆ p`, and then `θ_N f ≠ 0` for some finite `N ≥ 1`. -/

/-- **`RING_000214` is not J-0** (`PROP_000142`). -/
@[dart_ring_property]
theorem not_P_142_R_214 (prm : R_214.Param.{u}) : ¬ P_142 (R_214 prm) := by
  rintro ⟨_, U, hU, hne, hsub⟩
  exact R_214.not_subset_regularLocus prm U hU hne hsub

end

section

universe u

/-! ### `RING_000214` is semi-Noetherian (`PROP_000176`)

`R_214` is local and its maximal ideal is separated, `⋂ₙ 𝔪ⁿ = 0` (`R_214.sep_loc`, from the
grading of `S`: the graded-local lemma), so `P_176_of_finite_maximal_of_separated` applies with
the single maximal ideal `𝔪`. -/

/-- **`RING_000214` is (left) semi-Noetherian.** -/
@[dart_ring_property]
theorem P_176_left_R_214 (prm : R_214.Param.{u}) : P_176.left (R_214 prm) := by
  refine P_176_of_finite_maximal_of_separated ?_ ?_
  · refine (Set.finite_singleton (IsLocalRing.maximalIdeal (R_214 prm))).subset ?_
    intro m hm
    exact IsLocalRing.eq_maximalIdeal hm
  · intro x hx
    refine R_214.sep_loc prm x fun n => ?_
    have hJ : Ring.jacobson (R_214 prm) = IsLocalRing.maximalIdeal (R_214 prm) := by
      rw [Ring.jacobson_eq_sInf_isMaximal]
      refine le_antisymm (sInf_le (IsLocalRing.maximalIdeal.isMaximal _)) (le_sInf ?_)
      intro m hm
      exact (IsLocalRing.eq_maximalIdeal hm).ge
    exact hJ ▸ hx n

end

end DartLean
