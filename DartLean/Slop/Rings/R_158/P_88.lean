module

public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.Rings.R_158.KillMaps
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

namespace DartLean

open MvPolynomial

/-! # `RING_000158` (progression-free polynomial ring) has ACC on principal ideals (`PROP_000088`)

Let `a₀R ⊆ a₁R ⊆ ⋯` with `aₙ = tₙ aₙ₊₁`, and some `a_N ≠ 0`.

1. *Eventually `tₙ` has nonzero constant term.*  Fix a finite progression-free `U₀` with
   `piS U₀ a_N ≠ 0`; then `piS U₀ aₙ ≠ 0` for `n ≥ N`.  The lowest degree `ord` (trailing degree
   of the homogenisation `xᵢ ↦ xᵢ t`) is additive on the domain `ℚ[xᵢ]`, so
   `ord (piS U₀ aₙ) = ord (piS U₀ tₙ) + ord (piS U₀ aₙ₊₁)` is non-increasing and drops whenever
   `tₙ` has zero constant term.  Past its minimum, every `tₙ` has nonzero constant term.
2. *Eventually all `aₘ` only involve finitely many variables.*  Past that point `n₀`,
   `a_{n₀} = C aₘ` with `C` of nonzero constant term, so `piS U C ≠ 0` for every `U`, and in the
   domain `ℚ[xᵢ]` a factor of `piS U a_{n₀}` only involves variables of `a_{n₀}`
   (`degreeOf_mul_eq`).  With `W` the variables of a lift of `a_{n₀}` and `ρ_W` the endomorphism
   killing the variables outside `W`, joint injectivity of the `piS U` gives `ρ_W aₘ = aₘ`.
3. *Noetherian subalgebra.*  So the chain lives (with `aₘ = ρ_W(tₘ) aₘ₊₁`) in the finitely
   generated `ℚ`-subalgebra `S = ℚ[xᵢ : i ∈ W] ⊆ R_158`, which is Noetherian, hence the chain
   stabilizes there, and so in `R_158`. -/

namespace R_158

open R_158

theorem killOutside_comm (T T' : Set ℤ) (f : MvPolynomial ℤ ℚ) :
    killOutside T (killOutside T' f) = killOutside T' (killOutside T f) := by
  classical
  have : (killOutside T).comp (killOutside T') = (killOutside T').comp (killOutside T) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, killOutside, aeval_X]
    by_cases hi : i ∈ T <;> by_cases hi' : i ∈ T' <;> simp [hi, hi']
  exact congrArg (fun φ : MvPolynomial ℤ ℚ →ₐ[ℚ] MvPolynomial ℤ ℚ => φ f) this

theorem killOutside_eq_self {W : Set ℤ} {P : MvPolynomial ℤ ℚ} (h : ∀ i ∈ P.vars, i ∈ W) :
    killOutside W P = P := by
  classical
  have := MvPolynomial.hom_congr_vars (f₁ := (killOutside W).toRingHom) (f₂ := RingHom.id _)
    (p₁ := P) (p₂ := P) (by ext r; simp [killOutside]) (fun i hi _ => by
      simp [killOutside, h i hi]) rfl
  simpa using this

theorem vars_killOutside_subset (T : Set ℤ) (f : MvPolynomial ℤ ℚ) :
    (killOutside T f).vars ⊆ f.vars := by
  classical
  rw [killOutside]
  refine (vars_aeval _ _).trans fun i hi => ?_
  rw [Finset.mem_biUnion] at hi
  obtain ⟨j, hj, hij⟩ := hi
  split_ifs at hij with h
  · rw [vars_X, Finset.mem_singleton] at hij
    exact hij ▸ hj
  · simp at hij

theorem vars_subset_of_mul_eq {Q P F : MvPolynomial ℤ ℚ} (hQ : Q ≠ 0) (hP : P ≠ 0)
    (h : Q * P = F) : P.vars ⊆ F.vars := by
  intro j hj
  rw [mem_vars_iff_degreeOf_ne_zero] at hj ⊢
  rw [← h, degreeOf_mul_eq hQ hP]
  omega

/-- `ρ_W`: kill the variables outside `W`, as an endomorphism of `R_158`. -/
noncomputable def rho (W : Set ℤ) : R_158 →+* R_158 :=
  Ideal.Quotient.lift R_158Ideal (mk.comp (killOutside W).toRingHom) (by
    have hle : R_158Ideal ≤ RingHom.ker (mk.comp (killOutside W).toRingHom) := by
      rw [R_158Ideal, Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, killOutside_monomial]
      split_ifs
      · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨g, hg, rfl⟩)
      · exact map_zero _
    exact fun _ h => hle h)

theorem rho_mk (W : Set ℤ) (f : MvPolynomial ℤ ℚ) : rho W (mk f) = mk (killOutside W f) :=
  Ideal.Quotient.lift_mk _ _ _

theorem piS_rho (U : Set ℤ) (hU : ProgressionFree U) (W : Set ℤ) (r : R_158) :
    piS U hU (rho W r) = killOutside W (piS U hU r) := by
  obtain ⟨f, rfl⟩ := mk_surjective r
  rw [rho_mk, piS_mk, piS_mk, killOutside_comm]

/-- Homogenisation `xᵢ ↦ xᵢ t`; the trailing degree in `t` is the lowest total degree. -/
noncomputable def hom : MvPolynomial ℤ ℚ →ₐ[ℚ] Polynomial (MvPolynomial ℤ ℚ) :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X

theorem eval_one_hom (P : MvPolynomial ℤ ℚ) : (hom P).eval 1 = P := by
  have : (Polynomial.evalRingHom (1 : MvPolynomial ℤ ℚ)).comp hom.toRingHom = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
    · simp [hom, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
    · simp [hom]
  exact congrArg (fun φ : MvPolynomial ℤ ℚ →+* MvPolynomial ℤ ℚ => φ P) this

theorem coeff_zero_hom (P : MvPolynomial ℤ ℚ) : (hom P).coeff 0 = C (constantCoeff P) := by
  have : (Polynomial.constantCoeff).comp hom.toRingHom =
      (C : ℚ →+* MvPolynomial ℤ ℚ).comp constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
    · simp [hom, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
    · simp [hom]
  exact congrArg (fun φ : MvPolynomial ℤ ℚ →+* MvPolynomial ℤ ℚ => φ P) this

theorem hom_ne_zero {P : MvPolynomial ℤ ℚ} (hP : P ≠ 0) : hom P ≠ 0 := fun h => hP (by
  rw [← eval_one_hom P, h, Polynomial.eval_zero])

/-- The lowest total degree. -/
noncomputable def ord (P : MvPolynomial ℤ ℚ) : ℕ := (hom P).natTrailingDegree

theorem ord_mul {P Q : MvPolynomial ℤ ℚ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ord (P * Q) = ord P + ord Q := by
  rw [ord, map_mul, Polynomial.natTrailingDegree_mul (hom_ne_zero hP) (hom_ne_zero hQ)]
  rfl

theorem one_le_ord {P : MvPolynomial ℤ ℚ} (hP : P ≠ 0) (h0 : constantCoeff P = 0) :
    1 ≤ ord P := by
  rw [Nat.one_le_iff_ne_zero, ord, Ne, Polynomial.natTrailingDegree_eq_zero]
  push Not
  refine ⟨hom_ne_zero hP, ?_⟩
  rw [coeff_zero_hom, h0, map_zero]

end R_158

open R_158 R_158 in
/-- **`RING_000158` has ACC on principal ideals.** -/
@[dart_ring_property]
theorem P_88_left_R_158 : P_88.left R_158 := by
  change WellFoundedGT {I : Ideal R_158 // I.IsPrincipal}
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro c
  have hgen : ∀ n, ∃ g : R_158, (c n).val = Ideal.span {g} := fun n =>
    @Submodule.IsPrincipal.principal _ _ _ _ _ (c n).val (c n).property
  choose a ha using hgen
  have hstep : ∀ n, ∃ s : R_158, a n = s * a (n + 1) := fun n => by
    have hmem : a n ∈ (c (n + 1)).val :=
      c.monotone (Nat.le_succ n) (by rw [ha n]; exact Ideal.subset_span rfl)
    rw [ha (n + 1)] at hmem
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨s, hs.symm⟩
  choose t ht using hstep
  suffices H : ∃ n0, ∀ m ≥ n0, a m ∈ Ideal.span {a n0} by
    obtain ⟨n0, hn0⟩ := H
    refine ⟨n0, fun m hm => Subtype.ext (le_antisymm (c.monotone hm) ?_)⟩
    change (c m).val ≤ (c n0).val
    rw [ha m, ha n0, Ideal.span_le, Set.singleton_subset_iff]
    exact hn0 m hm
  by_cases hz : ∀ n, a n = 0
  · exact ⟨0, fun m _ => by rw [hz m]; exact zero_mem _⟩
  push Not at hz
  obtain ⟨N, hN⟩ := hz
  obtain ⟨U0, hU0, hU0N⟩ := exists_finset_piS_ne_zero hN
  -- Step 1: the lowest degree of `piS U0 (a (N + k))` stabilizes.
  have hne : ∀ k, piS U0 hU0 (a (N + k)) ≠ 0 := by
    intro k
    induction k with
    | zero => exact hU0N
    | succ k ih =>
      intro h0
      apply ih
      rw [ht (N + k), map_mul, show N + k + 1 = N + (k + 1) from rfl, h0, mul_zero]
  have htne : ∀ k, piS U0 hU0 (t (N + k)) ≠ 0 := fun k h0 => hne k (by
    rw [ht (N + k), map_mul, h0, zero_mul])
  set D : ℕ → ℕ := fun k => ord (piS U0 hU0 (a (N + k))) with hDdef
  have hD : ∀ k, D k = ord (piS U0 hU0 (t (N + k))) + D (k + 1) := fun k => by
    simp only [hDdef]
    rw [← ord_mul (htne k) (hne (k + 1)), ← map_mul,
      show N + (k + 1) = N + k + 1 from rfl, ← ht (N + k)]
  have hDanti : Antitone D := antitone_nat_of_succ_le fun k => by rw [hD k]; omega
  classical
  have hex : ∃ d, ∃ k, D k = d := ⟨D 0, 0, rfl⟩
  obtain ⟨k0, hk0⟩ := Nat.find_spec hex
  have hmin : ∀ k, D k0 ≤ D k := fun k => by
    rw [hk0]; exact Nat.find_min' hex ⟨k, rfl⟩
  have hε : ∀ k, k0 ≤ k → constantCoeffQuot (t (N + k)) ≠ 0 := by
    intro k hk h0
    have h1 := one_le_ord (htne k) (by rw [constantCoeff_piS, h0])
    have h2 := hD k
    have h3 : D k ≤ D k0 := hDanti hk
    have h4 := hmin (k + 1)
    omega
  set n0 := N + k0 with hn0
  -- Step 2: the cofactors `a n0 = C * a (n0 + j)` have nonzero constant term.
  have hC : ∀ j, ∃ C : R_158, constantCoeffQuot C ≠ 0 ∧ a n0 = C * a (n0 + j) := by
    intro j
    induction j with
    | zero => exact ⟨1, by simp, (one_mul _).symm⟩
    | succ j ih =>
      obtain ⟨C, hCε, hCeq⟩ := ih
      refine ⟨C * t (n0 + j), ?_, ?_⟩
      · rw [map_mul]
        exact mul_ne_zero hCε (by
          have := hε (k0 + j) (by omega)
          rwa [show N + (k0 + j) = n0 + j by omega] at this)
      · rw [hCeq, ht (n0 + j), mul_assoc]
        rfl
  obtain ⟨f0, hf0⟩ := mk_surjective (a n0)
  set W : Set ℤ := (f0.vars : Set ℤ) with hW
  have hfix : ∀ j, rho W (a (n0 + j)) = a (n0 + j) := by
    intro j
    refine eq_of_forall_piS fun U hU => ?_
    rw [piS_rho]
    obtain ⟨C, hCε, hCeq⟩ := hC j
    by_cases hP : piS (U : Set ℤ) hU (a (n0 + j)) = 0
    · rw [hP, map_zero]
    have hQ : piS (U : Set ℤ) hU C ≠ 0 := fun h0 => hCε (by
      rw [← constantCoeff_piS U hU C, h0, map_zero])
    have hF : piS (U : Set ℤ) hU C * piS (U : Set ℤ) hU (a (n0 + j)) =
        killOutside (U : Set ℤ) f0 := by
      rw [← map_mul, ← hCeq, ← hf0, piS_mk]
    exact killOutside_eq_self fun i hi =>
      vars_killOutside_subset _ _ (vars_subset_of_mul_eq hQ hP hF hi)
  -- Step 3: the finitely generated `ℚ`-subalgebra `ℚ[xᵢ : i ∈ W]` is Noetherian.
  let : Algebra ℚ R_158 := Ideal.Quotient.algebra ℚ
  set S : Subalgebra ℚ R_158 := Algebra.adjoin ℚ (x '' W) with hSdef
  have hmkS : ∀ f : MvPolynomial ℤ ℚ, mk (killOutside W f) ∈ S := by
    classical
    intro f
    induction f using MvPolynomial.induction_on with
    | C q =>
      rw [killOutside, aeval_C]
      have : mk (algebraMap ℚ (MvPolynomial ℤ ℚ) q) = algebraMap ℚ R_158 q :=
        Ideal.Quotient.mk_algebraMap ℚ R_158Ideal q
      rw [this]
      exact S.algebraMap_mem q
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul]
      refine mul_mem hp ?_
      rw [killOutside, aeval_X]
      split_ifs with hi
      · exact Algebra.subset_adjoin ⟨i, hi, rfl⟩
      · rw [map_zero]; exact zero_mem _
  have hS : ∀ r, rho W r ∈ S := fun r => by
    obtain ⟨f, rfl⟩ := mk_surjective r
    rw [rho_mk]
    exact hmkS f
  have hfg : S.FG := Subalgebra.fg_def.mpr ⟨_, f0.vars.finite_toSet.image _, rfl⟩
  have : Algebra.FiniteType ℚ S := (Subalgebra.fg_iff_finiteType S).mp hfg
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℚ S
  let b : ℕ → S := fun j => ⟨a (n0 + j), hfix j ▸ hS _⟩
  have hb : ∀ j, b j = ⟨rho W (t (n0 + j)), hS _⟩ * b (j + 1) := fun j => by
    apply Subtype.ext
    change a (n0 + j) = rho W (t (n0 + j)) * a (n0 + (j + 1))
    conv_lhs => rw [← hfix j, ht (n0 + j), map_mul]
    rw [show n0 + j + 1 = n0 + (j + 1) from rfl, hfix (j + 1)]
  have hmono : Monotone fun j => Ideal.span {b j} := monotone_nat_of_le_succ fun j => by
    rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨_, by rw [hb j, mul_comm]⟩
  obtain ⟨M, hM⟩ := wellFoundedGT_iff_monotone_chain_condition.mp
    (inferInstance : WellFoundedGT (Ideal S)) ⟨_, hmono⟩
  refine ⟨n0 + M, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = n0 + M + j := ⟨m - (n0 + M), by omega⟩
  have hmem : b (M + j) ∈ Ideal.span {b M} := by
    have h := hM (M + j) (by omega)
    change Ideal.span {b M} = Ideal.span {b (M + j)} at h
    rw [h]
    exact Ideal.subset_span rfl
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hmem
  refine Ideal.mem_span_singleton'.mpr ⟨s.val, ?_⟩
  have := congrArg Subtype.val hs
  rw [show n0 + M + j = n0 + (M + j) by omega]
  exact this

end DartLean
