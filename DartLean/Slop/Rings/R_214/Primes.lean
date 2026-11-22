module

public import DartLean.Slop.ChainConditions.EventuallyKilledNotFG
public import DartLean.Slop.Excellence.ExcellenceRulesBasic
public import DartLean.Slop.RingProperties.P_141.Def
public import DartLean.Slop.Rings.R_214.Basis
public import DartLean.Slop.Rings.R_214.Points
public import Mathlib.Algebra.DualNumber

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # The prime spectrum of `RING_000214`

* Every prime `P` of `S` contains `ker ρ_k` for some `k : ℕ∞` (`exists_ker_ρ_le`): in the domain
  `S/P` the relation `x̄_{n+1}(x̄_n − x̄_{n+1}) = 0` forces `x̄_{n+1} ∈ {0, x̄_n}`, so the images are
  `x̄₁, …, x̄₁, 0, 0, …` and the quotient map factors through `ρ_k : x_n ↦ t (n ≤ k), 0 (n > k)`.
  Hence every prime of `R_214` contains some `Q_k = ker θ_k` (`exists_ker_θ_le`).
* `Q_∞` is a regular point: `R_{Q_∞}` is a field, since all `x_n` become equal there
  (`x_{n+1}` is a unit killing `x_n − x_{n+1}`), so `R → R_{Q_∞}` factors through `θ_∞`
  (`isRegularLocalRing_Qtop`).
* `Q_N`, `1 ≤ N < ∞`, is not: in `R_{Q_N}` the element `x_{N+2}` is a nonzero nilpotent
  (`x_{N+1}` dies, being killed by the unit `x_N − x_{N+1}`, and `x_{N+2}² = x_{N+1}x_{N+2}`; that
  `x_{N+2}` survives is seen in the dual-number point `x_n ↦ t (n ≤ N)`, `x_{N+2} ↦ ε`, else `0`).
* An element outside `Q_∞` is outside `Q_N` for all large `N` (it involves finitely many `x_n`).

So every nonempty open set contains a non-regular point `Q_N` (`not_subset_regularLocus`), while
`Q_∞` is regular: `R_214` is neither J-0 nor J-1. -/

namespace R_214

variable (prm : R_214.Param.{u})

/-- In a domain, `z (i+1) (z i − z (i+1)) = 0` forces `z = (z₀, …, z₀, 0, 0, …)`. -/
theorem seq_shape {D : Type*} [CommRing D] [IsDomain D] (z : ℕ → D)
    (hz : ∀ i, z (i + 1) * (z i - z (i + 1)) = 0) :
    ∃ k : ℕ∞, ∀ i, z i = if ((i + 1 : ℕ) : ℕ∞) ≤ k then z 0 else 0 := by
  classical
  have step : ∀ i, z (i + 1) = 0 ∨ z (i + 1) = z i := fun i => by
    rcases mul_eq_zero.mp (hz i) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h).symm
  by_cases h : ∃ i, z i = 0
  · refine ⟨(Nat.find h : ℕ∞), fun i => ?_⟩
    have below : ∀ i, i < Nat.find h → z i = z 0 := by
      intro i
      induction i with
      | zero => intro; rfl
      | succ i ih =>
        intro hi
        have hne : z (i + 1) ≠ 0 := Nat.find_min h hi
        rcases step i with h0 | h1
        · exact absurd h0 hne
        · rw [h1, ih (by omega)]
    have above : ∀ i, Nat.find h ≤ i → z i = 0 := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact Nat.find_spec h
      | succ i _ ih => rcases step i with h0 | h1
                       · exact h0
                       · rw [h1, ih]
    split_ifs with hi
    · have h' : i + 1 ≤ Nat.find h := by exact_mod_cast hi
      exact below i (by omega)
    · have h' : ¬ (i + 1 ≤ Nat.find h) := fun h' => hi (by exact_mod_cast h')
      exact above i (by omega)
  · push Not at h
    refine ⟨⊤, fun i => ?_⟩
    rw [ite_eq_left le_top]
    induction i with
    | zero => rfl
    | succ i ih =>
      rcases step i with h0 | h1
      · exact absurd h0 (h _)
      · rw [h1, ih]

theorem pt_succPNat (k : ℕ∞) (i : ℕ) :
    pt prm k i.succPNat = if ((i + 1 : ℕ) : ℕ∞) ≤ k then Polynomial.X else 0 := by
  simp [pt]

theorem ρ_xs (k : ℕ∞) (i : ℕ) :
    ρ prm k (xs prm i) = if ((i + 1 : ℕ) : ℕ∞) ≤ k then Polynomial.X else 0 := by
  rw [xs, ρ_x, pt_succPNat]

/-- **Every prime of `S` contains some `ker ρ_k`.** -/
theorem exists_ker_ρ_le (P : Ideal (R_214Base prm)) [P.IsPrime] :
    ∃ k : ℕ∞, RingHom.ker (ρ prm k) ≤ P := by
  set z : ℕ → R_214Base prm ⧸ P := fun i => Ideal.Quotient.mk P (xs prm i)
  obtain ⟨k, hk⟩ := seq_shape z fun i => by
    have := xs_rel prm i
    simp only [z, ← map_sub, ← map_mul]
    rw [show xs prm (i + 1) * (xs prm i - xs prm (i + 1)) = 0 by linear_combination -this,
      map_zero]
  set g : Polynomial prm.K →+* R_214Base prm ⧸ P :=
    Polynomial.eval₂RingHom ((Ideal.Quotient.mk P).comp ((π_214 prm).comp C)) (z 0)
  have key : (Ideal.Quotient.mk P).comp (π_214 prm) = g.comp ((ρ prm k).comp (π_214 prm)) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun n => ?_)
    · simp [g, ρ_π]
    · simp only [RingHom.comp_apply, ρ_π, aeval_X]
      have hn := hk n.natPred
      rw [show z n.natPred = Ideal.Quotient.mk P (x_214 prm n) by simp [z, xs_natPred]] at hn
      rw [show π_214 prm (X n) = x_214 prm n from rfl, hn, pt]
      have : ((n.natPred + 1 : ℕ) : ℕ∞) = ((n : ℕ) : ℕ∞) := by simp
      rw [this]
      split_ifs <;> simp [g]
  refine ⟨k, fun a ha => ?_⟩
  obtain ⟨F, rfl⟩ := π_214_surjective prm a
  have := RingHom.congr_fun key F
  simp only [RingHom.comp_apply, RingHom.mem_ker.mp ha, map_zero] at this
  exact (Ideal.Quotient.eq_zero_iff_mem).mp this

/-- `Q_k = ker θ_k`. -/
noncomputable def Q (k : ℕ∞) : Ideal (R_214 prm) := RingHom.ker (θ prm k)

instance (k : ℕ∞) : (Q prm k).IsPrime := RingHom.ker_isPrime _

theorem θ_mk'_eq_zero {k : ℕ∞} {a : R_214Base prm} {s : (m_214 prm).primeCompl}
    (h : θ prm k (IsLocalization.mk' (R_214 prm) a s) = 0) : ρ prm k a = 0 := by
  have hspec := IsLocalization.mk'_spec (R_214 prm) a s
  have h1 := congrArg (θ prm k) hspec
  rw [map_mul, h, zero_mul, θ_algebraMap] at h1
  exact (IsFractionRing.injective (Polynomial prm.K) _) (by rw [← h1, map_zero])

/-- **Every prime of `R_214` contains some `Q_k`.** -/
theorem exists_Q_le (p : Ideal (R_214 prm)) [hp : p.IsPrime] : ∃ k : ℕ∞, Q prm k ≤ p := by
  obtain ⟨k, hk⟩ := exists_ker_ρ_le prm (p.comap (algebraMap (R_214Base prm) (R_214 prm)))
  refine ⟨k, fun y hy => ?_⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (m_214 prm).primeCompl y
  have ha : a ∈ p.comap (algebraMap (R_214Base prm) (R_214 prm)) :=
    hk (RingHom.mem_ker.mpr (θ_mk'_eq_zero prm hy))
  have hspec := IsLocalization.mk'_spec (R_214 prm) a s
  have hmem : IsLocalization.mk' (R_214 prm) a s * algebraMap _ _ (s : R_214Base prm) ∈ p := by
    rw [hspec]; exact ha
  rcases hp.mem_or_mem hmem with h | h
  · exact h
  · exact absurd (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.map_units (R_214 prm) s))
      hp.ne_top

/-! ### `Q_∞` is regular -/

theorem isField_Qtop : IsField (Localization.AtPrime (Q prm ⊤)) := by
  set L := Localization.AtPrime (Q prm ⊤)
  set lam : R_214 prm →+* L := algebraMap (R_214 prm) L
  set ι := algebraMap (R_214Base prm) (R_214 prm)
  have hunit : ∀ i, IsUnit (lam (ι (xs prm (i + 1)))) := fun i => by
    refine IsLocalization.map_units L (⟨ι (xs prm (i + 1)), ?_⟩ : (Q prm ⊤).primeCompl)
    change ι (xs prm (i + 1)) ∉ RingHom.ker (θ prm ⊤)
    rw [RingHom.mem_ker, θ_algebraMap, ρ_xs, ite_eq_left le_top]
    exact (IsFractionRing.injective (Polynomial prm.K) _).ne Polynomial.X_ne_zero |>.trans_eq
      (map_zero _)
  have hall : ∀ i, lam (ι (xs prm i)) = lam (ι (xs prm 0)) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      have r : xs prm (i + 1) * (xs prm i - xs prm (i + 1)) = 0 := by
        linear_combination -(xs_rel prm i)
      have h := congrArg (fun a => lam (ι a)) r
      simp only [map_mul, map_sub, map_zero] at h
      have := (hunit i).mul_right_eq_zero.mp h
      rw [← ih]
      exact (sub_eq_zero.mp this).symm
  set g : Polynomial prm.K →+* L :=
    Polynomial.eval₂RingHom (lam.comp (ι.comp ((π_214 prm).comp C))) (lam (ι (xs prm 0)))
  have key : lam.comp (ι.comp (π_214 prm)) = g.comp ((ρ prm ⊤).comp (π_214 prm)) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun n => ?_)
    · simp [g, ρ_π]
    · simp only [RingHom.comp_apply, ρ_π, aeval_X, pt, le_top, ite_true]
      rw [show π_214 prm (X n) = x_214 prm n from rfl, ← xs_natPred, hall]
      simp [g]
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal,
    Ideal.map_eq_bot_iff_le_ker]
  intro y hy
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (m_214 prm).primeCompl y
  have ha := θ_mk'_eq_zero prm hy
  obtain ⟨F, rfl⟩ := π_214_surjective prm a
  have h1 := RingHom.congr_fun key F
  simp only [RingHom.comp_apply, ha, map_zero] at h1
  have hspec := IsLocalization.mk'_spec (R_214 prm) (π_214 prm F) s
  have h2 := congrArg lam hspec
  rw [map_mul, h1] at h2
  have hu : IsUnit (lam (ι (s : R_214Base prm))) := (IsLocalization.map_units (R_214 prm) s).map lam
  exact RingHom.mem_ker.mpr (hu.mul_left_eq_zero.mp h2)

theorem isRegularLocalRing_Qtop : IsRegularLocalRing (Localization.AtPrime (Q prm ⊤)) :=
  ExcellenceRulesBasic.isRegularLocalRing_of_isField (isField_Qtop prm)

/-! ### `Q_N` (`1 ≤ N < ∞`) is not regular -/

/-- The dual-number point at level `N`. -/
noncomputable def gχ (N : ℕ) (n : ℕ+) : DualNumber (FractionRing (Polynomial prm.K)) :=
  if (n : ℕ) ≤ N then TrivSqZeroExt.inl (algebraMap (Polynomial prm.K) _ Polynomial.X)
  else if (n : ℕ) = N + 2 then DualNumber.eps else 0

/-- Its coefficient map `K → K(t)[ε]`. -/
noncomputable def cχ : prm.K →+* DualNumber (FractionRing (Polynomial prm.K)) :=
  (TrivSqZeroExt.inlHom _ _).comp ((algebraMap (Polynomial prm.K) _).comp Polynomial.C)

theorem I_214_le_ker_χ (N : ℕ) : I_214 prm ≤ RingHom.ker (eval₂Hom (cχ prm) (gχ prm N)) := by
  rw [I_214, Ideal.span_le]
  rintro _ ⟨n, rfl⟩
  have e : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1 := PNat.add_coe n 1
  simp only [SetLike.mem_coe, RingHom.mem_ker, map_mul, map_sub, eval₂Hom_X', gχ, e]
  split_ifs <;> first | omega | simp [DualNumber.eps_mul_eps]

/-- `χ_N : S → K(t)[ε]`. -/
noncomputable def χS (N : ℕ) : R_214Base prm →+* DualNumber (FractionRing (Polynomial prm.K)) :=
  Ideal.Quotient.lift (I_214 prm) (eval₂Hom (cχ prm) (gχ prm N))
    fun _ ha => RingHom.mem_ker.mp (I_214_le_ker_χ prm N ha)

theorem fst_χS (N : ℕ) (a : R_214Base prm) :
    (χS prm N a).fst = algebraMap (Polynomial prm.K) _ (ρ prm N a) := by
  obtain ⟨F, rfl⟩ := π_214_surjective prm a
  have : (TrivSqZeroExt.fstHom (FractionRing (Polynomial prm.K)) (FractionRing (Polynomial prm.K))
      (FractionRing (Polynomial prm.K))).toRingHom.comp ((χS prm N).comp (π_214 prm))
      = (algebraMap (Polynomial prm.K) _).comp ((ρ prm N).comp (π_214 prm)) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun n => ?_)
    · change TrivSqZeroExt.fst (eval₂Hom (cχ prm) (gχ prm N) (C c))
        = algebraMap _ _ (aeval (pt prm N) (C c))
      simp [cχ]
    · simp only [RingHom.comp_apply, ρ_π, aeval_X, pt]
      change (TrivSqZeroExt.fst (eval₂Hom (cχ prm) (gχ prm N) (X n))) = _
      simp only [eval₂Hom_X', gχ, Nat.cast_le]
      split_ifs <;> simp_all
  exact RingHom.congr_fun this F

theorem isUnit_χS (N : ℕ) (s : (m_214 prm).primeCompl) : IsUnit (χS prm N s) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_χS]
  refine Ne.isUnit ?_
  rw [← map_zero (algebraMap (Polynomial prm.K) (FractionRing (Polynomial prm.K)))]
  exact (IsFractionRing.injective (Polynomial prm.K) _).ne (ρ_ne_zero_of_mem prm _ s.property)

/-- `χ_N : R_214 → K(t)[ε]`. -/
noncomputable def χ (N : ℕ) : R_214 prm →+* DualNumber (FractionRing (Polynomial prm.K)) :=
  IsLocalization.lift (M := (m_214 prm).primeCompl) (isUnit_χS prm N)

theorem χ_algebraMap (N : ℕ) (a : R_214Base prm) :
    χ prm N (algebraMap (R_214Base prm) (R_214 prm) a) = χS prm N a :=
  IsLocalization.lift_eq _ a

theorem fst_χ (N : ℕ) (y : R_214 prm) : (χ prm N y).fst = θ prm N y := by
  have : (TrivSqZeroExt.fstHom (FractionRing (Polynomial prm.K)) (FractionRing (Polynomial prm.K))
      (FractionRing (Polynomial prm.K))).toRingHom.comp (χ prm N) = θ prm N := by
    refine IsLocalization.ringHom_ext (m_214 prm).primeCompl (RingHom.ext fun a => ?_)
    simp only [RingHom.comp_apply]
    change (χ prm N (algebraMap _ _ a)).fst = _
    rw [χ_algebraMap, fst_χS, θ_algebraMap]
  exact RingHom.congr_fun this y

theorem χ_xs (N : ℕ) :
    χ prm N (algebraMap (R_214Base prm) (R_214 prm) (xs prm (N + 1))) = DualNumber.eps := by
  rw [χ_algebraMap]
  change eval₂Hom (cχ prm) (gχ prm N) (X (N + 1).succPNat) = _
  rw [eval₂Hom_X', gχ]
  simp

theorem not_isRegularLocalRing_Q {N : ℕ} (hN : 1 ≤ N) :
    ¬ IsRegularLocalRing (Localization.AtPrime (Q prm N)) := by
  intro hreg
  set L := Localization.AtPrime (Q prm N)
  set lam : R_214 prm →+* L := algebraMap (R_214 prm) L
  set ι := algebraMap (R_214Base prm) (R_214 prm)
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  -- `x_{N+1} = xs N` dies in `L`
  have hdie : lam (ι (xs prm (M + 1))) = 0 := by
    have hu : IsUnit (lam (ι (xs prm M - xs prm (M + 1)))) := by
      refine IsLocalization.map_units L
        (⟨ι (xs prm M - xs prm (M + 1)), ?_⟩ : (Q prm ((M + 1 : ℕ) : ℕ∞)).primeCompl)
      change ι (xs prm M - xs prm (M + 1)) ∉ RingHom.ker (θ prm _)
      rw [RingHom.mem_ker, θ_algebraMap, map_sub, ρ_xs, ρ_xs, ite_eq_left (by simp),
        ite_eq_right (by norm_cast; omega), sub_zero]
      exact (IsFractionRing.injective (Polynomial prm.K) _).ne Polynomial.X_ne_zero |>.trans_eq
        (map_zero _)
    have r : xs prm (M + 1) * (xs prm M - xs prm (M + 1)) = 0 := by
      linear_combination -(xs_rel prm M)
    have h := congrArg (fun a => lam (ι a)) r
    simp only [map_mul, map_zero] at h
    exact hu.mul_left_eq_zero.mp h
  -- hence `x_{N+2}` is nilpotent in `L`, so zero (regular local rings are domains)
  have hzero : lam (ι (xs prm (M + 1 + 1))) = 0 := by
    have r := xs_rel prm (M + 1)
    have h := congrArg (fun a => lam (ι a)) r
    simp only [map_mul, hdie, zero_mul] at h
    exact mul_self_eq_zero.mp h
  obtain ⟨⟨s, hs⟩, hs0⟩ :=
    (IsLocalization.map_eq_zero_iff (Q prm ((M + 1 : ℕ) : ℕ∞)).primeCompl L _).mp hzero
  have h := congrArg (fun y => (χ prm (M + 1) y).snd) hs0
  simp only [ι] at h
  simp only [map_mul, χ_xs, DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps, mul_one,
    mul_zero, add_zero, map_zero, TrivSqZeroExt.snd_zero, fst_χ] at h
  exact hs (RingHom.mem_ker.mpr h)

/-! ### Every nonempty open set contains a non-regular point -/

theorem exists_θ_ne_zero_of_top {f : R_214 prm} (hf : θ prm ⊤ f ≠ 0) :
    ∃ N : ℕ, 1 ≤ N ∧ θ prm N f ≠ 0 := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (m_214 prm).primeCompl f
  obtain ⟨F, rfl⟩ := π_214_surjective prm a
  obtain ⟨N0, hN0⟩ := exists_forall_aeval_eq (K := prm.K) (fun n : ℕ+ => (n : ℕ)) (fun M => pt prm M)
    (pt prm ⊤) (fun M j hj => by simp [pt, show ((j : ℕ) : ℕ∞) ≤ M by exact_mod_cast hj.le]) F
  refine ⟨max N0 1, le_max_right _ _, fun h => hf ?_⟩
  have h1 := θ_mk'_eq_zero prm h
  rw [ρ_π, hN0 _ (le_max_left _ _)] at h1
  have hspec := IsLocalization.mk'_spec (R_214 prm) (π_214 prm F) s
  have h2 := congrArg (θ prm ⊤) hspec
  rw [map_mul, θ_algebraMap, θ_algebraMap, ρ_π, h1, map_zero] at h2
  have hu : θ prm ⊤ (algebraMap _ _ (s : R_214Base prm)) ≠ 0 := by
    rw [θ_algebraMap, ← map_zero (algebraMap (Polynomial prm.K) (FractionRing (Polynomial prm.K)))]
    exact (IsFractionRing.injective (Polynomial prm.K) _).ne (ρ_ne_zero_of_mem prm _ s.property)
  rw [θ_algebraMap] at hu
  exact (mul_eq_zero.mp h2).resolve_right hu

theorem ρ_zero_eq_zero_of_mem {a : R_214Base prm} (ha : a ∈ m_214 prm) : ρ prm 0 a = 0 := by
  obtain ⟨F, rfl⟩ := π_214_surjective prm a
  have hpt : pt prm 0 = 0 := by
    funext n
    simp [pt, n.ne_zero]
  rw [ρ_π, hpt, MvPolynomial.aeval_zero]
  have h0 := eval_zero_ρ prm 0 (π_214 prm F)
  rw [ρ_π, hpt, MvPolynomial.aeval_zero] at h0
  simp only [Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Polynomial.eval_C] at h0
  rw [m_214_eq_ker] at ha
  rw [h0, RingHom.mem_ker.mp ha]
  simp

theorem exists_θ_ne_zero_of_zero {f : R_214 prm} (hf : θ prm 0 f ≠ 0) : θ prm 1 f ≠ 0 := by
  have hu : IsUnit f := by
    by_contra hnu
    have hmem := (IsLocalRing.mem_maximalIdeal f).mpr hnu
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (m_214 prm).primeCompl f
    have ha : a ∈ m_214 prm := (IsLocalization.AtPrime.mk'_mem_maximal_iff _ _ _ _).mp hmem
    apply hf
    have hspec := IsLocalization.mk'_spec (R_214 prm) a s
    have h2 := congrArg (θ prm 0) hspec
    rw [map_mul, θ_algebraMap, θ_algebraMap, ρ_zero_eq_zero_of_mem prm ha, map_zero] at h2
    have hne : algebraMap (Polynomial prm.K) (FractionRing (Polynomial prm.K))
        (ρ prm 0 (s : R_214Base prm)) ≠ 0 := by
      rw [← map_zero (algebraMap (Polynomial prm.K) (FractionRing (Polynomial prm.K)))]
      exact (IsFractionRing.injective (Polynomial prm.K) _).ne (ρ_ne_zero_of_mem prm _ s.property)
    exact (mul_eq_zero.mp h2).resolve_right hne
  exact (hu.map (θ prm 1)).ne_zero

/-- **Every nonempty open subset of `Spec R_214` contains a non-regular point.** -/
theorem not_subset_regularLocus (U : Set (PrimeSpectrum (R_214 prm))) (hU : IsOpen U)
    (hne : U.Nonempty) : ¬ U ⊆ regularLocus (R_214 prm) := by
  intro hsub
  obtain ⟨p, hp⟩ := hne
  obtain ⟨V, ⟨f, rfl⟩, hpV, hVU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hU
  have hfp : f ∉ p.asIdeal := (PrimeSpectrum.mem_basicOpen f p).mp hpV
  obtain ⟨k, hk⟩ := exists_Q_le prm p.asIdeal
  have hθ : θ prm k f ≠ 0 := fun h => hfp (hk (RingHom.mem_ker.mpr h))
  obtain ⟨N, hN, hθN⟩ : ∃ N : ℕ, 1 ≤ N ∧ θ prm N f ≠ 0 := by
    induction k using ENat.recTopCoe with
    | top => exact exists_θ_ne_zero_of_top prm hθ
    | coe n =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨1, le_rfl, exists_θ_ne_zero_of_zero prm (by exact_mod_cast hθ)⟩
      · exact ⟨n, hn, hθ⟩
  have hmem : (⟨Q prm N, inferInstance⟩ : PrimeSpectrum (R_214 prm)) ∈ U :=
    hVU ((PrimeSpectrum.mem_basicOpen f _).mpr fun h => hθN (RingHom.mem_ker.mp h))
  exact not_isRegularLocalRing_Q prm hN (hsub hmem)

end R_214

end DartLean
