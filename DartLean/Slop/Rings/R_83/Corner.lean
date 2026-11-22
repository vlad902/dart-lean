module

public import DartLean.Slop.Rings.R_83.FreeRank
public import DartLean.Slop.EventuallyToeplitz.SterSBlock
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import DartLean.Slop.EventuallyToeplitz.SterSCut

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000083`: rank-one maps in `C`, matrix units, and the corner `E₀₀(eₙ)`

Infrastructure for Šter's `S(C, F)` (`R_83 = SterS.sub C F`):

* `R_83.exists_cEnd_apply_eq`: for `0 ≠ v ∈ f₁V` and `u ∈ f₁V` some `c ∈ C` maps
  `v ↦ u`, with range inside `F u`.
* `eₙ` has `F`-rank one, so `eₙ = v₀ ⊗ φ₀` (`R_83.eLast_apply`) and `eₙ c eₙ = φ₀(c v₀) eₙ`.
* In `S(C, F)`: the matrix units `muAt c i j`, the central scalars `D λ = diag λ`, and
  `ε = E₀₀(eₙ)` with `ε a ε = D (κ a) ε` (`R_83.SterSMU.eps_mul_mul_eps`).
* **Primeness** of `S(C, F)` (`R_83.SterSMU.prime`).
-/

/-! ### Generic matrix-unit lemmas in `M_ℕ(A)` -/

namespace R_83.SterSMU

open SterS

variable {A : Type u} [Ring A]

theorem rowsVanish_muAt (a : A) (i j : ℕ) : RowsVanish (i + 1) (muAt a i j) := by
  intro v p hp
  rw [muAt_apply, Finsupp.single_apply, ite_eq_right (by omega)]

theorem muAt_mem_sub (F : Type*) [CommRing F] [Algebra F A] (a : A) (i j : ℕ) :
    muAt a i j ∈ sub A F :=
  ⟨isToeplitzTail_of_rowsVanish (rowsVanish_muAt a i j), i + 1, fun p q hp => by
    rw [(rowsVanish_muAt a i j).entry hp q]
    exact Subring.zero_mem _⟩

/-- **Sandwich**: `(c E_{ij}) x (d E_{kl}) = (c x_{jk} d) E_{il}`. -/
theorem muAt_mul_mul_muAt (c d : A) (x : E A) (i j k l : ℕ) :
    muAt c i j * x * muAt d k l = muAt (c * entry x j k * d) i l := by
  refine LinearMap.ext fun v => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, muAt_apply, muAt_apply, muAt_apply,
    apply_single]
  simp only [mul_assoc]

theorem entry_mul_muAt_mul (a b : E A) (c : A) (p q i k : ℕ) :
    entry (a * muAt c p q * b) i k = entry a i p * (c * entry b q k) := by
  rw [entry_def, mul_apply_eq_comp, mul_apply_eq_comp, muAt_apply, apply_single]
  rfl

theorem diag_mul_muAt (a c : A) (i j : ℕ) : diag a * muAt c i j = muAt (a * c) i j := by
  refine LinearMap.ext fun v => ?_
  rw [mul_apply_eq_comp, muAt_apply, diag_single, muAt_apply, mul_assoc]

theorem exists_entry_ne_zero {x : E A} (hx : x ≠ 0) : ∃ i j, entry x i j ≠ 0 := by
  by_contra h
  push Not at h
  exact hx (ext_entry fun i j => by rw [h, entry_zero])

theorem muAt_ne_zero {c : A} (hc : c ≠ 0) (i j : ℕ) : muAt c i j ≠ 0 := by
  intro h
  have := congrArg (fun x => entry x i j) h
  simp only [entry_muAt, entry_zero] at this
  exact hc this

theorem entry_mul_diag (x : E A) (a : A) (i j : ℕ) : entry (x * diag a) i j = entry x i j * a := by
  rw [entry_def, mul_apply_eq_comp, e, diag_single, mul_one, apply_single]

variable (F : Type*) [Field F] [Algebra F A]

theorem diag_algebraMap_mem_sub (lam : F) : diag (algebraMap F A lam) ∈ sub A F := by
  refine ⟨⟨0, fun i j _ => ?_⟩, 0, fun i j _ => ?_⟩
  · rw [entry_diag, entry_diag]
    by_cases h : j = i
    · simp [h]
    · have h' : ¬ j + 1 = i + 1 := by omega
      rw [ite_eq_right h, ite_eq_right h']
  · rw [entry_diag]
    split_ifs
    · exact ⟨lam, rfl⟩
    · exact Subring.zero_mem _

theorem diag_algebraMap_comm (lam : F) (x : E A) :
    diag (algebraMap F A lam) * x = x * diag (algebraMap F A lam) :=
  ext_entry fun i j => by rw [DartLean.SterS.entry_diag_mul, entry_mul_diag, Algebra.commutes]

end R_83.SterSMU

namespace R_83

open Module LinearMap

variable {F F' : Type u} [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F']

/-! ### `C` inside `End_F(V)` -/

theorem cEnd_injective : Function.Injective (cEnd : C F F' → S F F') :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

theorem f1S_mul_cEnd (c : C F F') : DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') * cEnd c = cEnd c :=
  congrArg Subtype.val ((Subsemigroup.mem_corner_iff f1_idem).mp c.property).1

theorem cEnd_mul_f1S (c : C F F') : cEnd c * DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') = cEnd c :=
  congrArg Subtype.val ((Subsemigroup.mem_corner_iff f1_idem).mp c.property).2

theorem f1S_cEnd_apply (c : C F F') (v : V F') : DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') (cEnd c v) = cEnd c v := by
  rw [← mul_apply_eq_comp, f1S_mul_cEnd]

theorem cEnd_f1S_apply (c : C F F') (v : V F') : cEnd c (DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') v) = cEnd c v := by
  rw [← mul_apply_eq_comp, cEnd_mul_f1S]

theorem f1S_f1S_apply (v : V F') :
    DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') (DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') v) = DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') v := by
  rw [← mul_apply_eq_comp, f1S_idem.eq]

theorem cEnd_zero : cEnd (0 : C F F') = 0 := rfl

theorem cEnd_algebraMap (lam : F) :
    cEnd (algebraMap F (C F F') lam) = algebraMap F (S F F') lam * DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') := rfl

theorem cEnd_algebraMap_mul_apply (lam : F) (c : C F F') (v : V F') :
    cEnd (algebraMap F (C F F') lam * c) v = lam • cEnd c v := by
  rw [cEnd_mul, cEnd_algebraMap, mul_assoc, f1S_mul_cEnd, mul_apply_eq_comp,
    Module.algebraMap_end_apply]

/-- The corner `f₁ t f₁` of `t ∈ T`, as an element of `C`. -/
noncomputable def cornerOf (t : TT F F') : C F F' :=
  ⟨f1 F F' * t * f1 F F', (Subsemigroup.mem_corner_iff f1_idem).mpr
    ⟨by rw [← mul_assoc, ← mul_assoc, f1_idem.eq], by rw [mul_assoc, f1_idem.eq]⟩⟩

theorem cEnd_cornerOf_apply (t : TT F F') (v : V F') :
    cEnd (cornerOf t) v = DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') (t.val (DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') v)) := rfl

omit [FiniteDimensional F F'] in
theorem isFinRank_smulRight (φ : Module.Dual F (V F')) (u : V F') :
    IsFinRank (φ.smulRight u : S F F') := by
  have hle : range (φ.smulRight u : S F F') ≤ Submodule.span F {u} := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨φ x, rfl⟩
  have : FiniteDimensional F (Submodule.span F {u}) := FiniteDimensional.span_singleton _ _
  exact Submodule.finiteDimensional_of_le hle

/-- The element of `C` cut out of the rank-one map `φ ⊗ u`. -/
noncomputable def rk1 (φ : Module.Dual F (V F')) (u : V F') : C F F' :=
  cornerOf ⟨φ.smulRight u, mem_T_of_isFinRank (isFinRank_smulRight φ u)⟩

theorem cEnd_rk1_apply (φ : Module.Dual F (V F')) (u : V F') (hu : DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') u = u)
    (v : V F') : cEnd (rk1 φ u) v = φ (DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') v) • u := by
  change DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') (φ (DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') v) • u) = _
  rw [map_smul, hu]

omit [FiniteDimensional F F'] in
theorem exists_dual_eq_one {v : V F'} (hv0 : v ≠ 0) : ∃ φ : Module.Dual F (V F'), φ v = 1 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual F (V F'), φ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 ((Module.forall_dual_apply_eq_zero_iff F v).mp h)
  exact ⟨(φ v)⁻¹ • φ, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hφ]⟩

/-- `C` acts transitively on `f₁V ∖ 0`, through rank-one maps. -/
theorem exists_cEnd_apply_eq {v u : V F'} (hv : DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') v = v) (hv0 : v ≠ 0)
    (hu : DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') u = u) :
    ∃ c : C F F', cEnd c v = u ∧ ∀ x, cEnd c x ∈ Submodule.span F {u} := by
  obtain ⟨φ, hφ⟩ := exists_dual_eq_one (F := F) hv0
  refine ⟨rk1 φ u, ?_, fun x => ?_⟩
  · rw [cEnd_rk1_apply φ u hu, hv, hφ, one_smul]
  · rw [cEnd_rk1_apply φ u hu]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)

/-! ### `eₙ = v₀ ⊗ φ₀` -/

theorem eLastT_mul_f1 : eLastT F F' * f1 F F' = eLastT F F' := by
  rw [f1, mul_sub, mul_add, mul_one, eLastT_idem, eLastT_mul_eT]
  abel

theorem f1_mul_eLastT : f1 F F' * eLastT F F' = eLastT F F' := by
  rw [f1, sub_mul, add_mul, one_mul, eLastT_idem, eT_mul_eLastT]
  abel

theorem eLast_mul_f1S : eLast F F' * DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') = eLast F F' :=
  congrArg Subtype.val eLastT_mul_f1

theorem f1S_mul_eLast : DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') * eLast F F' = eLast F F' :=
  congrArg Subtype.val f1_mul_eLastT

theorem exists_eLast_rankOne :
    ∃ (v₀ : V F') (φ₀ : Module.Dual F (V F')), eLast F F' v₀ = v₀ ∧ φ₀ v₀ = 1 ∧
      ∀ z, eLast F F' z = φ₀ z • v₀ := by
  have h1 : finrank F (range (eLast F F')) = 1 := finrank_range_ee (lastIdx F F')
  have hne : range (eLast F F') ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h1
    exact zero_ne_one h1
  obtain ⟨v₀, hv₀mem, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨y, hy⟩ := hv₀mem
  have hfix : eLast F F' v₀ = v₀ := by
    rw [← hy, ← mul_apply_eq_comp, eLast_idem]
  obtain ⟨ψ, hψ⟩ := exists_dual_eq_one (F := F) hv₀
  have hspan := (finrank_eq_one_iff_of_ne_zero' (⟨v₀, y, hy⟩ : range (eLast F F'))
    (fun h => hv₀ (congrArg Subtype.val h))).mp h1
  refine ⟨v₀, ψ.comp (eLast F F'), hfix, by rw [LinearMap.comp_apply, hfix, hψ], fun z => ?_⟩
  obtain ⟨c, hc⟩ := hspan ⟨eLast F F' z, mem_range_self _ z⟩
  have hc' : c • v₀ = eLast F F' z := congrArg Subtype.val hc
  rw [LinearMap.comp_apply, ← hc', map_smul, hψ, smul_eq_mul, mul_one]

variable (F F')

/-- A fixed generator of `range eₙ`. -/
noncomputable def vE : V F' := (exists_eLast_rankOne (F := F) (F' := F')).choose

/-- The coefficient functional: `eₙ z = φ₀ z • v₀`. -/
noncomputable def phiE : Module.Dual F (V F') :=
  (exists_eLast_rankOne (F := F) (F' := F')).choose_spec.choose

variable {F F'}

theorem eLast_vE : eLast F F' (vE F F') = vE F F' :=
  (exists_eLast_rankOne (F := F) (F' := F')).choose_spec.choose_spec.1

theorem phiE_vE : phiE F F' (vE F F') = 1 :=
  (exists_eLast_rankOne (F := F) (F' := F')).choose_spec.choose_spec.2.1

theorem eLast_apply (z : V F') : eLast F F' z = phiE F F' z • vE F F' :=
  (exists_eLast_rankOne (F := F) (F' := F')).choose_spec.choose_spec.2.2 z

theorem vE_ne_zero : vE F F' ≠ (0 : V F') := by
  intro h
  have := phiE_vE (F := F) (F' := F')
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem f1S_vE : DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') (vE F F') = vE F F' := by
  conv_lhs => rw [← eLast_vE (F := F)]
  rw [← mul_apply_eq_comp, f1S_mul_eLast, eLast_vE]

theorem phiE_f1S (z : V F') : phiE F F' (DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') z) = phiE F F' z := by
  have h1 := eLast_apply (F := F) (F' := F') (DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') z)
  rw [← mul_apply_eq_comp, eLast_mul_f1S, eLast_apply] at h1
  have h2 := congrArg (phiE F F') h1
  rw [map_smul, map_smul, phiE_vE, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h2
  exact h2.symm

/-- `eₙ` as an element of `C`. -/
noncomputable def eLastC : C F F' :=
  ⟨eLastT F F', (Subsemigroup.mem_corner_iff f1_idem).mpr
    ⟨f1_mul_eLastT, eLastT_mul_f1⟩⟩

theorem cEnd_eLastC : cEnd (eLastC (F := F) (F' := F')) = eLast F F' := rfl

theorem eLastC_idem : eLastC (F := F) (F' := F') * eLastC = eLastC :=
  cEnd_injective (by rw [cEnd_mul, cEnd_eLastC, eLast_idem])

theorem eLastC_ne_zero : eLastC (F := F) (F' := F') ≠ 0 := by
  intro h
  have := congrArg cEnd h
  rw [cEnd_eLastC, cEnd_zero] at this
  exact (decomp F F').ne_zero _ this

/-- `eₙ c eₙ = φ₀(c v₀) eₙ`. -/
theorem eLastC_mul_mul_eLastC (c : C F F') :
    eLastC * c * eLastC = algebraMap F (C F F') (phiE F F' (cEnd c (vE F F'))) * eLastC := by
  refine cEnd_injective (LinearMap.ext fun z => ?_)
  rw [cEnd_algebraMap_mul_apply, cEnd_mul, cEnd_mul, cEnd_eLastC, mul_apply_eq_comp,
    mul_apply_eq_comp, eLast_apply z, map_smul, map_smul, eLast_apply, smul_smul, smul_smul,
    mul_comm]

end R_83

/-! ### The ring `S(C, F)`: primeness and the corner `ε = E₀₀(eₙ)` -/

namespace R_83.SterSMU

open SterS R_83

variable {F F' : Type u} [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F']

/-- Šter's ring `S(C, F)`, i.e. `R_83` for a general extension. -/
abbrev SC (F F' : Type u) [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F'] :
    Type u := ↥(SterS.sub (C F F') F)

/-- **`S(C, F)` is prime** -/
theorem prime (a b : SC F F') (hab : ∀ r, a * r * b = 0) : a = 0 ∨ b = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨ha, hb⟩ := hne
  obtain ⟨i, p, hip⟩ := exists_entry_ne_zero (fun h => ha (Subtype.ext h))
  obtain ⟨q, k, hqk⟩ := exists_entry_ne_zero (fun h => hb (Subtype.ext h))
  have hne : ∀ c : C F F', c ≠ 0 → ∃ v, cEnd c v ≠ 0 := by
    intro c hc
    by_contra h
    push Not at h
    exact hc (cEnd_injective (LinearMap.ext fun v => by rw [h v, cEnd_zero]; rfl))
  obtain ⟨u, hu⟩ := hne _ hip
  obtain ⟨v, hv⟩ := hne _ hqk
  obtain ⟨c, hc, -⟩ := exists_cEnd_apply_eq (f1S_cEnd_apply _ v) hv (f1S_f1S_apply u)
  have h0 := congrArg (fun x : SC F F' => entry x.val i k) (hab ⟨muAt c p q, muAt_mem_sub F c p q⟩)
  change entry (a.val * muAt c p q * b.val) i k = entry (0 : E (C F F')) i k at h0
  rw [entry_mul_muAt_mul, entry_zero] at h0
  have h1 := congrArg (fun x => cEnd x v) h0
  simp only [cEnd_mul, mul_apply_eq_comp, cEnd_zero, LinearMap.zero_apply] at h1
  rw [hc, cEnd_f1S_apply] at h1
  exact hu h1

/-- The matrix unit `c E_{ij}` in `S(C, F)`. -/
noncomputable def mu (c : C F F') (i j : ℕ) : SC F F' := ⟨muAt c i j, muAt_mem_sub F c i j⟩

theorem mu_mul_mu (c d : C F F') (i j k l : ℕ) :
    mu c i j * mu d k l = if j = k then mu (c * d) i l else 0 := by
  apply Subtype.ext
  change muAt c i j * muAt d k l = _
  rw [muAt_mul]
  split_ifs <;> rfl

/-- The central scalar `λ·1`. -/
noncomputable def D (lam : F) : SC F F' :=
  ⟨diag (algebraMap F (C F F') lam), diag_algebraMap_mem_sub F lam⟩

/-- `λ ↦ λ·1` as a ring homomorphism `F →+* S(C, F)`. -/
noncomputable def Dhom (F F' : Type u) [Field F] [Field F'] [Algebra F F']
    [FiniteDimensional F F'] : F →+* SC F F' where
  toFun := D
  map_one' := Subtype.ext (show diag (algebraMap F (C F F') 1) = (1 : E (C F F')) by
    rw [map_one]; exact diagHom.map_one)
  map_mul' a b := Subtype.ext (show diag (algebraMap F (C F F') (a * b)) =
      diag (algebraMap F (C F F') a) * diag (algebraMap F (C F F') b) by
    rw [map_mul]; exact diagHom.map_mul _ _)
  map_zero' := Subtype.ext (show diag (algebraMap F (C F F') 0) = (0 : E (C F F')) by
    rw [map_zero]; exact diagHom.map_zero)
  map_add' a b := Subtype.ext (show diag (algebraMap F (C F F') (a + b)) =
      diag (algebraMap F (C F F') a) + diag (algebraMap F (C F F') b) by
    rw [map_add]; exact diagHom.map_add _ _)

theorem Dhom_apply (lam : F) : Dhom F F' lam = D lam := rfl

theorem D_comm (lam : F) (x : SC F F') : D lam * x = x * D lam :=
  Subtype.ext (diag_algebraMap_comm F lam x.val)

theorem D_mem_center (lam : F) : D lam ∈ Set.center (SC F F') :=
  Semigroup.mem_center_iff.mpr fun x => (D_comm lam x).symm

theorem D_mul_mu (lam : F) (c : C F F') (i j : ℕ) :
    D lam * mu c i j = mu (algebraMap F (C F F') lam * c) i j :=
  Subtype.ext (diag_mul_muAt _ c i j)

/-- `ε = E₀₀(eₙ)`. -/
noncomputable def eps (F F' : Type u) [Field F] [Field F'] [Algebra F F']
    [FiniteDimensional F F'] : SC F F' := mu eLastC 0 0

theorem eps_idem : eps F F' * eps F F' = eps F F' := by
  rw [eps, mu_mul_mu, ite_eq_left rfl, eLastC_idem]

theorem eps_ne_zero : eps F F' ≠ 0 := fun h =>
  muAt_ne_zero eLastC_ne_zero 0 0 (congrArg Subtype.val h)

/-- The scalar of `ε a ε`. -/
noncomputable def kappa (a : SC F F') : F := phiE F F' (cEnd (entry a.val 0 0) (vE F F'))

theorem eps_mul_mul_eps (a : SC F F') : eps F F' * a * eps F F' = D (kappa a) * eps F F' := by
  apply Subtype.ext
  change muAt eLastC 0 0 * a.val * muAt eLastC 0 0 = diag _ * muAt eLastC 0 0
  rw [muAt_mul_mul_muAt, eLastC_mul_mul_eLastC, diag_mul_muAt]
  rfl

theorem D_mul_eps_eq_zero {lam : F} (h : D lam * eps F F' = 0) : lam = 0 := by
  by_contra hl
  apply eps_ne_zero (F := F) (F' := F')
  have : D lam⁻¹ * (D lam * eps F F') = eps F F' := by
    rw [← mul_assoc, ← Dhom_apply, ← Dhom_apply, ← map_mul, inv_mul_cancel₀ hl, map_one, one_mul]
  rw [← this, h, mul_zero]

theorem eps_D_eps (lam : F) : eps F F' * D lam * eps F F' = D lam * eps F F' := by
  rw [← D_comm, mul_assoc, eps_idem]

/-- In a prime ring, `x ε = 0` for... the left-annihilator form used twice: if `z ≠ 0` then some
`ε r z ≠ 0`. -/
theorem exists_eps_mul_ne_zero {z : SC F F'} (hz : z ≠ 0) : ∃ r, eps F F' * r * z ≠ 0 := by
  by_contra h
  push Not at h
  rcases prime _ _ h with h' | h'
  · exact eps_ne_zero h'
  · exact hz h'

theorem exists_mul_eps_ne_zero {z : SC F F'} (hz : z ≠ 0) : ∃ r, z * r * eps F F' ≠ 0 := by
  by_contra h
  push Not at h
  rcases prime _ _ h with h' | h'
  · exact hz h'
  · exact eps_ne_zero h'

end R_83.SterSMU

end DartLean
