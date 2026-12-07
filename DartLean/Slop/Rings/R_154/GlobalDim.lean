module

public import DartLean.Slop.Rings.R_154.Properties
public import DartLean.Slop.Rings.R_154.P_106
public import DartLean.Slop.Rings.R_154.P_107
public import DartLean.Slop.Dimension.GlobalDimensionBounds
public import DartLean.Slop.Dimension.GlobalDimensionSymmetric

@[expose] public section

/-!
# The global dimensions of `RING_000154` are `3`

Write an element of `R = R_154` as `(α, v)`, `α ∈ V = V₁ ∩ V₂`, `v ∈ ℚ(i)/V₁`, with
`(α, v)(β, w) = (αβ, ᾱw + vβ)`, and let `M = {(0, v)}` (`Mideal`).  Put `π = 2 − i`,
`π̄ = 2 + i`, `d = (π̄, 0)` (`dBar`), `d₁ = (π, 0)` and `eₖ = (0, π⁻ᵏ)`.

**Arithmetic.**  Right multiplication by `d` is injective on `R` (`π̄` is a unit of `V₁`), and
`x eₖ = 0 ↔ x ∈ R dᵏ`, `x d₁ = 0 ↔ x ∈ R e₁`, `d eₖ₊₁ = eₖ`.

**The left ideals inside `M`** are `M` and the `R eₖ` (`eq_of_le_Mideal`): the principal left
ideals in `M` form a chain (density of `ℤ[i]` in `V₁`) with simple factors.

**Upper bound.**  `0 → R --·dᵏ--> R --·eₖ--> R eₖ → 0` gives `pd (R eₖ) ≤ 1`, and the infinite
presentation `0 → R⁽ℕ⁾ --ψ--> R⁽ℕ⁾ --φ--> M → 0`, `φ(εₙ) = eₙ₊₁`,
`ψ(x)ₙ = xₙ₊₁ - xₙ d`, gives `pd M ≤ 1`.  A left ideal `L ⊄ M` is principal, `L = R z`
(`isPrincipal_of_not_le_Mideal`), and the kernel of `R → L`, `r ↦ r z`, lies in `M`; so
`pd L ≤ 2` and `l.gl.dim R ≤ 3`.

**Lower bound.**  `0 → R d₁ → R → R/R d₁ → 0`, `0 → R e₁ → R → R d₁ → 0` and
`0 → R --·d--> R → R e₁ → 0`, with `R e₁` not projective (a splitting would give `y` with
`y e₁ = e₁` and `d y = 0`, forcing `y ∈ M` and `y e₁ = 0`).  If `w.gl.dim R ≤ 2` then the
character module of `R/R d₁` has injective dimension `≤ 2`, so (dimension shifting) that of
`R e₁` is injective, and the finitely presented `R e₁` is projective (Lambek), a contradiction.
Hence `w.gl.dim R ≥ 3`, so `l.gl.dim R ≥ 3`.  The right-hand values follow from the
anti-automorphism `R ≃+* Rᵐᵒᵖ` (`R_154.opRingEquiv`).
-/

open CategoryTheory CategoryTheory.Limits Complex

namespace DartLean

open GaussApprox

namespace R_154

/-! ### Coordinates -/

/-- The element `(γ, v)` of `R'`. -/
noncomputable def pt (γ v : ℂ) (hγ : γ ∈ Vcap) (hv : v ∈ GaussRat) : R_154Sub :=
  ⟨elem γ v, elem_mem hγ hv⟩

@[simp] theorem alpha_pt {γ v : ℂ} (hγ : γ ∈ Vcap) (hv : v ∈ GaussRat) :
    alpha (pt γ v hγ hv) = γ := elem_apply_11 _ _

@[simp] theorem vee_pt {γ v : ℂ} (hγ : γ ∈ Vcap) (hv : v ∈ GaussRat) :
    vee (pt γ v hγ hv) = v := elem_apply_01 _ _

theorem conj_piC : (starRingEnd ℂ) piC = piBarC := by
  rw [← conj_piBarC, Complex.conj_conj]

theorem piBarC_ne_zero : piBarC ≠ 0 := by
  rw [← conj_piC]
  exact (map_ne_zero _).mpr DartLean.GaussDigits.piC_ne_zero

theorem inv_piBarC_mem_V₁ : piBarC⁻¹ ∈ V₁ := by
  rw [← conj_piC]; exact inv_conj_piC_mem_V₁

theorem piC_mem_Vcap : piC ∈ Vcap := gaussInt_mem_Vcap _

theorem piBarC_mem_Vcap : piBarC ∈ Vcap := gaussInt_mem_Vcap _

theorem inv_piC_mem_GaussRat : piC⁻¹ ∈ GaussRat := invPi_154_mem_GaussRat

theorem inv_piBarC_mem_GaussRat : piBarC⁻¹ ∈ GaussRat := V₁_le_GaussRat inv_piBarC_mem_V₁

/-- `eₖ = (0, π⁻ᵏ)`, as a matrix. -/
noncomputable def eSub (k : ℕ) : R_154Sub :=
  pt 0 (piC⁻¹ ^ k) (Subring.zero_mem _) (Subring.pow_mem _ inv_piC_mem_GaussRat k)

/-- `eₖ = (0, π⁻ᵏ)`. -/
noncomputable def eK (k : ℕ) : R_154 := mk (eSub k)

@[simp] theorem alpha_eSub (k : ℕ) : alpha (eSub k) = 0 := alpha_pt _ _
@[simp] theorem vee_eSub (k : ℕ) : vee (eSub k) = piC⁻¹ ^ k := vee_pt _ _

/-- `d = (π̄, 0)`, as a matrix. -/
noncomputable def dSub : R_154Sub := pt piBarC 0 piBarC_mem_Vcap (Subring.zero_mem _)

@[simp] theorem alpha_dSub : alpha dSub = piBarC := alpha_pt _ _
@[simp] theorem vee_dSub : vee dSub = 0 := vee_pt _ _

theorem dBar_eq : dBar = mk dSub := rfl

/-- `d₁ = (π, 0)`, as a matrix. -/
noncomputable def d1Sub : R_154Sub := pt piC 0 piC_mem_Vcap (Subring.zero_mem _)

/-- `d₁ = (π, 0)`. -/
noncomputable def d1 : R_154 := mk d1Sub

@[simp] theorem alpha_d1Sub : alpha d1Sub = piC := alpha_pt _ _
@[simp] theorem vee_d1Sub : vee d1Sub = 0 := vee_pt _ _

theorem alpha_dSub_pow (k : ℕ) : alpha (dSub ^ k) = piBarC ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, alpha_mul, ih, alpha_dSub, pow_succ]

theorem vee_dSub_pow (k : ℕ) : vee (dSub ^ k) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, vee_mul, ih, vee_dSub]; ring

theorem dBar_pow (k : ℕ) : dBar ^ k = mk (dSub ^ k) := by rw [dBar_eq, map_pow]

theorem eK_zero : eK 0 = 0 :=
  mk_eq_zero_iff.mpr ⟨alpha_eSub 0, by rw [vee_eSub, pow_zero]; exact Subring.one_mem _⟩

theorem eK_mem_Mideal (k : ℕ) : eK k ∈ Mideal := mem_Mideal_mk.mpr (alpha_eSub k)

theorem eK_ne_zero (k : ℕ) (hk : k ≠ 0) : eK k ≠ 0 := by
  intro h
  obtain ⟨-, h⟩ := mk_eq_zero_iff.mp h
  rw [vee_eSub] at h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have h' : piC⁻¹ ^ (j + 1) * piC ^ j ∈ V₁ :=
    Subring.mul_mem _ h (Subring.pow_mem _ (Vcap_le_V₁ piC_mem_Vcap) j)
  rw [show piC⁻¹ ^ (j + 1) * piC ^ j = piC⁻¹ by
    rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ DartLean.GaussDigits.piC_ne_zero, one_pow, mul_one]] at h'
  exact invPi_154_notMem_V₁ h'

/-! ### Right multiplications -/

/-- Right multiplication by `d = (π̄, 0)` is injective. -/
theorem eq_zero_of_mul_dBar_eq_zero {r : R_154} (h : r * dBar = 0) : r = 0 := by
  obtain ⟨y, rfl⟩ := mk_surjective r
  rw [dBar_eq, ← map_mul, mk_eq_zero_iff, alpha_mul, vee_mul, alpha_dSub, vee_dSub] at h
  obtain ⟨h1, h2⟩ := h
  have hα : alpha y = 0 := (mul_eq_zero.mp h1).resolve_right piBarC_ne_zero
  refine mk_eq_zero_iff.mpr ⟨hα, ?_⟩
  rw [mul_zero, zero_add] at h2
  have := Subring.mul_mem _ h2 inv_piBarC_mem_V₁
  rwa [mul_assoc, mul_inv_cancel₀ piBarC_ne_zero, mul_one] at this

theorem eq_zero_of_mul_dBar_pow_eq_zero {r : R_154} (k : ℕ) (h : r * dBar ^ k = 0) : r = 0 := by
  induction k generalizing r with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', ← mul_assoc] at h
    exact eq_zero_of_mul_dBar_eq_zero (ih h)

theorem dBar_pow_mul_eK (k : ℕ) : dBar ^ k * eK k = 0 := by
  rw [dBar_pow, eK, ← map_mul, mk_eq_zero_iff, alpha_mul, vee_mul, alpha_dSub_pow, vee_dSub_pow,
    alpha_eSub, vee_eSub, map_pow, conj_piBarC]
  refine ⟨mul_zero _, ?_⟩
  rw [mul_zero, add_zero, ← mul_pow, mul_inv_cancel₀ DartLean.GaussDigits.piC_ne_zero, one_pow]
  exact Subring.one_mem _

/-- `d eₖ₊₁ = eₖ`. -/
theorem dBar_mul_eK_succ (k : ℕ) : dBar * eK (k + 1) = eK k := by
  rw [dBar_eq, eK, eK, ← map_mul, mk_eq_mk_iff, alpha_mul, alpha_dSub, alpha_eSub, alpha_eSub,
    mul_zero, vee_mul, alpha_dSub, vee_dSub, vee_eSub, vee_eSub, conj_piBarC]
  refine ⟨rfl, ?_⟩
  rw [zero_mul, add_zero, pow_succ', ← mul_assoc, mul_inv_cancel₀ DartLean.GaussDigits.piC_ne_zero, one_mul,
    sub_self]
  exact Subring.zero_mem _

/-- **`x eₖ = 0 ↔ x ∈ R dᵏ`.** -/
theorem mul_eK_eq_zero_iff (k : ℕ) (r : R_154) : r * eK k = 0 ↔ ∃ s, r = s * dBar ^ k := by
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := mk_surjective r
    rw [eK, ← map_mul, mk_eq_zero_iff, vee_mul, alpha_eSub, vee_eSub, mul_zero, add_zero] at h
    obtain ⟨-, h⟩ := h
    set γ : ℂ := alpha y * piBarC⁻¹ ^ k with hγ
    have hγ1 : γ ∈ V₁ := Subring.mul_mem _ (Vcap_le_V₁ (alpha_mem y))
      (Subring.pow_mem _ inv_piBarC_mem_V₁ k)
    have hγ2 : γ ∈ V₂ := by
      have hc : (starRingEnd ℂ) γ ∈ V₁ := by
        rw [hγ, map_mul, map_pow, map_inv₀, conj_piBarC, inv_pow]
        rw [inv_pow] at h
        exact h
      have := conj_mem_V₂ hc
      rwa [Complex.conj_conj] at this
    have hv : vee y * piBarC⁻¹ ^ k ∈ GaussRat :=
      Subring.mul_mem _ (vee_mem y) (Subring.pow_mem _ inv_piBarC_mem_GaussRat k)
    have hγV : γ ∈ Vcap := ⟨hγ1, hγ2⟩
    refine ⟨mk (pt γ _ hγV hv), ?_⟩
    rw [dBar_pow, ← map_mul, mk_eq_mk_iff, alpha_mul, vee_mul, alpha_pt, vee_pt, alpha_dSub_pow,
      vee_dSub_pow, hγ]
    have hpk : piBarC ^ k ≠ 0 := pow_ne_zero _ piBarC_ne_zero
    refine ⟨?_, ?_⟩
    · rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ piBarC_ne_zero, one_pow, mul_one]
    · rw [mul_zero, zero_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ piBarC_ne_zero, one_pow,
        mul_one, sub_self]
      exact Subring.zero_mem _
  · rintro ⟨s, rfl⟩
    rw [mul_assoc, dBar_pow_mul_eK, mul_zero]

/-- **`x d₁ = 0 ↔ x ∈ R e₁`.** -/
theorem mul_d1_eq_zero_iff (r : R_154) : r * d1 = 0 ↔ r ∈ Ideal.span {eK 1} := by
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := mk_surjective r
    rw [d1, ← map_mul, mk_eq_zero_iff, alpha_mul, vee_mul, alpha_d1Sub, vee_d1Sub, mul_zero,
      zero_add] at h
    obtain ⟨h1, h2⟩ := h
    have hα : alpha y = 0 := (mul_eq_zero.mp h1).resolve_right DartLean.GaussDigits.piC_ne_zero
    refine mem_span_of_div_mem_V₁ (alpha_eSub 1) hα
      (by rw [vee_eSub, pow_one]; exact inv_ne_zero DartLean.GaussDigits.piC_ne_zero) ?_
    rwa [vee_eSub, pow_one, inv_inv]
  · intro h
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp h
    rw [mul_assoc, eK, d1, ← map_mul, mk_eq_zero_iff.mpr, mul_zero]
    rw [alpha_mul, vee_mul, alpha_eSub, vee_eSub, alpha_d1Sub, vee_d1Sub, zero_mul, map_zero,
      zero_mul, zero_add, pow_one, inv_mul_cancel₀ DartLean.GaussDigits.piC_ne_zero]
    exact ⟨rfl, Subring.one_mem _⟩

/-! ### The left ideals inside `M` -/

theorem mem_span_eK_iff {y : R_154Sub} (hy : alpha y = 0) (n : ℕ) :
    mk y ∈ Ideal.span {eK n} ↔ vee y * piC ^ n ∈ V₁ := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h
    obtain ⟨s, rfl⟩ := mk_surjective r
    rw [eK, ← map_mul, mk_eq_mk_iff, vee_mul, alpha_eSub, vee_eSub, mul_zero, add_zero] at hr
    obtain ⟨-, hr⟩ := hr
    have h1 := Subring.mul_mem _ hr (Subring.pow_mem _ (Vcap_le_V₁ piC_mem_Vcap) n)
    have h2 : (starRingEnd ℂ) (alpha s) ∈ V₁ := Vcap_le_V₁ (conj_mem_Vcap (alpha_mem s))
    have h3 := Subring.sub_mem _ h2 h1
    convert h3 using 1
    rw [sub_mul, mul_assoc, ← mul_pow, inv_mul_cancel₀ DartLean.GaussDigits.piC_ne_zero, one_pow, mul_one]
    ring
  · intro h
    refine mem_span_of_div_mem_V₁ (alpha_eSub n) hy
      (by rw [vee_eSub]; exact pow_ne_zero _ (inv_ne_zero DartLean.GaussDigits.piC_ne_zero)) ?_
    rwa [vee_eSub, inv_pow, inv_inv]

/-- `M = ⋃ₙ R eₙ`. -/
theorem exists_mem_span_eK {z : R_154} (hz : z ∈ Mideal) : ∃ n, z ∈ Ideal.span {eK n} := by
  obtain ⟨y, rfl⟩ := mk_surjective z
  have hy := mem_Mideal_mk.mp hz
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_V₁ (vee_mem y)
  exact ⟨n, (mem_span_eK_iff hy n).mpr (by rwa [mul_comm])⟩

/-- **`R eₙ₊₁ / R eₙ` is simple**: an element of `M` outside `R eₙ` generates `eₙ₊₁`. -/
theorem mem_span_or_eK_mem {z : R_154} (hz : z ∈ Mideal) (n : ℕ) :
    z ∈ Ideal.span {eK n} ∨ eK (n + 1) ∈ Ideal.span {z} := by
  obtain ⟨y, rfl⟩ := mk_surjective z
  have hy := mem_Mideal_mk.mp hz
  by_cases h : vee y * piC ^ n ∈ V₁
  · exact Or.inl ((mem_span_eK_iff hy n).mpr h)
  right
  have hv0 : vee y ≠ 0 := fun h0 => h (by rw [h0, zero_mul]; exact Subring.zero_mem _)
  set a := vee y * piC ^ (n + 1) with ha_def
  have ha0 : a ≠ 0 := mul_ne_zero hv0 (pow_ne_zero _ DartLean.GaussDigits.piC_ne_zero)
  have hainv : a⁻¹ ∈ V₁ := by
    by_cases ha : a ∈ V₁
    · refine inv_mem_V₁_of_mul_invPi_notMem ha ?_
      rwa [show a * invPi_154 = vee y * piC ^ n by
        rw [ha_def, invPi_154, pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ DartLean.GaussDigits.piC_ne_zero,
          mul_one]]
    · have hagr : a ∈ GaussRat := Subring.mul_mem _ (vee_mem y)
        (Subring.pow_mem _ (V₁_le_GaussRat (Vcap_le_V₁ piC_mem_Vcap)) _)
      exact (V₁_total hagr ha0).resolve_left ha
  refine mem_span_of_div_mem_V₁ hy (alpha_eSub (n + 1)) hv0 ?_
  rw [vee_eSub]
  convert hainv using 1
  rw [ha_def, mul_inv, inv_pow, mul_comm]

/-- **The left ideals inside `M` are `M` and the `R eⱼ`.** -/
theorem eq_of_le_Mideal {L : Ideal R_154} (hL : L ≤ Mideal) :
    L = Mideal ∨ ∃ j, L = Ideal.span {eK j} := by
  classical
  by_cases hall : ∀ n, eK n ∈ L
  · left
    refine le_antisymm hL fun z hz => ?_
    obtain ⟨n, hn⟩ := exists_mem_span_eK hz
    exact (Ideal.span_singleton_le_iff_mem _).mpr (hall n) hn
  · right
    push Not at hall
    have hk : eK (Nat.find hall) ∉ L := Nat.find_spec hall
    have hk0 : Nat.find hall ≠ 0 := fun h => hk (by rw [h, eK_zero]; exact L.zero_mem)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hjL : eK j ∈ L := by
      have := Nat.find_min hall (show j < Nat.find hall by omega)
      push Not at this
      exact this
    refine ⟨j, le_antisymm (fun z hz => ?_) ((Ideal.span_singleton_le_iff_mem _).mpr hjL)⟩
    rcases mem_span_or_eK_mem (hL hz) j with h | h
    · exact h
    · rw [hj] at hk
      exact absurd ((Ideal.span_singleton_le_iff_mem _).mpr hz h) hk

/-! ### Projective dimensions of the left ideals inside `M` -/

/-- `0 → R --·dᵏ--> R --·eₖ--> R eₖ → 0`, so `pd (R eₖ) ≤ 1`. -/
theorem hasPDLE_span_eK (k : ℕ) :
    HasProjectiveDimensionLE (ModuleCat.of R_154 (Ideal.span {eK k})) 1 := by
  refine hasProjectiveDimensionLE_one_of_exact (K := R_154) (P := R_154)
    (LinearMap.toSpanSingleton R_154 R_154 (dBar ^ k))
    (LinearMap.toSpanSingleton R_154 (Ideal.span {eK k})
      ⟨eK k, Ideal.mem_span_singleton_self _⟩) ?_ ?_ ?_
  · refine fun r => ⟨fun h => ?_, ?_⟩
    · have h' : r * eK k = 0 := congrArg Subtype.val h
      obtain ⟨s, hs⟩ := (mul_eK_eq_zero_iff k r).mp h'
      exact ⟨s, hs.symm⟩
    · rintro ⟨s, rfl⟩
      apply Subtype.ext
      change s * dBar ^ k * eK k = 0
      rw [mul_assoc, dBar_pow_mul_eK, mul_zero]
  · intro a b h
    have h' : a * dBar ^ k = b * dBar ^ k := h
    exact sub_eq_zero.mp (eq_zero_of_mul_dBar_pow_eq_zero k (by rw [sub_mul, h', sub_self]))
  · rintro ⟨z, hz⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    exact ⟨r, rfl⟩

/-- `φ : R⁽ℕ⁾ → M`, `εₙ ↦ eₙ₊₁`. -/
noncomputable def phiM : (ℕ →₀ R_154) →ₗ[R_154] Mideal :=
  Finsupp.linearCombination R_154 fun n => (⟨eK (n + 1), eK_mem_Mideal _⟩ : Mideal)

/-- `ψ : R⁽ℕ⁾ → R⁽ℕ⁾`, `ψ(x)ₙ = xₙ₊₁ - xₙ d`. -/
noncomputable def psiM : (ℕ →₀ R_154) →ₗ[R_154] (ℕ →₀ R_154) :=
  Finsupp.lcomapDomain (· + 1) (add_left_injective 1) -
    Finsupp.mapRange.linearMap (LinearMap.toSpanSingleton R_154 R_154 dBar)

theorem psiM_apply (x : ℕ →₀ R_154) (n : ℕ) : psiM x n = x (n + 1) - x n * dBar := by
  simp [psiM, Finsupp.lcomapDomain]

theorem psiM_single_succ (n : ℕ) (r : R_154) :
    psiM (Finsupp.single (n + 1) r) = Finsupp.single n r - Finsupp.single (n + 1) (r * dBar) := by
  ext m
  rw [psiM_apply, Finsupp.sub_apply]
  rcases eq_or_ne m n with rfl | hm
  · simp
  rcases eq_or_ne m (n + 1) with rfl | hm'
  · simp
  · simp [Ne.symm hm, Ne.symm hm']

theorem psiM_single_zero (r : R_154) :
    psiM (Finsupp.single 0 r) = -Finsupp.single 0 (r * dBar) := by
  ext m
  rw [psiM_apply, Finsupp.neg_apply]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [Ne.symm hm]

theorem phiM_single (n : ℕ) (r : R_154) :
    (phiM (Finsupp.single n r) : R_154) = r * eK (n + 1) := by
  simp [phiM]

theorem phiM_psiM (x : ℕ →₀ R_154) : phiM (psiM x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single n r =>
    apply Subtype.ext
    cases n with
    | zero =>
      rw [psiM_single_zero, map_neg, Submodule.coe_neg, phiM_single, mul_assoc,
        dBar_mul_eK_succ, eK_zero, mul_zero, neg_zero, Submodule.coe_zero]
    | succ n =>
      rw [psiM_single_succ, map_sub, Submodule.coe_sub, phiM_single, phiM_single, mul_assoc,
        dBar_mul_eK_succ, sub_self, Submodule.coe_zero]

theorem psiM_injective : Function.Injective psiM := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hrec : ∀ n, x (n + 1) = x n * dBar := fun n =>
    sub_eq_zero.mp (by rw [← psiM_apply, hx]; rfl)
  by_contra hne
  obtain ⟨n, hn⟩ : ∃ n, x n ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Finsupp.ext h)
  have hall : ∀ m, x (n + m) ≠ 0 := by
    intro m
    induction m with
    | zero => simpa using hn
    | succ m ih =>
      rw [← add_assoc, hrec]
      exact fun h => ih (eq_zero_of_mul_dBar_eq_zero h)
  set s := x.support.sup id
  have hmem : n + (s + 1) ∈ x.support := Finsupp.mem_support_iff.mpr (hall _)
  have := Finset.le_sup (f := id) hmem
  simp only [id] at this
  omega

/-- Pushing `r` from slot `n` to slot `n + m`. -/
theorem single_sub_mem_range_psiM (n m : ℕ) (r : R_154) :
    Finsupp.single n r - Finsupp.single (n + m) (r * dBar ^ m) ∈ LinearMap.range psiM := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : Finsupp.single (n + m) (r * dBar ^ m) -
        Finsupp.single (n + (m + 1)) (r * dBar ^ (m + 1)) ∈ LinearMap.range psiM :=
      ⟨Finsupp.single (n + m + 1) (r * dBar ^ m), by
        rw [psiM_single_succ, pow_succ, mul_assoc, ← add_assoc]⟩
    have := add_mem ih h2
    rwa [sub_add_sub_cancel] at this

theorem exists_sub_single_mem_range_psiM (x : ℕ →₀ R_154) :
    ∃ N, ∀ s, N ≤ s → ∃ c, x - Finsupp.single s c ∈ LinearMap.range psiM := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, fun s _ => ⟨0, by simp⟩⟩
  | add x y hx hy =>
    obtain ⟨N₁, h₁⟩ := hx
    obtain ⟨N₂, h₂⟩ := hy
    refine ⟨max N₁ N₂, fun s hs => ?_⟩
    obtain ⟨c₁, hc₁⟩ := h₁ s (le_of_max_le_left hs)
    obtain ⟨c₂, hc₂⟩ := h₂ s (le_of_max_le_right hs)
    refine ⟨c₁ + c₂, ?_⟩
    rw [Finsupp.single_add, show x + y - (Finsupp.single s c₁ + Finsupp.single s c₂) =
      x - Finsupp.single s c₁ + (y - Finsupp.single s c₂) by abel]
    exact add_mem hc₁ hc₂
  | single n r =>
    refine ⟨n, fun s hs => ⟨r * dBar ^ (s - n), ?_⟩⟩
    have := single_sub_mem_range_psiM n (s - n) r
    rwa [show n + (s - n) = s by omega] at this

theorem exact_psiM_phiM : Function.Exact psiM phiM := by
  intro x
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := exists_sub_single_mem_range_psiM x
    obtain ⟨c, hc⟩ := hN N le_rfl
    have hφ : phiM (Finsupp.single N c) = 0 := by
      obtain ⟨w, hw⟩ := hc
      have h1 := phiM_psiM w
      rw [hw, map_sub, hx, zero_sub, neg_eq_zero] at h1
      exact h1
    have hc0 : c * eK (N + 1) = 0 := by
      have := congrArg Subtype.val hφ
      rwa [phiM_single] at this
    obtain ⟨c', rfl⟩ := (mul_eK_eq_zero_iff (N + 1) c).mp hc0
    have hpush := single_sub_mem_range_psiM 0 N (c' * dBar)
    have h0 : Finsupp.single 0 (c' * dBar) ∈ LinearMap.range psiM :=
      ⟨Finsupp.single (0 : ℕ) (-c'), by rw [psiM_single_zero, neg_mul, Finsupp.single_neg, neg_neg]⟩
    have hs : Finsupp.single N (c' * dBar ^ (N + 1)) ∈ LinearMap.range psiM := by
      have := sub_mem h0 hpush
      rwa [sub_sub_cancel, zero_add, mul_assoc, ← pow_succ'] at this
    have := add_mem hc hs
    rwa [sub_add_cancel] at this
  · rintro ⟨w, rfl⟩
    exact phiM_psiM w

theorem phiM_surjective : Function.Surjective phiM := by
  rintro ⟨z, hz⟩
  obtain ⟨n, hn⟩ := exists_mem_span_eK hz
  have hn' : z ∈ Ideal.span {eK (n + 1)} := by
    refine (Ideal.span_singleton_le_iff_mem _).mpr ?_ hn
    rw [← dBar_mul_eK_succ n]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hn'
  exact ⟨Finsupp.single n r, Subtype.ext (phiM_single n r)⟩

/-- **`pd M ≤ 1`**, from the presentation `0 → R⁽ℕ⁾ --ψ--> R⁽ℕ⁾ --φ--> M → 0`. -/
theorem hasPDLE_Mideal : HasProjectiveDimensionLE (ModuleCat.of R_154 Mideal) 1 :=
  hasProjectiveDimensionLE_one_of_exact psiM phiM exact_psiM_phiM psiM_injective phiM_surjective

/-- Every left ideal inside `M` has projective dimension `≤ 1`. -/
theorem hasPDLE_of_le_Mideal {L : Ideal R_154} (hL : L ≤ Mideal) :
    HasProjectiveDimensionLE (ModuleCat.of R_154 L) 1 := by
  rcases eq_of_le_Mideal hL with rfl | ⟨j, rfl⟩
  · exact hasPDLE_Mideal
  · exact hasPDLE_span_eK j

theorem pdlt_of_ge {X : ModuleCat.{0} R_154} {n m : ℕ}
    (h : HasProjectiveDimensionLT X n) (hnm : n ≤ m) : HasProjectiveDimensionLT X m := by
  have := h
  exact hasProjectiveDimensionLT_of_ge X n m hnm

/-! ### The upper bound -/

/-- **Every left ideal of `R_154` has projective dimension `≤ 2`.** -/
theorem hasPDLE_ideal (L : Ideal R_154) : HasProjectiveDimensionLE (ModuleCat.of R_154 L) 2 := by
  by_cases hL : L ≤ Mideal
  · exact pdlt_of_ge (hasPDLE_of_le_Mideal hL) (by norm_num)
  obtain ⟨z, hz⟩ := (isPrincipal_of_not_le_Mideal hL).principal
  have hzL : z ∈ L := by rw [hz]; exact Submodule.mem_span_singleton_self z
  have hzM : alphaHom z ≠ 0 := by
    intro h
    refine hL ?_
    rw [hz, Submodule.span_le, Set.singleton_subset_iff]
    exact h
  let f : R_154 →ₗ[R_154] L := LinearMap.toSpanSingleton R_154 L ⟨z, hzL⟩
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [hz] at hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨r, rfl⟩
  have hker : LinearMap.ker f ≤ Mideal := by
    intro r hr
    have h0 : r * z = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hr)
    have h1 : alphaHom r * alphaHom z = 0 := by rw [← map_mul, h0, map_zero]
    exact (mul_eq_zero.mp h1).resolve_right hzM
  let C : ShortComplex (ModuleCat.{0} R_154) :=
    { X₁ := ModuleCat.of R_154 (LinearMap.ker f)
      X₂ := ModuleCat.of R_154 R_154
      X₃ := ModuleCat.of R_154 L
      f := ModuleCat.ofHom (LinearMap.ker f).subtype
      g := ModuleCat.ofHom f
      zero := ModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.mem_ker.mp x.property) }
  have hC : C.ShortExact := ModuleCat.shortComplex_shortExact C
    (LinearMap.exact_subtype_ker_map f) (Submodule.injective_subtype _) hf
  have h₁ : HasProjectiveDimensionLT C.X₁ 2 := hasPDLE_of_le_Mideal hker
  have h₂ : HasProjectiveDimensionLT C.X₂ 3 :=
    pdlt_of_ge (projective_iff_hasProjectiveDimensionLT_one.mp
      (inferInstanceAs (Projective (ModuleCat.of R_154 R_154)))) (by norm_num)
  exact hC.hasProjectiveDimensionLT_X₃ 2 h₁ h₂

theorem globalDimension_le_three : globalDimension.{0} R_154 ≤ ((3 : ℕ) : WithBot ℕ∞) :=
  globalDimension_le_succ_of_forall_ideal R_154 2 hasPDLE_ideal

/-! ### The lower bound -/

/-- **`R e₁` is not projective.** -/
theorem not_projective_span_eK_one : ¬ Module.Projective R_154 (Ideal.span {eK 1}) := by
  intro hproj
  let g : R_154 →ₗ[R_154] Ideal.span {eK 1} :=
    LinearMap.toSpanSingleton R_154 _ ⟨eK 1, Ideal.mem_span_singleton_self _⟩
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨r, rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  set y := s ⟨eK 1, Ideal.mem_span_singleton_self _⟩
  have hye : y * eK 1 = eK 1 :=
    congrArg Subtype.val (LinearMap.congr_fun hs ⟨eK 1, Ideal.mem_span_singleton_self _⟩)
  have hdy : dBar * y = 0 := by
    have h0 : (dBar • (⟨eK 1, Ideal.mem_span_singleton_self _⟩ : Ideal.span {eK 1})) = 0 := by
      apply Subtype.ext
      change dBar * eK 1 = 0
      rw [dBar_mul_eK_succ, eK_zero]
    have := congrArg s h0
    rwa [map_smul, map_zero, smul_eq_mul] at this
  have hαd : alphaHom dBar ≠ 0 := by
    rw [dBar, alphaHom_diag]
    intro h
    exact piBarC_ne_zero (congrArg Subtype.val h)
  have hyM : y ∈ Mideal := by
    have h1 : alphaHom dBar * alphaHom y = 0 := by rw [← map_mul, hdy, map_zero]
    exact (mul_eq_zero.mp h1).resolve_left hαd
  have := mul_eq_zero_of_mem_Mideal hyM (eK_mem_Mideal 1)
  rw [hye] at this
  exact eK_ne_zero 1 one_ne_zero this

/-- **Dimension shifting on character modules** along `0 → K → R → X → 0`. -/
theorem rightDual_shift {S : Type} [Ring S] {K X : Type} [AddCommGroup K] [Module S K]
    [AddCommGroup X] [Module S X] (i : K →ₗ[S] S) (p : S →ₗ[S] X)
    (hi : Function.Injective i) (hex : Function.Exact i p) (hp : Function.Surjective p) (k : ℕ)
    (h : HasInjectiveDimensionLT (ModuleCat.of Sᵐᵒᵖ (RightDual S X)) (k + 2)) :
    HasInjectiveDimensionLT (ModuleCat.of Sᵐᵒᵖ (RightDual S K)) (k + 1) := by
  let E : (Fin 1 → S) ≃ₗ[S] S := LinearEquiv.funUnique (Fin 1) S S
  let i' : K →ₗ[S] (Fin 1 → S) := E.symm.toLinearMap ∘ₗ i
  let p' : (Fin 1 → S) →ₗ[S] X := p ∘ₗ E.toLinearMap
  have h0 : ∀ x, p' (i' x) = 0 := fun x => by
    simp only [i', p', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    exact hex.apply_apply_eq_zero x
  have hi' : Function.Injective i' := E.symm.injective.comp hi
  have hp' : Function.Surjective p' := hp.comp E.surjective
  have hex' : Function.Exact i' p' := by
    intro y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := (hex (E y)).mp hy
      refine ⟨x, ?_⟩
      simp only [i', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hx, LinearEquiv.symm_apply_apply]
    · rintro ⟨x, rfl⟩
      exact h0 x
  have hS := dualShortComplex_shortExact i' p' h0 hi' hex' hp'
  exact hS.hasInjectiveDimensionLT_X₃ (k + 1) (hasInjectiveDimensionLT_rightDual_pi 1 k) h

/-- If the character module of `R e₁` is injective then `R e₁` is projective
(`0 → R --·d--> R --·e₁--> R e₁ → 0` is a finite presentation). -/
theorem projective_of_injective_rightDual_span_eK_one
    (h : HasInjectiveDimensionLT
      (ModuleCat.of R_154ᵐᵒᵖ (RightDual R_154 (Ideal.span {eK 1}))) 1) :
    Module.Projective R_154 (Ideal.span {eK 1}) := by
  have hinj : Injective (ModuleCat.of R_154ᵐᵒᵖ (RightDual R_154 (Ideal.span {eK 1}))) :=
    injective_iff_hasInjectiveDimensionLT_one.mpr h
  have : Module.Injective R_154ᵐᵒᵖ (RightDual R_154 (Ideal.span {eK 1})) :=
    Module.injective_module_of_injective_object _ _
  let E : (Fin 1 → R_154) ≃ₗ[R_154] R_154 := LinearEquiv.funUnique (Fin 1) R_154 R_154
  let π : (Fin 1 → R_154) →ₗ[R_154] Ideal.span {eK 1} :=
    LinearMap.toSpanSingleton R_154 _ ⟨eK 1, Ideal.mem_span_singleton_self _⟩ ∘ₗ E.toLinearMap
  let α : (Fin 1 → R_154) →ₗ[R_154] (Fin 1 → R_154) :=
    E.symm.toLinearMap ∘ₗ LinearMap.toSpanSingleton R_154 R_154 dBar ∘ₗ E.toLinearMap
  have hπ : Function.Surjective π := by
    rintro ⟨y, hy⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨E.symm r, by simp [π]⟩
  have hex : LinearMap.range α = LinearMap.ker π := by
    ext v
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    have hπv : ((π v : Ideal.span {eK 1}) : R_154) = E v * eK 1 := rfl
    constructor
    · rintro ⟨w, rfl⟩
      apply Subtype.ext
      rw [hπv]
      simp only [α, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        LinearMap.toSpanSingleton_apply, smul_eq_mul]
      rw [mul_assoc, show dBar * eK 1 = 0 by rw [dBar_mul_eK_succ, eK_zero], mul_zero]
      rfl
    · intro hv
      have h0 : E v * eK 1 = 0 := by rw [← hπv, hv]; rfl
      obtain ⟨s, hs⟩ := (mul_eK_eq_zero_iff 1 (E v)).mp h0
      refine ⟨E.symm s, ?_⟩
      apply E.injective
      simp only [α, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        LinearMap.toSpanSingleton_apply, smul_eq_mul, hs, pow_one]
  exact projective_of_baer_rightDual π hπ α hex (Module.Baer.of_injective this)

/-- **`w.gl.dim R_154 ≥ 3`**: `pd (R ⧸ R d₁) = 3` is witnessed even by flat dimension. -/
theorem not_weakGlobalDim_le_two : ¬ weakGlobalDim R_154 ≤ ((2 : ℕ) : WithBot ℕ∞) := by
  intro h
  set J := Ideal.span ({d1} : Set R_154)
  have h3 := (weakGlobalDim_le_natCast_iff R_154 2).mp h (ModuleCat.of R_154 (R_154 ⧸ J))
  have hX : HasInjectiveDimensionLT (ModuleCat.of R_154ᵐᵒᵖ (RightDual R_154 (R_154 ⧸ J))) 3 :=
    hasInjectiveDimensionLT_rightDual_of_hasFlatDimensionLT 3 _ h3
  have hJ : HasInjectiveDimensionLT (ModuleCat.of R_154ᵐᵒᵖ (RightDual R_154 J)) 2 :=
    rightDual_shift J.subtype J.mkQ (Submodule.injective_subtype _)
      (LinearMap.exact_subtype_mkQ J) J.mkQ_surjective 1 hX
  let q : R_154 →ₗ[R_154] J := LinearMap.toSpanSingleton R_154 J ⟨d1, Ideal.mem_span_singleton_self _⟩
  have hq : Function.Surjective q := by
    rintro ⟨y, hy⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨r, rfl⟩
  have hexq : Function.Exact (Ideal.span ({eK 1} : Set R_154)).subtype q := by
    intro r
    constructor
    · intro hr
      have h0 : r * d1 = 0 := congrArg Subtype.val hr
      exact ⟨⟨r, (mul_d1_eq_zero_iff r).mp h0⟩, rfl⟩
    · rintro ⟨⟨r, hr⟩, rfl⟩
      exact Subtype.ext ((mul_d1_eq_zero_iff r).mpr hr)
  have hE : HasInjectiveDimensionLT
      (ModuleCat.of R_154ᵐᵒᵖ (RightDual R_154 (Ideal.span {eK 1}))) 1 :=
    rightDual_shift _ q (Submodule.injective_subtype _) hexq hq 0 hJ
  exact not_projective_span_eK_one (projective_of_injective_rightDual_span_eK_one hE)

theorem not_globalDimension_le_two : ¬ globalDimension.{0} R_154 ≤ ((2 : ℕ) : WithBot ℕ∞) :=
  fun h => not_weakGlobalDim_le_two ((weakGlobalDim_le_globalDimension R_154).trans h)

/-- `x ≤ 3` and `x ≰ 2` force `x = 3` in `WithBot ℕ∞`. -/
theorem eq_three_of_le_of_not_le {x : WithBot ℕ∞} (hle : x ≤ ((3 : ℕ) : WithBot ℕ∞))
    (hnot : ¬ x ≤ ((2 : ℕ) : WithBot ℕ∞)) : x = 3 := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd bot_le hnot
  | coe y =>
    induction y using ENat.recTopCoe with
    | top => exact absurd hle (by decide)
    | coe k =>
      have h1' : (k : ℕ∞) ≤ 3 := WithBot.coe_le_coe.mp hle
      have h1 : k ≤ 3 := by exact_mod_cast h1'
      have h2 : ¬ k ≤ 2 := fun hk => hnot (WithBot.coe_le_coe.mpr (by exact_mod_cast hk))
      have : k = 3 := by omega
      subst this; rfl

end R_154

end DartLean
