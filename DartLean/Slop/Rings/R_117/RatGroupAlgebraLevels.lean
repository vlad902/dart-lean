module

public import DartLean.Slop.Rings.R_117.P_67
public import DartLean.Slop.Fields.SeparableExpand
public import DartLean.Slop.Valuation.DVRFromPrincipalMaximal
public import DartLean.Slop.MonoidAlgebra.OrderedGroupAlgebraJacobson
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.Logic.Equiv.PartialEquiv

@[expose] public section

namespace DartLean

/-!
# The level tower of the group algebra `ℚ[ℚ]`

`(ℚ, +) = ⋃_{N ≥ 1} (1/N)·ℤ`, so `ℚ[ℚ]` is the directed union of the Laurent rings
`ℚ[(1/N)ℤ] ≅ ℚ[t, t⁻¹]`.  Rather than building Laurent rings, we exploit that **every monomial
`x^q` is a unit of `ℚ[ℚ]`**: each element of `ℚ[ℚ]` is a monomial times an element of the image of

```
levelX N : ℚ[X] →+* ℚ[ℚ],   X ↦ x^{1/N}
```

(`exists_level`), and the tower's transition maps become `Polynomial.expand`:
`levelX (N*e) ∘ expand ℚ e = levelX N` (`levelX_expand`).  This is the `AddMonoidAlgebra ℚ ℕ`
machinery of `DartLean/Slop/Rings/R_117/P_67.lean` (`levelHom`, `psiN`, `exists_lift`) repackaged
through `Polynomial.toFinsuppIso`, which is what makes `Polynomial.expand`, separability and the
PID theory of `ℚ[X]` available at every level.

Two consequences are proved here:

* `ratGroupAlgebra_krullDimLE_one` / `ratGroupAlgebra_ringKrullDim_eq_one` — every nonzero prime
  is maximal, because a strict inclusion of primes contracts to a strict inclusion of primes in
  some `ℚ[X]`, which has dimension one.  *No* separability input is needed for this.
* `ratGroupAlgebra_isDiscreteValuationRing_atPrime` — `ℚ[ℚ]` is **almost Dedekind**.  Fix a
  maximal ideal `𝔪`, choose a level `N₀` whose contraction `𝔮_{N₀} = comap (levelX N₀) 𝔪` is
  nonzero, and let `p` generate it.  `p` is irreducible over the perfect field `ℚ`, hence
  separable, and `p.coeff 0 ≠ 0` because `levelX N₀ X` is a unit; so `DartLean.separable_expand`
  makes `expand ℚ d p` squarefree at every higher level `M = N₀·d`.  Squarefreeness is exactly
  "the multiplicity of the contracted prime never grows along the tower", and it turns
  `t = levelX N₀ p` into a generator of `𝔪·R_𝔪` (`exists_mul_eq_of_mem`).  The Krull intersection
  `⋂ₙ tⁿ = 0` then comes for free from Krull dimension one
  (`krullIntersection_of_valuationRing`), and `DartLean.isDiscreteValuationRing_of_span_maximalIdeal`
  finishes.

Characteristic zero is essential: over `𝔽_p`, `expand 𝔽_p p (t-1) = (t-1)^p`, the value groups get
subdivided, and `𝔽_p[ℚ]` is a one-dimensional Bézout domain that is *not* almost Dedekind.
-/

/-! ### A Krull-intersection criterion -/

open IsLocalRing in
/-- **In a one-dimensional valuation domain, a nonzero element of the maximal ideal is not
infinitely divisible by itself.**  `⋂ₙ (tⁿ)` is prime in a valuation ring (ideals are totally
ordered), it is strictly smaller than `(t) = 𝔪`, so dimension one forces it to be `0`. -/
theorem krullIntersection_of_valuationRing {V : Type*} [CommRing V] [IsDomain V]
    [ValuationRing V] [Ring.KrullDimLE 1 V] {t : V} (ht0 : t ≠ 0)
    (htm : maximalIdeal V = Ideal.span {t}) (y : V) (hy : y ≠ 0) : ∃ n : ℕ, ¬ t ^ n ∣ y := by
  by_contra hall
  push Not at hall
  -- `t` is not a unit.
  have htu : ¬ IsUnit t := by
    intro h
    have : t ∈ maximalIdeal V := htm ▸ Ideal.mem_span_singleton_self t
    exact (mem_maximalIdeal t).mp this h
  -- A power of `t` never divides a smaller power.
  have hpow : ∀ k : ℕ, ¬ t ^ (k + 1) ∣ t ^ k := by
    intro k ⟨c, hc⟩
    have hk : t ^ k ≠ 0 := pow_ne_zero k ht0
    have hcalc : t ^ k * 1 = t ^ k * (t * c) :=
      calc t ^ k * 1 = t ^ k := mul_one _
        _ = t ^ (k + 1) * c := hc
        _ = t ^ k * (t * c) := by ring
    exact htu (IsUnit.of_mul_eq_one c (mul_left_cancel₀ hk hcalc).symm)
  -- `P = ⋂ₙ (tⁿ)`.
  set P : Ideal V := ⨅ n : ℕ, Ideal.span {t ^ n} with hP
  have hmemP : ∀ z : V, z ∈ P ↔ ∀ n : ℕ, t ^ n ∣ z := by
    intro z
    simp [hP, Submodule.mem_iInf, Ideal.mem_span_singleton]
  have hPtop : P ≠ ⊤ := by
    intro h
    have : (1 : V) ∈ P := h ▸ Submodule.mem_top
    exact htu (isUnit_of_dvd_one (by simpa using (hmemP 1).mp this 1))
  have hPprime : P.IsPrime := by
    refine ⟨hPtop, ?_⟩
    intro a b hab
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    obtain ⟨k, hk⟩ : ∃ k, ¬ t ^ k ∣ a := by
      by_contra h; push Not at h; exact ha ((hmemP a).mpr h)
    obtain ⟨j, hj⟩ : ∃ j, ¬ t ^ j ∣ b := by
      by_contra h; push Not at h; exact hb ((hmemP b).mpr h)
    have hak : a ∣ t ^ k := (ValuationRing.dvd_total a (t ^ k)).resolve_right hk
    have hbj : b ∣ t ^ j := (ValuationRing.dvd_total b (t ^ j)).resolve_right hj
    have hdvd : t ^ (k + j + 1) ∣ t ^ k * t ^ j :=
      dvd_trans ((hmemP _).mp hab (k + j + 1)) (mul_dvd_mul hak hbj)
    rw [← pow_add] at hdvd
    exact hpow (k + j) hdvd
  have hPbot : P ≠ ⊥ := fun h => hy (by simpa [h] using (hmemP y).mpr hall)
  have hPmax : P.IsMaximal := Ideal.IsPrime.isMaximal_of_ne_bot hPprime hPbot
  -- `P` is the maximal ideal `(t)`, but `t ∉ (t²)`.
  have hPeq : P = Ideal.span {t} := by
    rw [← htm]; exact (eq_maximalIdeal hPmax)
  have htP : t ∈ P := by rw [hPeq]; exact Ideal.mem_span_singleton_self t
  exact hpow 1 (by simpa using (hmemP t).mp htP 2)

namespace R_117

open Polynomial AddMonoidAlgebra R_117

/-! ### The level maps `ℚ[X] → ℚ[ℚ]` -/

/-- The level-`N` ring hom `ℚ[X] → ℚ[ℚ]`, `X ↦ x^{1/N}`. -/
noncomputable def levelX (N : ℕ) : Polynomial ℚ →+* AddMonoidAlgebra ℚ ℚ :=
  (levelHom N).comp (RingHom.id (AddMonoidAlgebra ℚ ℕ))

theorem levelX_apply (N : ℕ) (p : Polynomial ℚ) :
    levelX N p = levelHom N p := rfl

theorem levelHom_single (N k : ℕ) (c : ℚ) :
    levelHom N (AddMonoidAlgebra.single k c) = AddMonoidAlgebra.single (phiN N k) c := by
  simp [levelHom, AddMonoidAlgebra.mapDomainRingHom_apply]

@[simp] theorem levelX_C (N : ℕ) (c : ℚ) :
    levelX N (Polynomial.C c) = AddMonoidAlgebra.single 0 c := by
  rw [levelX_apply]
  change levelHom N (AddMonoidAlgebra.single 0 c) = _
  rw [levelHom_single]
  norm_num [phiN_apply]

@[simp] theorem levelX_X (N : ℕ) :
    levelX N Polynomial.X = AddMonoidAlgebra.single ((N : ℚ)⁻¹) 1 := by
  rw [levelX_apply]
  change levelHom N (AddMonoidAlgebra.single 1 (1 : ℚ)) = _
  rw [levelHom_single]
  norm_num [phiN_apply]

/-- `levelX N X = x^{1/N}` is a **unit** of `ℚ[ℚ]`. -/
theorem isUnit_levelX_X (N : ℕ) : IsUnit (levelX N Polynomial.X) := by
  refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-(N : ℚ)⁻¹) 1) ?_
  rw [levelX_X, AddMonoidAlgebra.single_mul_single, mul_one, add_neg_cancel,
    ← AddMonoidAlgebra.one_def]

theorem isUnit_single (m : ℚ) : IsUnit (AddMonoidAlgebra.single m (1 : ℚ)) := by
  refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-m) 1) ?_
  rw [AddMonoidAlgebra.single_mul_single, mul_one, add_neg_cancel, ← AddMonoidAlgebra.one_def]

/-- `levelX N` is **injective** (for `N > 0`): `k ↦ k/N` is injective on exponents. -/
theorem levelX_injective {N : ℕ} (hN : 0 < N) : Function.Injective (levelX N) := by
  have hphi : Function.Injective (phiN N) := by
    intro a b hab
    rw [phiN_apply, phiN_apply] at hab
    have hNQ : ((N : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have : (a : ℚ) = (b : ℚ) := by
      field_simp at hab
      exact_mod_cast hab
    exact_mod_cast this
  have h1 : Function.Injective (levelHom N) := by
    intro a b hab
    exact AddMonoidAlgebra.mapDomain_injective hphi hab
  exact h1.comp Function.injective_id

/-- **The tower**: `levelX N` factors through every higher level via `Polynomial.expand`. -/
theorem levelX_expand {N e : ℕ} (hN : 0 < N) (he : 0 < e) (p : Polynomial ℚ) :
    levelX (N * e) (Polynomial.expand ℚ e p) = levelX N p := by
  have hcomp : (levelX (N * e)).comp
      ((Polynomial.expand ℚ e : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ) : Polynomial ℚ →+* Polynomial ℚ)
      = levelX N := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp
    · have hNe : ((N : ℚ) * (e : ℚ)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (Nat.cast_ne_zero.mpr he.ne')
      have hN' : ((N : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have he' : ((e : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
      simp only [RingHom.coe_comp, Function.comp_apply,
        RingHom.coe_coe, Polynomial.expand_X, map_pow, levelX_X]
      rw [AddMonoidAlgebra.single_pow]
      congr 1
      · rw [nsmul_eq_mul]
        push_cast
        rw [mul_inv, ← mul_assoc, mul_comm ((e : ℚ)) ((N : ℚ)⁻¹), mul_assoc,
          mul_inv_cancel₀ he', mul_one]
      · exact one_pow e
  exact congrArg (fun f => f p) hcomp

/-! ### Every element lives at some level -/

/-- **Every element of `ℚ[ℚ]` is a monomial times something at a finite level.** -/
theorem exists_level (z : AddMonoidAlgebra ℚ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ (m : ℚ) (a : Polynomial ℚ),
      z = AddMonoidAlgebra.single m (1 : ℚ) * levelX N a := by
  classical
  set S : Finset ℚ := z.coeff.support with hSdef
  set T : Finset ℚ := insert 0 S with hTdef
  have hTne : T.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  set m : ℚ := T.min' hTne with hmdef
  have hm : ∀ q ∈ S, m ≤ q := fun q hq =>
    Finset.min'_le T q (by rw [hTdef]; exact Finset.mem_insert_of_mem hq)
  set N : ℕ := ∏ q ∈ S, (q - m).den with hNdef
  have hN : 0 < N := Nat.pos_of_ne_zero (by
    rw [hNdef, Finset.prod_ne_zero_iff]
    exact fun q _ => Rat.den_nz _)
  have hz : ∀ q, z.coeff q ≠ 0 → m ≤ q ∧ (q - m).den ∣ N := by
    intro q hq
    have hqS : q ∈ S := Finsupp.mem_support_iff.mpr hq
    exact ⟨hm q hqS, Finset.dvd_prod_of_mem _ hqS⟩
  refine ⟨N, hN, m, (RingEquiv.refl (AddMonoidAlgebra ℚ ℕ)).symm
    (AddMonoidAlgebra.mapDomain (psiN N) (AddMonoidAlgebra.single (-m) (1 : ℚ) * z)), ?_⟩
  rw [levelX_apply]
  exact exists_lift hN m z hz

/-- Two elements can always be put at a **common** level. -/
theorem exists_level₂ (z w : AddMonoidAlgebra ℚ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ (m m' : ℚ) (a b : Polynomial ℚ),
      z = AddMonoidAlgebra.single m (1 : ℚ) * levelX N a ∧
      w = AddMonoidAlgebra.single m' (1 : ℚ) * levelX N b := by
  obtain ⟨N₁, hN₁, m, a, ha⟩ := exists_level z
  obtain ⟨N₂, hN₂, m', b, hb⟩ := exists_level w
  refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, m, m', Polynomial.expand ℚ N₂ a,
    Polynomial.expand ℚ N₁ b, ?_, ?_⟩
  · rw [levelX_expand hN₁ hN₂]; exact ha
  · rw [mul_comm N₁ N₂, levelX_expand hN₂ hN₁]; exact hb

/-! ### Krull dimension one -/

/-- If `y = x^m · levelX N a` then `levelX N a` lies in any ideal containing `y`. -/
theorem levelX_mem_of_eq {I : Ideal (AddMonoidAlgebra ℚ ℚ)} {N : ℕ} {m : ℚ} {a : Polynomial ℚ}
    {y : AddMonoidAlgebra ℚ ℚ} (hy : y = AddMonoidAlgebra.single m (1 : ℚ) * levelX N a)
    (hyI : y ∈ I) : levelX N a ∈ I := by
  have : AddMonoidAlgebra.single (-m) (1 : ℚ) * y ∈ I := I.mul_mem_left _ hyI
  rwa [hy, ← mul_assoc, AddMonoidAlgebra.single_mul_single, mul_one, neg_add_cancel,
    ← AddMonoidAlgebra.one_def, one_mul] at this

/-- **No strict inclusion of primes with a nonzero smaller one**: contracting to a common level
gives a strict inclusion of primes in `ℚ[X]`, which is one-dimensional. -/
theorem eq_bot_of_lt {P Q : Ideal (AddMonoidAlgebra ℚ ℚ)} [P.IsPrime] [Q.IsPrime]
    (hPQ : P < Q) : P = ⊥ := by
  by_contra hPbot
  obtain ⟨y, hyP, hy0⟩ : ∃ y ∈ P, y ≠ 0 := by
    by_contra h
    push Not at h
    exact hPbot (by simpa [Submodule.eq_bot_iff] using fun x hx => h x hx)
  obtain ⟨z, hzQ, hzP⟩ : ∃ z ∈ Q, z ∉ P := by
    by_contra h
    push Not at h
    exact absurd (le_antisymm hPQ.le h) hPQ.ne
  obtain ⟨N, hN, m, m', a, b, ha, hb⟩ := exists_level₂ y z
  have haP : a ∈ Ideal.comap (levelX N) P := levelX_mem_of_eq ha hyP
  have hbQ : b ∈ Ideal.comap (levelX N) Q := levelX_mem_of_eq hb hzQ
  have hbP : b ∉ Ideal.comap (levelX N) P := by
    intro hmem
    exact hzP (hb ▸ P.mul_mem_left _ hmem)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hy0 (by simp [ha])
  have hPle : Ideal.comap (levelX N) P ≤ Ideal.comap (levelX N) Q := Ideal.comap_mono hPQ.le
  have hcP : (Ideal.comap (levelX N) P).IsPrime := Ideal.comap_isPrime _ _
  have hcQ : (Ideal.comap (levelX N) Q).IsPrime := Ideal.comap_isPrime _ _
  have hcPbot : Ideal.comap (levelX N) P ≠ ⊥ := fun h => ha0 (by simpa [h] using haP)
  have hcPmax : (Ideal.comap (levelX N) P).IsMaximal :=
    Ideal.IsPrime.isMaximal_of_ne_bot hcP hcPbot
  have heq : Ideal.comap (levelX N) P = Ideal.comap (levelX N) Q :=
    hcPmax.eq_of_le hcQ.ne_top hPle
  exact hbP (by rw [heq]; exact hbQ)

theorem ratGroupAlgebra_krullDimLE_one : Ring.KrullDimLE 1 (AddMonoidAlgebra ℚ ℚ) := by
  rw [Ring.krullDimLE_one_iff_of_noZeroDivisors]
  intro I hI hIp
  by_contra hmax
  obtain ⟨𝔪, h𝔪, hI𝔪⟩ := I.exists_le_maximal hIp.ne_top
  have hne : I ≠ 𝔪 := fun h => hmax (h ▸ h𝔪)
  have hlt : I < 𝔪 := lt_of_le_of_ne hI𝔪 hne
  have := h𝔪.isPrime
  exact hI (eq_bot_of_lt hlt)

/-- `ℚ[ℚ]` is **not a field**: `x - 1` is a nonzero nonunit (units are monomials). -/
theorem ratGroupAlgebra_not_isField : ¬ IsField (AddMonoidAlgebra ℚ ℚ) := by
  intro hfield
  set u : AddMonoidAlgebra ℚ ℚ :=
    AddMonoidAlgebra.single (1 : ℚ) (1 : ℚ) - AddMonoidAlgebra.single (0 : ℚ) (1 : ℚ) with hu
  have hcoeff1 : u.coeff 1 = 1 := by simp [hu, AddMonoidAlgebra.coeff_single]
  have hcoeff0 : u.coeff 0 = -1 := by simp [hu, AddMonoidAlgebra.coeff_single]
  have hu0 : u ≠ 0 := fun h => by simp [h] at hcoeff1
  have hunit : IsUnit u := by
    obtain ⟨v, hv⟩ := hfield.mul_inv_cancel hu0
    exact IsUnit.of_mul_eq_one _ hv
  obtain ⟨g, c, hc, hgc⟩ := OrderedGroupAlgebra.exists_single_of_isUnit hunit
  have h1 : u.coeff 1 ≠ 0 := by rw [hcoeff1]; norm_num
  have h0 : u.coeff 0 ≠ 0 := by rw [hcoeff0]; norm_num
  rw [hgc, AddMonoidAlgebra.coeff_single] at h1 h0
  have e1 : g = 1 := by by_contra h; exact h1 (Finsupp.single_eq_of_ne (Ne.symm h))
  have e0 : g = 0 := by by_contra h; exact h0 (Finsupp.single_eq_of_ne (Ne.symm h))
  rw [e1] at e0
  norm_num at e0

/-- **`ringKrullDim (ℚ[ℚ]) = 1`.** -/
theorem ratGroupAlgebra_ringKrullDim_eq_one : ringKrullDim (AddMonoidAlgebra ℚ ℚ) = 1 := by
  apply eq_of_le_of_not_lt ?_ fun h' ↦ ratGroupAlgebra_not_isField ?_
  · rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
    exact ratGroupAlgebra_krullDimLE_one
  · have h'' : ringKrullDim (AddMonoidAlgebra ℚ ℚ) ≤ 0 := Order.le_of_lt_succ h'
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h''
    exact Ring.KrullDimLE.isField_of_isDomain


/-! ### Almost Dedekind: the localization at a maximal ideal is a DVR -/

/-- `X` never lies in the contraction of a proper ideal: `levelX N X = x^{1/N}` is a unit. -/
theorem X_notMem_comap {I : Ideal (AddMonoidAlgebra ℚ ℚ)} (hI : I ≠ ⊤) (N : ℕ) :
    Polynomial.X ∉ Ideal.comap (levelX N) I := fun h =>
  hI (Ideal.eq_top_of_isUnit_mem I h (isUnit_levelX_X N))

/-- A prime of `ℚ[X]` not dividing `X` is **separable with nonzero constant term** — the two
inputs `DartLean.separable_expand` needs.  Separability is where the *perfectness* of `ℚ`
(characteristic zero) enters. -/
theorem separable_of_prime_of_not_dvd_X {p : Polynomial ℚ} (hprime : Prime p)
    (hX : ¬ p ∣ Polynomial.X) : p.Separable ∧ p.coeff 0 ≠ 0 := by
  refine ⟨PerfectField.separable_of_irreducible hprime.irreducible, fun h0 => ?_⟩
  obtain ⟨c, hc⟩ := Polynomial.X_dvd_iff.mpr h0
  rcases hprime.irreducible.isUnit_or_isUnit hc with hu | hu
  · exact Polynomial.not_isUnit_X hu
  · obtain ⟨u, hu'⟩ := hu
    exact hX ⟨↑u⁻¹, by rw [hc, ← hu', mul_assoc, Units.mul_inv, mul_one]⟩

/-- There is a level whose contraction of a maximal ideal is already nonzero. -/
theorem exists_base_level {𝔪 : Ideal (AddMonoidAlgebra ℚ ℚ)} (h𝔪 : 𝔪.IsMaximal) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ Ideal.comap (levelX N₀) 𝔪 ≠ ⊥ := by
  have hnb : 𝔪 ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField h𝔪 ratGroupAlgebra_not_isField
  obtain ⟨y, hy𝔪, hy0⟩ : ∃ y ∈ 𝔪, y ≠ 0 := by
    by_contra h
    push Not at h
    exact hnb (by simpa [Submodule.eq_bot_iff] using fun x hx => h x hx)
  obtain ⟨N, hN, m, a, ha⟩ := exists_level y
  refine ⟨N, hN, fun hbot => ?_⟩
  have haI : a ∈ Ideal.comap (levelX N) 𝔪 := levelX_mem_of_eq ha hy𝔪
  have ha0 : a ≠ 0 := by rintro rfl; exact hy0 (by simp [ha])
  exact ha0 (by simpa [hbot] using haI)

/-- **The heart of almost-Dedekindness.**  With `p` generating the contraction of `𝔪` at a base
level `N₀`, every `y ∈ 𝔪` divides into `t = levelX N₀ p` after multiplying by something outside
`𝔪`; i.e. `𝔪·R_𝔪 = (t)`.

The mechanism: at a common higher level `M = N₀·N₁` the image `expand ℚ N₁ p` of `p` is
**squarefree** (`DartLean.separable_expand`), so its factor `q` generating the level-`M`
contraction occurs with multiplicity exactly one, and the cofactor `w` escapes `𝔪`. -/
theorem exists_mul_eq_of_mem {𝔪 : Ideal (AddMonoidAlgebra ℚ ℚ)} (h𝔪 : 𝔪.IsPrime)
    {N₀ : ℕ} (hN₀ : 0 < N₀) {p : Polynomial ℚ} (hp0 : p ≠ 0)
    (hspan : Ideal.span {p} = Ideal.comap (levelX N₀) 𝔪)
    (hsep : p.Separable) (hpc : p.coeff 0 ≠ 0)
    {y : AddMonoidAlgebra ℚ ℚ} (hy : y ∈ 𝔪) :
    ∃ s ∉ 𝔪, ∃ r, y * s = levelX N₀ p * r := by
  classical
  obtain ⟨N₁, hN₁, m, a, ha⟩ := exists_level y
  have hMpos : 0 < N₀ * N₁ := Nat.mul_pos hN₀ hN₁
  set M := N₀ * N₁ with hM
  set E := Polynomial.expand ℚ N₁ p with hE
  set A := Polynomial.expand ℚ N₀ a with hA
  have htE : levelX M E = levelX N₀ p := levelX_expand hN₀ hN₁ p
  have hAlev : levelX M A = levelX N₁ a := by
    rw [hM, mul_comm N₀ N₁]; exact levelX_expand hN₁ hN₀ a
  -- `E` is separable, hence squarefree: the multiplicity of the prime does not grow.
  have hEsep : E.Separable := separable_expand hsep hpc (by exact_mod_cast hN₁.ne')
  have hEsq : Squarefree E := hEsep.squarefree
  have hE0 : E ≠ 0 := (Polynomial.expand_ne_zero hN₁).mpr hp0
  -- the level-`M` contraction
  have hEmem : E ∈ Ideal.comap (levelX M) 𝔪 := by
    have hpmem : levelX N₀ p ∈ 𝔪 := by
      have : p ∈ Ideal.comap (levelX N₀) 𝔪 := hspan ▸ Ideal.mem_span_singleton_self p
      exact this
    change levelX M E ∈ 𝔪
    rw [htE]; exact hpmem
  have hAmem : A ∈ Ideal.comap (levelX M) 𝔪 := by
    change levelX M A ∈ 𝔪
    rw [hAlev]; exact levelX_mem_of_eq ha hy
  have h𝔮prime : (Ideal.comap (levelX M) 𝔪).IsPrime := Ideal.comap_isPrime _ _
  set q := Submodule.IsPrincipal.generator (Ideal.comap (levelX M) 𝔪) with hqdef
  have hqspan : Ideal.span {q} = Ideal.comap (levelX M) 𝔪 :=
    Ideal.span_singleton_generator _
  have hq0 : q ≠ 0 := by
    rintro hq
    rw [hq, Ideal.span_singleton_eq_bot.mpr rfl] at hqspan
    exact hE0 (by simpa [← hqspan] using hEmem)
  have hqprime : Prime q := (Ideal.span_singleton_prime hq0).mp (hqspan ▸ h𝔮prime)
  obtain ⟨w, hw⟩ : q ∣ E := Ideal.mem_span_singleton.mp (hqspan ▸ hEmem)
  obtain ⟨b, hb⟩ : q ∣ A := Ideal.mem_span_singleton.mp (hqspan ▸ hAmem)
  -- squarefreeness: `q` does not divide the cofactor `w`
  have hqw : ¬ q ∣ w := by
    rintro ⟨w', rfl⟩
    exact hqprime.not_isUnit (hEsq q ⟨w', by rw [hw]; ring⟩)
  have hwmem : levelX M w ∉ 𝔪 := by
    intro hmem
    exact hqw (Ideal.mem_span_singleton.mp (hqspan ▸ (hmem : w ∈ Ideal.comap (levelX M) 𝔪)))
  refine ⟨levelX M w, hwmem, AddMonoidAlgebra.single m (1 : ℚ) * levelX M b, ?_⟩
  have hy' : y = AddMonoidAlgebra.single m (1 : ℚ) * (levelX M q * levelX M b) := by
    rw [ha, ← hAlev, hb, map_mul]
  have ht' : levelX N₀ p = levelX M q * levelX M w := by rw [← htE, hw, map_mul]
  rw [hy', ht']; ring

open IsLocalRing in
/-- **`ℚ[ℚ]` is almost Dedekind**: every localization at a maximal ideal is a discrete valuation
ring. -/
theorem isDiscreteValuationRing_atPrime (𝔪 : Ideal (AddMonoidAlgebra ℚ ℚ)) (h𝔪 : 𝔪.IsMaximal) :
    letI := h𝔪.isPrime
    letI : IsDomain (Localization.AtPrime 𝔪) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _ 𝔪.primeCompl_le_nonZeroDivisors
    IsDiscreteValuationRing (Localization.AtPrime 𝔪) := by
  classical
  let _ := h𝔪.isPrime
  let _ : IsDomain (Localization.AtPrime 𝔪) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ 𝔪.primeCompl_le_nonZeroDivisors
  have : IsBezout (AddMonoidAlgebra ℚ ℚ) := isBezout_ratGroupAlgebra
  have : IsBezout (Localization.AtPrime 𝔪) := IsBezout.of_localization 𝔪.primeCompl
  -- dimension one passes to the localization
  have hdimV : ringKrullDim (Localization.AtPrime 𝔪) ≤ 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔪 (Localization.AtPrime 𝔪)]
    calc ((𝔪.height : ℕ∞) : WithBot ℕ∞)
        ≤ ringKrullDim (AddMonoidAlgebra ℚ ℚ) :=
          Ideal.height_le_ringKrullDim_of_ne_top h𝔪.ne_top
      _ = 1 := ratGroupAlgebra_ringKrullDim_eq_one
  have : Ring.KrullDimLE 1 (Localization.AtPrime 𝔪) :=
    Ring.krullDimLE_iff.mpr (by simpa using hdimV)
  -- the base level and its generator
  obtain ⟨N₀, hN₀, hbot⟩ := exists_base_level h𝔪
  set p := Submodule.IsPrincipal.generator (Ideal.comap (levelX N₀) 𝔪) with hpdef
  have hspan : Ideal.span {p} = Ideal.comap (levelX N₀) 𝔪 := Ideal.span_singleton_generator _
  have hp0 : p ≠ 0 := by
    rintro hp
    rw [hp, Ideal.span_singleton_eq_bot.mpr rfl] at hspan
    exact hbot hspan.symm
  have hprime : Prime p :=
    (Ideal.span_singleton_prime hp0).mp (hspan ▸ Ideal.comap_isPrime (levelX N₀) 𝔪)
  have hXnd : ¬ p ∣ Polynomial.X := fun hd =>
    X_notMem_comap h𝔪.ne_top N₀ (hspan ▸ Ideal.mem_span_singleton.mpr hd)
  obtain ⟨hsep, hpc⟩ := separable_of_prime_of_not_dvd_X hprime hXnd
  set t := levelX N₀ p with htdef
  have hpmem : p ∈ Ideal.comap (levelX N₀) 𝔪 := by
    rw [← hspan]; exact Ideal.mem_span_singleton_self p
  have ht𝔪 : t ∈ 𝔪 := hpmem
  have ht0 : t ≠ 0 := fun h => hp0 (levelX_injective hN₀ (by rw [htdef] at h; simpa using h))
  -- transport to the localization
  set T := algebraMap (AddMonoidAlgebra ℚ ℚ) (Localization.AtPrime 𝔪) t with hTdef
  have hinj : Function.Injective
      (algebraMap (AddMonoidAlgebra ℚ ℚ) (Localization.AtPrime 𝔪)) :=
    IsLocalization.injective _ 𝔪.primeCompl_le_nonZeroDivisors
  have hT0 : T ≠ 0 := by
    intro h
    refine ht0 (hinj ?_)
    rw [map_zero, ← hTdef]
    exact h
  have hTmem : T ∈ maximalIdeal (Localization.AtPrime 𝔪) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔪 t).mpr ht𝔪
  have hmaxeq : maximalIdeal (Localization.AtPrime 𝔪) = Ideal.span {T} := by
    refine le_antisymm (fun z hz => ?_)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hTmem))
    obtain ⟨⟨y, s⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (S := Localization.AtPrime 𝔪) 𝔪.primeCompl z
    have hy𝔪 : y ∈ 𝔪 := (IsLocalization.AtPrime.mk'_mem_maximal_iff _ 𝔪 y s).mp hz
    obtain ⟨u, hu𝔪, r, hkey⟩ := exists_mul_eq_of_mem h𝔪.isPrime hN₀ hp0 hspan hsep hpc hy𝔪
    have hunit : IsUnit (algebraMap (AddMonoidAlgebra ℚ ℚ) (Localization.AtPrime 𝔪) u) :=
      IsLocalization.map_units (Localization.AtPrime 𝔪) (⟨u, hu𝔪⟩ : 𝔪.primeCompl)
    obtain ⟨v, hv⟩ := hunit.exists_right_inv
    have hmapped : algebraMap (AddMonoidAlgebra ℚ ℚ) (Localization.AtPrime 𝔪) y *
        algebraMap (AddMonoidAlgebra ℚ ℚ) (Localization.AtPrime 𝔪) u =
        T * algebraMap (AddMonoidAlgebra ℚ ℚ) (Localization.AtPrime 𝔪) r := by
      rw [hTdef, ← map_mul, ← map_mul, hkey]
    have hydvd : T ∣ algebraMap (AddMonoidAlgebra ℚ ℚ) (Localization.AtPrime 𝔪) y := by
      refine ⟨algebraMap (AddMonoidAlgebra ℚ ℚ) (Localization.AtPrime 𝔪) r * v, ?_⟩
      calc algebraMap (AddMonoidAlgebra ℚ ℚ) (Localization.AtPrime 𝔪) y
          = algebraMap (AddMonoidAlgebra ℚ ℚ) (Localization.AtPrime 𝔪) y *
              (algebraMap (AddMonoidAlgebra ℚ ℚ) (Localization.AtPrime 𝔪) u * v) := by
            rw [hv, mul_one]
        _ = (algebraMap (AddMonoidAlgebra ℚ ℚ) (Localization.AtPrime 𝔪) y *
              algebraMap (AddMonoidAlgebra ℚ ℚ) (Localization.AtPrime 𝔪) u) * v := by ring
        _ = (T * algebraMap (AddMonoidAlgebra ℚ ℚ) (Localization.AtPrime 𝔪) r) * v := by
            rw [hmapped]
        _ = T * (algebraMap (AddMonoidAlgebra ℚ ℚ) (Localization.AtPrime 𝔪) r * v) := by ring
    change IsLocalization.mk' (Localization.AtPrime 𝔪) y s ∈ Ideal.span {T}
    rw [IsLocalization.mk'_eq_mul_mk'_one, Ideal.mem_span_singleton]
    exact hydvd.mul_right _
  exact isDiscreteValuationRing_of_span_maximalIdeal hT0 hmaxeq
    (fun z hz => krullIntersection_of_valuationRing hT0 hmaxeq z hz)

end R_117

end DartLean
