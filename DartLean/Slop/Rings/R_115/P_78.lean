module

public import DartLean.RingProperties.P_78.Def
public import DartLean.Slop.Rings.R_115.Def
public import DartLean.Slop.Rings.R_115.SkewInversePolyInjective
public import DartLean.Slop.Idealization.TrivSqZeroExtInjective
public import DartLean.Slop.Idealization.TrivSqZeroExtSelfInjective

@[expose] public section

namespace DartLean

/-! # `RING_000115` is pseudo-Frobenius on the **left** but not on the right (`PROP_000078`)

This is the whole point of Dischinger–Müller's example, and of DaRT's name for the ring.  Both
cells are `input` in DaRT, cited to `CITE_000335` = F. Dischinger and W. Müller, *Left PF is not
right PF*, Communications in Algebra **14** (1986), no. 7, 1223–1227, DOI
`10.1080/00927878608823362`.

`P_78.left R` unfolds to `Module.Injective R R ∧ P_103.left R` — left self-injective and left
finitely cogenerated — and `P_78.right R` is the same statement for `Rᵐᵒᵖ`.  DaRT's side code `2`
↦ `.left` and `3` ↦ `.right`, unmirrored.

⚠ **Naming.** The paper's `R` is DaRT's `S` (the twisted power series ring) and the paper's `S` is
DaRT's `R` (the trivial extension).  DaRT's names are used below, as in `Def.lean`.

## The right-hand cell (closed)

`R = S ⋉ E` and the composite is

* `DartLean.TrivSqZeroExt.injective_op_of_injective_trivSqZeroExt_op` — C. Faith,
  *Self-injective rings*, Proc. Amer. Math. Soc. **77** (1979), 157–164, Lemma 1 / (2.2):
  a right self-injective trivial extension `(B, E)` forces `E_B` to be injective;
* `DartLean.SkewInversePoly.not_injective_op` — Dischinger–Müller (9), p. 1226: `E_S` is *not*
  injective, because `α` is not surjective.

Non-surjectivity of `α` is `Y ∉ α(K) = L((Yⁿ))` (`R_115.Y_notMem_range_alpha`), which is where
DaRT's dropped hypothesis `1 < n` is spent (`docs/definition_deviations.md`, row `R_115`): at
`n = 1` the map `α` is the identity, `E_S` *is* injective and the ring is commutative.

## The left-hand cell (closed)

`P_78.left R` is left self-injective and left finitely cogenerated.

* Self-injectivity is C. Faith's Lemma 1 / (2.2) in its left-handed *sufficiency* form
  (`DartLean/Slop/Idealization/TrivSqZeroExtSelfInjective.lean`, proved directly by Baer's criterion): `ₛE`
  injective, every left `S`-endomorphism of `E` a right multiplication, and `E_S` faithful.  The
  three inputs are `DartLean/Slop/Rings/R_115/SkewInversePolyInjective.lean` — Dischinger–Müller (8) (Baer
  over `S`, whose nonzero left ideals are the `S Xᵐ`) and (10) (`S ≅ End(ₛE)`).  (10) is where
  `[K : α(K)] < ∞` is spent: the paper's `nʰ`-dimension count becomes "an injective
  `αʰ(K)`-linear map `K → Hom_{αʰ(K)}(K, αʰ(K))` is onto", with `K = L((Y))` spanned over
  `αʰ(K) = L((Y^{nʰ}))` by `1, Y, …, Y^{nʰ-1}` (`R_115.P78.finiteDimensional_alpha_pow`).
* Finite cogeneration: every nonzero left ideal contains `(0, X⁰)` (Dischinger–Müller (7): the left
  socle `0 ⋉ X⁰K` is simple and essential), so no family of nonzero left ideals meets in `0`. -/

namespace R_115

/-- Dischinger–Müller's `β = α⁻¹π` fixes `1`. -/
theorem beta_one (prm : Param.{u}) : (beta prm) 1 = 1 :=
  AlphaSection.ofInjective_one (alpha_injective prm)

/-- **`α` is not surjective**: `Y` is not in `α(K) = L((Yⁿ))`, because every coefficient of an
`α`-image sits in degree divisible by `n`, and `1` is not — this needs `2 ≤ n`, DaRT's dropped
hypothesis (`docs/definition_deviations.md`, row `R_115`). -/
theorem coeff_one_alpha (prm : Param.{u}) (z : Coeffs prm) : (alpha prm z).coeff 1 = 0 := by
  rw [alpha, HahnSeries.embDomainRingHom_apply]
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨j, hj⟩
  have hj' : (prm.n : ℤ) * j = 1 := hj
  have hunit : IsUnit ((prm.n : ℤ)) := IsUnit.of_mul_eq_one j hj'
  have hn : (2 : ℤ) ≤ (prm.n : ℤ) := by exact_mod_cast prm.two_le
  rcases Int.isUnit_iff.mp hunit with h | h <;> omega

theorem Y_notMem_range_alpha (prm : Param.{u}) :
    (HahnSeries.single (1 : ℤ) (1 : prm.L)) ∉ Set.range (alpha prm) := by
  rintro ⟨z, hz⟩
  have hc := congrArg (fun x : Coeffs prm => x.coeff 1) hz
  rw [coeff_one_alpha] at hc
  simp at hc

/-- **Dischinger–Müller (9)** for `RING_000115`: `E_S` is not injective. -/
theorem not_injective_cogen_op (prm : Param.{u}) :
    ¬ Module.Injective (Series prm)ᵐᵒᵖ (Cogen prm) := by
  obtain ⟨u, hu, hbu⟩ :=
    AlphaSection.exists_ne_zero_map_eq_zero (beta_one prm) (Y_notMem_range_alpha prm)
  exact SkewInversePoly.not_injective_op (alpha_injective prm) (beta_one prm) hu hbu

end R_115

/-! ### The left-hand cell: `[K : αʰ(K)] < ∞` and the essential simple socle -/

namespace R_115.P78

open LeftSkewPowerSeries SkewInversePoly _root_.TrivSqZeroExt

variable (prm : R_115.Param.{u})

/-- `α(K)`-coefficients: `α(x)` has `x_j` in degree `n j`. -/
theorem alpha_coeff_mul (x : R_115.Coeffs prm) (j : ℤ) :
    (R_115.alpha prm x).coeff ((prm.n : ℤ) * j) = x.coeff j := by
  rw [R_115.alpha, HahnSeries.embDomainRingHom_apply]
  exact HahnSeries.embDomain_coeff (a := j)

theorem alpha_coeff_of_not_dvd (x : R_115.Coeffs prm) {k : ℤ} (hk : ¬ (prm.n : ℤ) ∣ k) :
    (R_115.alpha prm x).coeff k = 0 := by
  rw [R_115.alpha, HahnSeries.embDomainRingHom_apply]
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨j, hj⟩
  exact hk ⟨j, hj.symm⟩

/-- `αʰ(x)` has `x_j` in degree `nʰ j`. -/
theorem alpha_pow_coeff_mul (h : ℕ) (x : R_115.Coeffs prm) (j : ℤ) :
    ((R_115.alpha prm ^ h) x).coeff (((prm.n ^ h : ℕ) : ℤ) * j) = x.coeff j := by
  induction h generalizing j with
  | zero => simp
  | succ h ih =>
    rw [pow_succ']
    change (R_115.alpha prm ((R_115.alpha prm ^ h) x)).coeff _ = _
    rw [show (((prm.n ^ (h + 1) : ℕ) : ℤ) * j) = (prm.n : ℤ) * (((prm.n ^ h : ℕ) : ℤ) * j) by
        push_cast; ring, alpha_coeff_mul, ih]

theorem alpha_pow_coeff_of_not_dvd (h : ℕ) (x : R_115.Coeffs prm) {k : ℤ}
    (hk : ¬ ((prm.n ^ h : ℕ) : ℤ) ∣ k) : ((R_115.alpha prm ^ h) x).coeff k = 0 := by
  induction h generalizing k with
  | zero => exact absurd (by simp) hk
  | succ h ih =>
    rw [pow_succ']
    change (R_115.alpha prm ((R_115.alpha prm ^ h) x)).coeff _ = _
    by_cases hn : (prm.n : ℤ) ∣ k
    · obtain ⟨k', rfl⟩ := hn
      rw [alpha_coeff_mul]
      refine ih fun hd => hk ?_
      have : ((prm.n ^ (h + 1) : ℕ) : ℤ) = (prm.n : ℤ) * ((prm.n ^ h : ℕ) : ℤ) := by
        push_cast; ring
      rw [this]
      exact mul_dvd_mul_left _ hd
    · exact alpha_coeff_of_not_dvd prm _ hn

/-- The `r`-th slice `∑ⱼ x_{Nj + r} Yʲ` of a Laurent series. -/
noncomputable def slice (h : ℕ) (r : ℕ) (x : R_115.Coeffs prm) : R_115.Coeffs prm :=
  HahnSeries.ofSuppBddBelow (fun j : ℤ => x.coeff (((prm.n ^ h : ℕ) : ℤ) * j + r)) <| by
    refine ⟨min 0 (x.order - r), fun j hj => ?_⟩
    by_contra hlt
    rw [not_le, lt_min_iff] at hlt
    apply hj
    refine HahnSeries.coeff_eq_zero_of_lt_order ?_
    have hN : (1 : ℤ) ≤ ((prm.n ^ h : ℕ) : ℤ) := by
      have : 0 < prm.n ^ h := Nat.pow_pos (R_115.n_pos prm)
      exact_mod_cast this
    have : ((prm.n ^ h : ℕ) : ℤ) * j ≤ j := by nlinarith
    omega

theorem coeff_slice (h r : ℕ) (x : R_115.Coeffs prm) (j : ℤ) :
    (slice prm h r x).coeff j = x.coeff (((prm.n ^ h : ℕ) : ℤ) * j + r) := by
  rw [slice, HahnSeries.coeff_ofSuppBddBelow]

/-- `x = ∑_{r < nʰ} Yʳ αʰ(xᵣ)`. -/
theorem eq_sum_slice (h : ℕ) (x : R_115.Coeffs prm) :
    x = ∑ r ∈ Finset.range (prm.n ^ h), HahnSeries.single (r : ℤ) (1 : prm.L) *
      (R_115.alpha prm ^ h) (slice prm h r x) := by
  set N := prm.n ^ h with hNdef
  have hNpos : (0 : ℤ) < (N : ℤ) := by
    have := R_115.n_pos prm
    positivity
  ext k
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_single_mul, one_mul]
  set r0 : ℕ := (k % (N : ℤ)).toNat with hr0
  have hr0nn : (0 : ℤ) ≤ k % (N : ℤ) := Int.emod_nonneg _ hNpos.ne'
  have hr0lt : k % (N : ℤ) < N := Int.emod_lt_of_pos _ hNpos
  have hr0' : ((r0 : ℕ) : ℤ) = k % (N : ℤ) := by rw [hr0, Int.toNat_of_nonneg hr0nn]
  rw [Finset.sum_eq_single r0]
  · have hk : k - (r0 : ℤ) = (N : ℤ) * (k / (N : ℤ)) := by
      rw [hr0']; have := Int.emod_def k (N : ℤ); linarith
    rw [hk, alpha_pow_coeff_mul, coeff_slice, ← hk]
    ring_nf
  · intro r hr hne
    rw [Finset.mem_range] at hr
    refine alpha_pow_coeff_of_not_dvd prm h _ fun hd => hne ?_
    have h1 : k % (N : ℤ) = (r : ℤ) % (N : ℤ) := ((Int.modEq_iff_dvd.2 hd).eq).symm
    have h2 : (r : ℤ) % (N : ℤ) = r := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)
    have : ((r0 : ℕ) : ℤ) = r := by rw [hr0', h1, h2]
    exact_mod_cast this.symm
  · intro hmem
    exact absurd (Finset.mem_range.2 (by omega)) hmem

/-- **`[K : αʰ(K)] = nʰ < ∞`**, in the form needed: `K = L((Y))` is spanned over `αʰ(K) = L((Y^{nʰ}))`
by `1, Y, …, Y^{nʰ-1}`. -/
theorem finiteDimensional_alpha_pow (h : ℕ) :
    FiniteDimensional (R_115.alpha prm ^ h).fieldRange (R_115.Coeffs prm) := by
  classical
  refine ⟨⟨(Finset.range (prm.n ^ h)).image (fun r : ℕ => HahnSeries.single (r : ℤ) (1 : prm.L)),
    ?_⟩⟩
  refine eq_top_iff.2 fun x _ => ?_
  rw [eq_sum_slice prm h x]
  refine Submodule.sum_mem _ fun r hr => ?_
  have hmem : HahnSeries.single (r : ℤ) (1 : prm.L) ∈
      ((Finset.range (prm.n ^ h)).image
        (fun r : ℕ => HahnSeries.single (r : ℤ) (1 : prm.L)) : Set (R_115.Coeffs prm)) := by
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨r, hr, rfl⟩
  have := Submodule.smul_mem _
    (⟨(R_115.alpha prm ^ h) (slice prm h r x), RingHom.mem_fieldRange_self _ _⟩ :
      (R_115.alpha prm ^ h).fieldRange) (Submodule.subset_span hmem)
  rw [Algebra.smul_def] at this
  rw [mul_comm]
  exact this

/-- Every nonzero left ideal of `R_115` contains `(0, X⁰)`: the left socle `0 ⋉ X⁰K` is simple and
essential (Dischinger–Müller (7), p. 1225). -/
theorem inr_single_mem (I : Ideal (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)))
    (hI : I ≠ ⊥) :
    (inr (single 0 1) : TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)) ∈ I := by
  classical
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  by_cases hs : x.fst = 0
  · -- `x = (0, e)`: multiply by `C(e_h)⁻¹ Xʰ` for the top index `h` of `e`.
    set e := x.snd with he
    have he0 : e ≠ 0 := fun h => hx0 (TrivSqZeroExt.ext hs h)
    have hP : ∃ h, ∀ j, h < j → e.coeff j = 0 := ⟨e.bound, fun j hj => coeff_eq_zero_of_bound_lt hj⟩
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
    have hmono : (monomial h0 (1 : R_115.Coeffs prm) : R_115.Series prm) • e
        = single 0 (e.coeff h0) := by
      refine SkewInversePoly.ext fun j => ?_
      rw [coeff_monomial_one_smul, coeff_single]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · have h0j : (0 : ℕ) ≠ j := by omega
        simp only [h0j, ↓reduceIte]
        exact htop _ (by omega)
    have hmem := I.mul_mem_left
      (inl (C (e.coeff h0)⁻¹ * monomial h0 1) : TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))
      hxI
    convert hmem using 1
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [hs]
    · rw [snd_inr, snd_mul, snd_inl, fst_inl, smul_zero, add_zero, ← he, mul_smul, hmono, C_smul_single,
        Function.iterate_zero, id, inv_mul_cancel₀ hne]
  · -- `x = (s, e)` with `s ≠ 0`: multiply by `(0, X⁻ᵈ s_d⁻¹)` for the order `d` of `s`.
    have hP : ∃ d, x.fst.coeff d ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hs (LeftSkewPowerSeries.ext fun d => by simpa using hcon d)
    set d := Nat.find hP
    have hd : x.fst.coeff d ≠ 0 := Nat.find_spec hP
    have hlow : ∀ j < d, x.fst.coeff j = 0 := fun j hj => by
      by_contra hne
      exact Nat.find_min hP hj hne
    have hmem := I.mul_mem_left
      (inr (single d (x.fst.coeff d)⁻¹) : TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)) hxI
    convert hmem using 1
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · rw [snd_inr, snd_mul, snd_inr, fst_inr, zero_smul, zero_add, op_smul_def]
      refine SkewInversePoly.ext fun m => ?_
      rw [coeff_rightAct_single, coeff_single]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [inv_mul_cancel₀ hd, Function.iterate_fixed (R_115.beta_one prm)]
      · have h0m : (0 : ℕ) ≠ m := by omega
        simp only [h0m, ↓reduceIte]
        split_ifs with hmd
        · rw [hlow (d - m) (by omega), mul_zero, AlphaSection.iterate_map_zero]
        · rfl

theorem inr_single_ne_zero :
    (inr (single 0 1) : TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)) ≠ 0 := by
  intro h
  have := congrArg (fun y : TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm) => y.snd.coeff 0) h
  simp at this

end R_115.P78

/-- **`RING_000115` is left pseudo-Frobenius** (`PROP_000078`, `has_on_left = true`,
`origin = input`, `CITE_000335`).

* **Left self-injective** (`P_80.left`): C. Faith, *Self-injective rings*, Proc. Amer. Math. Soc.
  **77** (1979), 157–164, Lemma 1 / (2.2), left-handed sufficiency
  (`TrivSqZeroExt.injective_self_of_injective_of_end`), fed with Dischinger–Müller's (8) `ₛE`
  injective (`SkewInversePoly.injective_left`), (10) `S = End(ₛE)`
  (`SkewInversePoly.exists_eq_op_smul`, which spends `[K : αʰ(K)] = nʰ < ∞`,
  `R_115.P78.finiteDimensional_alpha_pow`) and faithfulness of `E_S`.
* **Left finitely cogenerated** (`P_103.left`): every nonzero left ideal contains `(0, X⁰)`
  (Dischinger–Müller (7)), so an intersection of nonzero left ideals is never `0`. -/
@[dart_ring_property]
theorem P_78_left_R_115 (prm : R_115.Param.{u}) : P_78.left (R_115 prm) := by
  refine ⟨?_, ?_⟩
  · exact TrivSqZeroExt.injective_self_of_injective_of_end
      (SkewInversePoly.injective_left (R_115.alpha_injective prm))
      (SkewInversePoly.exists_eq_op_smul (R_115.beta_one prm)
        (R_115.P78.finiteDimensional_alpha_pow prm))
      (SkewInversePoly.eq_zero_of_forall_op_smul_eq_zero (R_115.beta_one prm))
  · change ∀ (ι : Type u) (N : ι → Ideal (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))),
      (⨅ i, N i) = ⊥ → ∃ s : Finset ι, (⨅ i ∈ s, N i) = ⊥
    intro ι N hN
    by_contra hcon
    push Not at hcon
    have hmem : ∀ i, (TrivSqZeroExt.inr (SkewInversePoly.single 0 1) :
        TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)) ∈ N i := fun i =>
      R_115.P78.inr_single_mem prm (N i) fun hi => hcon {i} (by simpa using hi)
    have : (TrivSqZeroExt.inr (SkewInversePoly.single 0 1) :
        TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)) ∈ (⨅ i, N i) :=
      Submodule.mem_iInf _ |>.2 hmem
    rw [hN, Submodule.mem_bot] at this
    exact R_115.P78.inr_single_ne_zero prm this

/-- **`RING_000115` is not right pseudo-Frobenius** (`PROP_000078`, `has_on_right = false`,
`origin = input`, `CITE_000335`).

Right pseudo-Frobenius entails right self-injectivity, and Faith's Lemma 1 / (2.2) turns that into
injectivity of `E_S` (`TrivSqZeroExt.injective_op_of_injective_trivSqZeroExt_op`).  But `E_S` is
not injective (`R_115.not_injective_cogen_op`, Dischinger–Müller (9), p. 1226): `α` is not
surjective, so the free right ideal `⊕_{i≥1} αⁱ⁻¹(u)Xⁱ S` carries a map to `E` that no single
element of `E` can realise. -/
@[dart_ring_property]
theorem not_P_78_right_R_115 (prm : R_115.Param.{u}) : ¬ P_78.right (R_115 prm) := by
  rintro ⟨hinj, -⟩
  exact R_115.not_injective_cogen_op prm
    (TrivSqZeroExt.injective_op_of_injective_trivSqZeroExt_op hinj)

end DartLean
