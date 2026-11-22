module

public import DartLean.Slop.Rings.R_124.ArtinSchreierDescent
public import DartLean.Slop.Rings.R_124.P_126
public import DartLean.Slop.Rings.R_124.Properties
public import DartLean.Slop.RingProperties.P_138.Def
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

namespace DartLean

open AddMonoidAlgebra Polynomial

/-! # `RING_000124` (Cohn's `F₂[Γ]`) is not N-2 (`PROP_000138`)

Let `K = Frac R`,
`c = X^{(-1,0)} = X^{(1,1)} / X^{(2,1)}` and `L = K(α)`, `α² + α = c`.

* **No `x ∈ K` has `x² + x + c ∈ R`** (`R_124.no_AS`).  Writing `x = p/q`, apply the weight map
  `X^{(a,b)} ↦ t^{a + l b}` (`l` a positive integer making it injective on the support of `q`):
  this gives `B² = t (A² + AB + CB²)` in `F₂[t^ℚ]`, `B ≠ 0`, `C` with nonnegative exponents, which
  is impossible by the Artin–Schreier descent `R_124.no_solution_rat`.  (This replaces the
  source's Hahn-field valuation.)  In particular `T² + T + c` is irreducible and `L` is a field.
* For `z` integral over `R`, `z + σz ∈ R` (`σ : α ↦ α + 1`, `R` integrally closed), so
  `I' = {z + σz : z ∈ S}` (`S` the integral closure) is an ideal of `R`; if `S` were finite over
  `R`, `I'` would be finitely generated.
* `X^s ∈ I'` for every `s ≠ 0`: `X^s (α + Σ_{j ≤ k} X^{(-2^{-j},0)})` is integral (a root of
  `T² + X^s T + X^{(2s₁ - 2^{-k}, 2s₂)}` for `k` large), with `z + σz = X^s`.
* `1 ∉ I'`: if `z + σz = 1` then `z = a + α` with `a ∈ K` and the norm `zσz = a² + a + c` would
  lie in `R`.
* So `I'` is a proper ideal containing every nonconstant monomial, hence all its exponents have
  positive first coordinate, and a finitely generated such ideal misses `X^{(c₀/2, 1)}` for the
  least first coordinate `c₀` of its generators. -/

namespace R_124

open R_124.Core

/-- `K = Frac R`. -/
abbrev K124 := FractionRing R_124


/-- `m₂ = X^{(2,1)}`. -/
noncomputable def m2 : R_124 := mono (pt 2 1 two_pos one_pos)

theorem algebraMap_injective : Function.Injective (algebraMap R_124 K124) :=
  IsFractionRing.injective _ _

theorem algebraMap_mono_ne_zero (s : CohnMonoid) : algebraMap R_124 K124 (mono s) ≠ 0 :=
  (map_ne_zero_iff _ algebraMap_injective).mpr (mono_ne_zero s)

/-- `c = X^{(-1,0)}`. -/
noncomputable def cc : K124 := algebraMap R_124 K124 u124 / algebraMap R_124 K124 m2

theorem two_eq_zero_K : (2 : K124) = 0 := by
  rw [← map_ofNat (algebraMap R_124 K124) 2, R_124.Core.two_eq_zero, map_zero]

theorem two_eq_zero_LQ : (2 : R_124.LQ) = 0 := by
  change ((2 : ℕ) : R_124.LQ) = 0
  rw [AddMonoidAlgebra.natCast_def, show ((2 : ℕ) : ZMod 2) = 0 from rfl, single_zero]

theorem phiW_support_nonneg {l : ℚ} (hl : 0 ≤ l) (r : R_124) :
    ∀ q ∈ (phiW l r).coeff.support, 0 ≤ q := by
  classical
  intro q hq
  change q ∈ (Finsupp.mapDomain (wt l) (r : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff).support
    at hq
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hq)
  rw [wt_apply]
  have := fst_nonneg s
  have := snd_nonneg s
  positivity

/-- **No `x ∈ K` has `x² + x + c ∈ R`.** -/
theorem no_AS (x : K124) (r : R_124) : x ^ 2 + x + cc ≠ algebraMap R_124 K124 r := by
  classical
  intro h
  obtain ⟨⟨p, q⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R_124) x
  have hq0 : (q : R_124) ≠ 0 := nonZeroDivisors.ne_zero q.property
  change IsLocalization.mk' K124 p q ^ 2 + IsLocalization.mk' K124 p q + cc = _ at h
  rw [IsFractionRing.mk'_eq_div] at h
  have hqK : algebraMap R_124 K124 q ≠ 0 := (map_ne_zero_iff _ algebraMap_injective).mpr hq0
  have hm2 : algebraMap R_124 K124 m2 ≠ 0 := algebraMap_mono_ne_zero _
  have hR : p ^ 2 * m2 + p * q * m2 + q ^ 2 * u124 = r * q ^ 2 * m2 := by
    apply algebraMap_injective
    simp only [map_add, map_mul, map_pow]
    rw [cc] at h
    field_simp at h
    linear_combination h
  obtain ⟨n, hinj⟩ :=
    exists_injOn_wt ((q : R_124) : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff.support
  set l : ℚ := (n : ℚ) + 1 with hl
  have hl0 : 0 ≤ l := by positivity
  have hBq : phiW l q ≠ 0 := by
    intro h0
    have hsupp : ((q : R_124) : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h00
      exact hq0 (AddMonoidAlgebra.coeff_injective (by simp [h00]))
    obtain ⟨s, hs⟩ := hsupp
    have hc := coeff_phiW_of_injOn l q hinj s hs
    rw [h0] at hc
    exact (Finsupp.mem_support_iff.mp hs) (by simpa using hc.symm)
  have hφ1 : phiW l u124 = single (1 + l) 1 := by
    rw [u124, phiW_mono, wt_apply]; congr 1; simp
  have hφ2 : phiW l m2 = single 1 1 * single (1 + l) 1 := by
    rw [m2, phiW_mono, wt_apply, single_mul_single, one_mul]; congr 1; simp; ring
  have hE := congrArg (phiW l) hR
  simp only [map_add, map_mul, map_pow, hφ1, hφ2] at hE
  refine R_124.no_solution_rat (phiW l p) (phiW l q) (phiW l r) hBq
    (phiW_support_nonneg hl0 r) ?_
  have hu : (single (1 + l) (1 : ZMod 2) : R_124.LQ) ≠ 0 := single_ne_zero.mpr one_ne_zero
  apply mul_right_cancel₀ hu
  linear_combination hE - (phiW l p ^ 2 * (single 1 1 * single (1 + l) 1) +
    phiW l p * phiW l q * (single 1 1 * single (1 + l) 1)) * two_eq_zero_LQ

/-! ### The Artin–Schreier extension `L = K(α)`, `α² + α = c` -/

/-- `T² + T + c`. -/
noncomputable def fAS : K124[X] := X ^ 2 + X + C cc

theorem fAS_natDegree : fAS.natDegree = 2 := by unfold fAS; compute_degree!

theorem fAS_monic : fAS.Monic := by unfold fAS; monicity!

theorem fAS_irreducible : Irreducible fAS := by
  rw [fAS_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [fAS_natDegree])
    (by rw [fAS_natDegree]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  have := (mem_roots fAS_monic.ne_zero).mp hx
  apply no_AS x 0
  simpa [fAS] using this

instance : Fact (Irreducible fAS) := ⟨fAS_irreducible⟩

/-- `L = K(α)`. -/
abbrev L124 := AdjoinRoot fAS

/-- `α`. -/
noncomputable abbrev α : L124 := AdjoinRoot.root fAS

theorem two_eq_zero_L : (2 : L124) = 0 := by
  rw [← map_ofNat (algebraMap K124 L124) 2, two_eq_zero_K, map_zero]

theorem α_eq : α ^ 2 + α + algebraMap K124 L124 cc = 0 := by
  have h : aeval α (X ^ 2 + X + C cc : K124[X]) = 0 := by
    rw [show (X ^ 2 + X + C cc : K124[X]) = fAS from rfl, AdjoinRoot.aeval_eq,
      AdjoinRoot.mk_self]
  simpa only [map_add, map_pow, aeval_X, aeval_C] using h

/-- The conjugation `σ : α ↦ α + 1`. -/
noncomputable def σ : L124 →ₐ[K124] L124 :=
  AdjoinRoot.liftAlgHom fAS (Algebra.ofId K124 L124) (α + 1) (by
    simp only [fAS, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_C]
    have hc : ((Algebra.ofId K124 L124 : K124 →ₐ[K124] L124) : K124 →+* L124) cc =
        algebraMap K124 L124 cc := rfl
    rw [hc]
    linear_combination α_eq + (α + 1) * two_eq_zero_L)

theorem σ_α : σ α = α + 1 := AdjoinRoot.liftAlgHom_root _ _ _ _

theorem coords (z : L124) : ∃ a b : K124, z = algebraMap K124 L124 a + algebraMap K124 L124 b * α := by
  induction z using AdjoinRoot.induction_on with
  | ih p =>
  set p' := p %ₘ fAS
  have hdeg : p'.natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt p fAS_monic (by
      intro h; have := congrArg natDegree h; rw [fAS_natDegree, natDegree_one] at this
      exact absurd this (by norm_num))
    rw [fAS_natDegree] at this
    change (p %ₘ fAS).natDegree ≤ 1
    omega
  have hp : AdjoinRoot.mk fAS p = AdjoinRoot.mk fAS p' := by
    rw [AdjoinRoot.mk_eq_mk]
    refine ⟨p /ₘ fAS, ?_⟩
    have := modByMonic_add_div p fAS
    rw [sub_eq_iff_eq_add]
    linear_combination -this
  refine ⟨p'.coeff 0, p'.coeff 1, ?_⟩
  rw [hp, eq_X_add_C_of_natDegree_le_one hdeg]
  simp [AdjoinRoot.algebraMap_eq]
  ring

theorem coords_trace {z : L124} {a b : K124}
    (hz : z = algebraMap K124 L124 a + algebraMap K124 L124 b * α) :
    z + σ z = algebraMap K124 L124 b := by
  rw [hz, map_add, map_mul, σ.commutes, σ.commutes, σ_α]
  linear_combination (algebraMap K124 L124 a + algebraMap K124 L124 b * α) * two_eq_zero_L

/-! ### The approximations `α + Σ_{j ≤ k} X^{(-2^{-j},0)}` -/

theorem two_sub_half_pow_pos (j : ℕ) : 0 < 2 - (1 / 2 : ℚ) ^ j := by
  have : (1 / 2 : ℚ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- `b j = X^{(-2^{-j},0)} = X^{(2 - 2^{-j}, 1)} / X^{(2,1)}`. -/
noncomputable def bb (j : ℕ) : K124 :=
  algebraMap R_124 K124 (mono (pt (2 - (1 / 2 : ℚ) ^ j) 1 (two_sub_half_pow_pos j) one_pos)) /
    algebraMap R_124 K124 m2

theorem bb_zero : bb 0 = cc := by
  rw [bb, cc, u124]
  congr 3
  apply Subtype.ext
  simp only [coe_pt]
  norm_num

theorem bb_succ_sq (j : ℕ) : bb (j + 1) ^ 2 = bb j := by
  have hm2 : algebraMap R_124 K124 m2 ≠ 0 := algebraMap_mono_ne_zero _
  rw [bb, bb, div_pow, div_eq_div_iff (pow_ne_zero 2 hm2) hm2, ← map_pow, ← map_mul, ← map_pow,
    ← map_mul, m2, pow_two, pow_two, ← mono_add, ← mono_add, ← mono_add, ← mono_add]
  congr 2
  apply Subtype.ext
  simp only [AddSubmonoid.coe_add, coe_pt]
  ext <;> simp <;> ring

/-- `β k = Σ_{j < k} b (j + 1)`. -/
noncomputable def ββ (k : ℕ) : K124 := ∑ j ∈ Finset.range k, bb (j + 1)

theorem ββ_eq (k : ℕ) : ββ k ^ 2 + ββ k = cc + bb k := by
  induction k with
  | zero =>
    rw [ββ, Finset.sum_range_zero, bb_zero]
    linear_combination -cc * two_eq_zero_K
  | succ k ih =>
    rw [ββ, Finset.sum_range_succ, ← ββ]
    linear_combination ih + bb_succ_sq k + (ββ k * bb (k + 1) + bb k) * two_eq_zero_K

/-! ### Non-finiteness of the integral closure -/

theorem algebraMap_RL_eq (y : R_124) :
    algebraMap R_124 L124 y = algebraMap K124 L124 (algebraMap R_124 K124 y) :=
  IsScalarTower.algebraMap_apply R_124 K124 L124 y

theorem algebraMap_RL_injective : Function.Injective (algebraMap R_124 L124) := by
  intro a b h
  rw [algebraMap_RL_eq, algebraMap_RL_eq] at h
  exact algebraMap_injective ((algebraMap K124 L124).injective h)

theorem exists_of_isIntegral {b : K124} (hb : IsIntegral R_124 (algebraMap K124 L124 b)) :
    ∃ y : R_124, algebraMap R_124 K124 y = b := by
  have : IsIntegrallyClosed R_124 := isIntegrallyClosed_R_124
  have hb' : IsIntegral R_124 b :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom R_124 K124 L124)
      (algebraMap K124 L124).injective).mp hb
  exact IsIntegrallyClosed.isIntegral_iff.mp hb'

theorem not_finite_integralClosure : ¬ Module.Finite R_124 (integralClosure R_124 L124) := by
  classical
  intro hfin
  set S := integralClosure R_124 L124
  let σR : L124 →ₐ[R_124] L124 := σ.restrictScalars R_124
  let τ : S →ₗ[R_124] L124 :=
    S.val.toLinearMap + σR.toLinearMap ∘ₗ S.val.toLinearMap
  have hτ : ∀ z : S, τ z = (z : L124) + σ z := fun z => rfl
  let ψ : R_124 →ₗ[R_124] L124 := Algebra.linearMap R_124 L124
  have hψ : Function.Injective ψ := algebraMap_RL_injective
  -- `z + σz ∈ R`
  have hrange : LinearMap.range τ ≤ LinearMap.range ψ := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨a, b, hz⟩ := coords (z : L124)
    have hint : IsIntegral R_124 ((z : L124) + σ z) := z.property.add (z.property.map σR)
    rw [coords_trace hz] at hint
    obtain ⟨y, hy⟩ := exists_of_isIntegral hint
    refine ⟨y, ?_⟩
    change algebraMap R_124 L124 y = τ z
    rw [hτ, coords_trace hz, algebraMap_RL_eq, hy]
  set I' : Ideal R_124 := Submodule.comap ψ (LinearMap.range τ)
  have hI'fg : I'.FG := by
    refine Submodule.fg_of_fg_map_injective ψ hψ ?_
    rw [Submodule.map_comap_eq, inf_eq_right.mpr hrange, LinearMap.range_eq_map]
    exact hfin.fg_top.map τ
  have hmem : ∀ y : R_124, y ∈ I' ↔ ∃ z : S, (z : L124) + σ z = algebraMap R_124 L124 y :=
    fun y => ⟨fun ⟨z, hz⟩ => ⟨z, hz⟩, fun ⟨z, hz⟩ => ⟨z, hz⟩⟩
  -- every nonconstant monomial lies in `I'`
  have hmono : ∀ s : CohnMonoid, s ≠ 0 → mono s ∈ I' := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := pos_of_ne_zero hs
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℚ) < 2 * (s : ℚ × ℚ).1)
      (by norm_num : (1 / 2 : ℚ) < 1)
    set s' := pt (2 * (s : ℚ × ℚ).1 - (1 / 2 : ℚ) ^ k) (2 * (s : ℚ × ℚ).2) (by linarith)
      (by linarith)
    set M : L124 := algebraMap K124 L124 (algebraMap R_124 K124 (mono s))
    set M' : L124 := algebraMap K124 L124 (algebraMap R_124 K124 (mono s'))
    set β' : L124 := algebraMap K124 L124 (ββ k)
    set z : L124 := M * (α + β')
    have hMK : (algebraMap R_124 K124 (mono s)) ^ 2 * bb k = algebraMap R_124 K124 (mono s') := by
      have hm2 : algebraMap R_124 K124 m2 ≠ 0 := algebraMap_mono_ne_zero _
      rw [bb, ← mul_div_assoc, div_eq_iff hm2, ← map_pow, ← map_mul, ← map_mul, m2, pow_two,
        ← mono_add, ← mono_add, ← mono_add]
      congr 2
      apply Subtype.ext
      simp only [AddSubmonoid.coe_add, coe_pt, s']
      ext <;> simp <;> ring
    have hM' : M ^ 2 * algebraMap K124 L124 (bb k) = M' := by
      simp only [M, M']
      rw [← map_pow, ← map_mul, hMK]
    have hβ' : β' ^ 2 + β' = algebraMap K124 L124 cc + algebraMap K124 L124 (bb k) := by
      simp only [β', ← map_pow, ← map_add, ββ_eq]
    have hzint : IsIntegral R_124 z := by
      refine ⟨X ^ 2 + C (mono s) * X + C (mono s'), by monicity!, ?_⟩
      simp only [eval₂_add, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X, algebraMap_RL_eq]
      change z ^ 2 + M * z + M' = 0
      simp only [z]
      linear_combination M ^ 2 * α_eq + M ^ 2 * hβ' - hM' +
        (M ^ 2 * α * β' + M ^ 2 * algebraMap K124 L124 (bb k)) * two_eq_zero_L
    rw [hmem]
    refine ⟨⟨z, hzint⟩, ?_⟩
    change z + σ z = algebraMap R_124 L124 (mono s)
    simp only [z, M, β', map_mul, map_add, σ.commutes, σ_α, algebraMap_RL_eq]
    linear_combination (algebraMap K124 L124 (algebraMap R_124 K124 (mono s)) *
      (α + algebraMap K124 L124 (ββ k))) * two_eq_zero_L
  -- `1 ∉ I'`
  have hone : (1 : R_124) ∉ I' := by
    rw [hmem]
    rintro ⟨z, hz⟩
    obtain ⟨a, b, hzab⟩ := coords (z : L124)
    rw [coords_trace hzab, map_one] at hz
    have hb : b = 1 := (algebraMap K124 L124).injective (by rw [hz, map_one])
    subst hb
    have hint : IsIntegral R_124 ((z : L124) * σ z) := z.property.mul (z.property.map σR)
    have hnorm : (z : L124) * σ z = algebraMap K124 L124 (a ^ 2 + a + cc) := by
      rw [hzab, map_add, map_mul, σ.commutes, σ.commutes, σ_α, map_one, one_mul]
      simp only [map_add, map_pow]
      linear_combination α_eq + (algebraMap K124 L124 a * α - algebraMap K124 L124 cc) *
        two_eq_zero_L
    rw [hnorm] at hint
    obtain ⟨y, hy⟩ := exists_of_isIntegral hint
    exact no_AS a y hy.symm
  -- elements of `I'` have no constant term
  have hconst : ∀ y ∈ I', coeff0 y = 0 := by
    intro y hy
    by_contra hc
    have hc1 : coeff0 y = 1 := by
      rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) (coeff0 y) with h0 | h1
      · exact absurd h0 hc
      · exact h1
    have h := sub_const_mem_of I' hmono y
    rw [hc1, show const124 1 = 1 from rfl] at h
    exact hone (by simpa using I'.sub_mem hy h)
  have hpos : ∀ y ∈ I', ∀ s ∈ (y : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff.support,
      0 < (s : ℚ × ℚ).1 := by
    intro y hy s hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact Finsupp.mem_support_iff.mp hs (hconst y hy)
    exact (pos_of_ne_zero hs0).1
  -- a finitely generated such ideal misses a monomial
  obtain ⟨G, hG⟩ := hI'fg
  set D : Finset ℚ := insert 1 (G.biUnion fun g =>
    (g : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff.support.image fun s : CohnMonoid =>
      (s : ℚ × ℚ).1)
  set c₀ := D.min' (Finset.insert_nonempty _ _)
  have hGI : ∀ g ∈ G, g ∈ I' := fun g hg => hG ▸ Submodule.subset_span hg
  have hc₀ : 0 < c₀ := by
    obtain ⟨x, hxD, hx⟩ : ∃ x ∈ D, x = c₀ := ⟨c₀, D.min'_mem _, rfl⟩
    rw [← hx]
    rcases Finset.mem_insert.mp hxD with rfl | hx'
    · norm_num
    · obtain ⟨g, hg, hx''⟩ := Finset.mem_biUnion.mp hx'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx''
      exact hpos g (hGI g hg) s hs
  have hle : I' ≤ fstGe c₀ := by
    rw [← hG]
    refine Submodule.span_le.mpr fun g hg => ?_
    intro s hs
    exact D.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨g, hg, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩))
  have hs0 : pt (c₀ / 2) 1 (by positivity) one_pos ≠ 0 := by
    intro h
    have := congrArg (fun x : CohnMonoid => (x : ℚ × ℚ).2) h
    simp at this
  have := hle (hmono _ hs0) (pt (c₀ / 2) 1 (by positivity) one_pos) (by rw [support_mono]; simp)
  simp only [coe_pt] at this
  linarith

end R_124

/-- **`RING_000124` is not N-2** (`PROP_000138`). -/
@[dart_ring_property]
theorem not_P_138_R_124 : ¬ P_138 R_124 := by
  rintro ⟨_, _, h⟩
  exact R_124.not_finite_integralClosure
    (h R_124.L124 (AdjoinRoot.powerBasis R_124.fAS_monic.ne_zero).finite)

end DartLean
