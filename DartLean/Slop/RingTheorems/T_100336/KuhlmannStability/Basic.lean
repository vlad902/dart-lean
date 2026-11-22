module

public import Mathlib.FieldTheory.AlgebraicClosure
public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section

/-!
# Basic tools for the stability theorem

Generic lemmas for the stability theorem (`DartLean/Slop/RingTheorems/T_100336/KuhlmannStability.lean`).
`O` is a complete rank-one valuation subring of `N`.

* `IsGaussCompletion.hasDivisibleValueGroup` — members of `𝒞` over an algebraically closed `K`
  have divisible value group.
* `isDefectless_of_algHom` — defectlessness descends along `N`-algebra maps.
* `IsGaussCompletion.of_span` — a finite extension `E/N` is again in `𝒞` as soon as it has an
  `N`-spanning family in `W` of elements algebraic over `K(t)` (`t` the Gauss element of `N`).
* `RankOneData.linearIndependent_of_close` — a family close enough to a basis is a basis.
* `exists_root_of_isUnit_derivative` — quantitative Hensel lemma (unit derivative).
* `eq_top_of_dense` — a complete subfield containing a dense subset is everything.
-/

universe u

namespace DartLean

open IsLocalRing Polynomial

section Gauss

variable {K N : Type u} [Field K] [Field N] [Algebra K N] {O : ValuationSubring N}

/-- Members of `𝒞` over an algebraically closed `K` have divisible value group. -/
theorem IsGaussCompletion.hasDivisibleValueGroup [IsAlgClosed K] (hN : IsGaussCompletion K N O) :
    HasDivisibleValueGroup O := by
  intro x hx n hn
  obtain ⟨c, hc0, h1, h2⟩ := hN.value_eq x hx
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  refine ⟨algebraMap K N d, ?_, ?_, ?_⟩
  · intro h
    apply hc0
    rw [← hd, (map_eq_zero_iff _ (algebraMap K N).injective).1 h, zero_pow hn.ne']
  · rwa [← map_pow, hd]
  · rwa [← map_pow, hd]

/-- Transport of algebraicity over `K(t)` along a tower `K → N → E`. -/
theorem isAlgebraic_algebraMap_adjoin {E : Type u} [Field E] [Algebra K E] [Algebra N E]
    [IsScalarTower K N E] {t z : N} (h : IsAlgebraic (IntermediateField.adjoin K {t}) z) :
    IsAlgebraic (IntermediateField.adjoin K {algebraMap N E t}) (algebraMap N E z) := by
  set φ := IsScalarTower.toAlgHom K N E
  have hmem : ∀ r ∈ IntermediateField.adjoin K {t},
      algebraMap N E r ∈ IntermediateField.adjoin K {algebraMap N E t} := by
    intro r hr
    have : φ r ∈ (IntermediateField.adjoin K {t}).map φ := ⟨r, hr, rfl⟩
    rwa [IntermediateField.adjoin_map, Set.image_singleton] at this
  let ψ : IntermediateField.adjoin K {t} →+* IntermediateField.adjoin K {algebraMap N E t} :=
    ((algebraMap N E).comp (IntermediateField.adjoin K {t}).val.toRingHom).codRestrict
      (IntermediateField.adjoin K {algebraMap N E t}).toSubring (fun r => hmem r r.property)
  have := (IsIntegral.map_of_comp_eq ψ (algebraMap N E) (RingHom.ext fun r => rfl)
    (isAlgebraic_iff_isIntegral.1 h))
  exact isAlgebraic_iff_isIntegral.2 this

/-- Algebraicity over a subfield of `K(t)`-algebraic elements. -/
theorem isAlgebraic_of_isAlgebraic_adjoin_of_forall {E : Type u} [Field E] [Algebra K E] {t : E}
    {S : Set E} (hS : ∀ z ∈ S, IsAlgebraic (IntermediateField.adjoin K {t}) z) {z : E}
    (hz : z ∈ IntermediateField.adjoin K S) : IsAlgebraic (IntermediateField.adjoin K {t}) z := by
  have hle : IntermediateField.adjoin K S ≤
      (algebraicClosure (IntermediateField.adjoin K {t}) E).restrictScalars K := by
    rw [IntermediateField.adjoin_le_iff]
    intro w hw
    exact mem_algebraicClosure_iff.2 (hS w hw)
  exact mem_algebraicClosure_iff.1 (hle hz)

end Gauss

section Extension

variable {K N : Type u} [Field K] [Field N] [Algebra K N] (O : ValuationSubring N)

/-- Defectlessness descends along `N`-algebra homomorphisms (cf. `isDefectless_of_le`). -/
theorem isDefectless_of_algHom {E E' : Type u} [Field E] [Field E'] [Algebra N E] [Algebra N E']
    [FiniteDimensional N E'] (f : E →ₐ[N] E') (h : IsDefectless O E') : IsDefectless O E := by
  let : Algebra E E' := f.toRingHom.toAlgebra
  have : IsScalarTower N E E' := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  exact isDefectless_of_le O E E' h

variable {O}

/-- A finite extension of a member of `𝒞` is complete of rank one. -/
theorem IsGaussCompletion.isRankOneComplete_of_comap (hN : IsGaussCompletion K N O)
    {E : Type u} [Field E] [Algebra N E] [FiniteDimensional N E] {W : ValuationSubring E}
    (hW : W.comap (algebraMap N E) = O) : IsRankOneComplete W := by
  obtain ⟨ϖ, D⟩ := exists_rankOneData hN.complete
  exact D.isRankOneComplete_of_comap W hW

/-- Value groups of finite extensions of members of `𝒞` (over algebraically closed `K`). -/
theorem IsGaussCompletion.value_eq_of_comap [IsAlgClosed K] (hN : IsGaussCompletion K N O)
    {E : Type u} [Field E] [Algebra N E] [Algebra K E] [IsScalarTower K N E]
    [FiniteDimensional N E] {W : ValuationSubring E} (hW : W.comap (algebraMap N E) = O) :
    ∀ x : E, x ≠ 0 → ∃ c : K, c ≠ 0 ∧
      x / algebraMap K E c ∈ W ∧ algebraMap K E c / x ∈ W := by
  intro x hx
  obtain ⟨c, hc0, h1, h2⟩ :=
    exists_eq_mul_unit_of_divisible O hN.hasDivisibleValueGroup E W hW x hx
  obtain ⟨d, hd0, h3, h4⟩ := hN.value_eq c hc0
  have hd0' : algebraMap K N d ≠ 0 := (map_ne_zero_iff _ (algebraMap K N).injective).2 hd0
  have hc0' : algebraMap N E c ≠ 0 := (map_ne_zero_iff _ (algebraMap N E).injective).2 hc0
  have hx0 : x ≠ 0 := hx
  refine ⟨d, hd0, ?_, ?_⟩
  · have : x / algebraMap K E d = x / algebraMap N E c * algebraMap N E (c / algebraMap K N d) := by
      rw [IsScalarTower.algebraMap_apply K N E, map_div₀]
      field_simp
    rw [this]
    exact W.mul_mem _ _ h1 ((algebraMap_mem_iff W hW).2 h3)
  · have : algebraMap K E d / x =
        algebraMap N E (algebraMap K N d / c) * (algebraMap N E c / x) := by
      rw [IsScalarTower.algebraMap_apply K N E, map_div₀]
      field_simp
    rw [this]
    exact W.mul_mem _ _ ((algebraMap_mem_iff W hW).2 h4) h2

/-- The Gauss property is preserved under extension of the valuation. -/
theorem IsGaussElement.of_comap {E : Type u} [Field E] [Algebra N E] [Algebra K E]
    [IsScalarTower K N E] {W : ValuationSubring E} (hW : W.comap (algebraMap N E) = O) {t : N}
    (ht : IsGaussElement K O t) : IsGaussElement K W (algebraMap N E t) := by
  refine ⟨(algebraMap_mem_iff W hW).2 ht.1, fun f hf => ?_⟩
  obtain ⟨h0, i, hi, hj, h1, h2⟩ := ht.2 f hf
  have hev : aeval (algebraMap N E t) f = algebraMap N E (aeval t f) :=
    aeval_algebraMap_apply E t f
  have hc : ∀ c : K, algebraMap K E c = algebraMap N E (algebraMap K N c) := fun c =>
    IsScalarTower.algebraMap_apply K N E c
  refine ⟨?_, i, hi, fun j => ?_, ?_, ?_⟩
  · rw [hev]; exact (map_ne_zero_iff _ (algebraMap N E).injective).2 h0
  · rw [hc]; exact (algebraMap_mem_iff W hW).2 (hj j)
  · rw [hev, hc, ← map_div₀]; exact (algebraMap_mem_iff W hW).2 h1
  · rw [hev, hc, ← map_div₀]; exact (algebraMap_mem_iff W hW).2 h2

/-- The data of `IsGaussCompletion.dense_gauss` with a prescribed Gauss element `t`. -/
def IsGaussData (K : Type u) {E : Type u} [Field K] [Field E] [Algebra K E]
    (W : ValuationSubring E) (t : E) : Prop :=
  ∃ s : Finset E, t ∈ IntermediateField.adjoin K (s : Set E) ∧ IsGaussElement K W t ∧
    (∀ z ∈ IntermediateField.adjoin K (s : Set E), IsAlgebraic (IntermediateField.adjoin K {t}) z) ∧
    (∀ z ε : E, ε ≠ 0 → ∃ w ∈ IntermediateField.adjoin K (s : Set E), (z - w) / ε ∈ W)

omit [Algebra K N] in
theorem IsGaussCompletion.exists_isGaussData {K' : Type u} [Field K'] [Algebra K' N]
    (hN : IsGaussCompletion K' N O) : ∃ t, IsGaussData K' O t := by
  obtain ⟨s, t, hts, ht, halg, hdense⟩ := hN.dense_gauss
  exact ⟨t, s, hts, ht, halg, hdense⟩

/-- **`𝒞` from an algebraic spanning family.**  Let `N ∈ 𝒞` with data `(s, t)` and `E/N` finite.
If `B ⊆ W` spans `E` over `N` and consists of elements algebraic over `K(t)`, then `E ∈ 𝒞`
(with `s' = s ∪ B`, same Gauss element `t`). -/
theorem IsGaussCompletion.of_span [IsAlgClosed K] (hN : IsGaussCompletion K N O)
    (E : Type u) [Field E] [Algebra N E] [Algebra K E] [IsScalarTower K N E]
    [FiniteDimensional N E] (W : ValuationSubring E) (hW : W.comap (algebraMap N E) = O)
    (s : Finset N) (t : N) (hts : t ∈ IntermediateField.adjoin K (s : Set N))
    (ht : IsGaussElement K O t)
    (halg : ∀ z ∈ IntermediateField.adjoin K (s : Set N),
      IsAlgebraic (IntermediateField.adjoin K {t}) z)
    (hdense : ∀ z ε : N, ε ≠ 0 → ∃ w ∈ IntermediateField.adjoin K (s : Set N), (z - w) / ε ∈ O)
    (B : Finset E) (hBW : ∀ b ∈ B, b ∈ W)
    (hBalg : ∀ b ∈ B, IsAlgebraic (IntermediateField.adjoin K {algebraMap N E t}) b)
    (hspan : Submodule.span N (B : Set E) = ⊤) :
    IsGaussCompletion K E W ∧ IsGaussData K W (algebraMap N E t) := by
  classical
  suffices hd : IsGaussData K W (algebraMap N E t) by
    obtain ⟨s', h1, h2, h3, h4⟩ := hd
    exact ⟨⟨hN.isRankOneComplete_of_comap hW, hN.value_eq_of_comap hW,
      ⟨s', _, h1, h2, h3, h4⟩⟩, ⟨s', h1, h2, h3, h4⟩⟩
  set φ := IsScalarTower.toAlgHom K N E
  set s' : Finset E := s.image (algebraMap N E) ∪ B
  have himg : ∀ z ∈ IntermediateField.adjoin K (s : Set N),
      algebraMap N E z ∈ IntermediateField.adjoin K (s' : Set E) := by
    intro z hz
    have h1 : φ z ∈ (IntermediateField.adjoin K (s : Set N)).map φ := ⟨z, hz, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    refine IntermediateField.adjoin.mono K _ _ ?_ h1
    rintro _ ⟨w, hw, rfl⟩
    simp only [s', Finset.coe_union, Finset.coe_image]
    exact Or.inl ⟨w, hw, rfl⟩
  have hBs' : ∀ b ∈ B, b ∈ IntermediateField.adjoin K (s' : Set E) := fun b hb =>
    IntermediateField.subset_adjoin K _ (by simp [s', hb])
  refine ⟨s', himg t hts, ht.of_comap hW, ?_, ?_⟩
  · intro z hz
    refine isAlgebraic_of_isAlgebraic_adjoin_of_forall (fun w hw => ?_) hz
    simp only [s', Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Finset.mem_coe] at hw
    rcases hw with ⟨w, hw, rfl⟩ | hw
    · exact isAlgebraic_algebraMap_adjoin
        (halg w (IntermediateField.subset_adjoin K _ (by simpa using hw)))
    · exact hBalg w hw
  · intro z ε hε
    obtain ⟨c, hc0, hc1, hc2⟩ :=
      exists_eq_mul_unit_of_divisible O hN.hasDivisibleValueGroup E W hW ε hε
    have hzspan : z ∈ Submodule.span N (B : Set E) := hspan ▸ Submodule.mem_top
    obtain ⟨f, -, hf⟩ := (Submodule.mem_span_finset).1 hzspan
    have happ : ∀ b : E, ∃ w ∈ IntermediateField.adjoin K (s : Set N), (f b - w) / c ∈ O :=
      fun b => hdense (f b) c hc0
    choose w hw hwc using happ
    refine ⟨∑ b ∈ B, algebraMap N E (w b) * b, ?_, ?_⟩
    · exact IntermediateField.sum_mem _ fun b hb =>
        IntermediateField.mul_mem _ (himg _ (hw b)) (hBs' b hb)
    · have hc0' : algebraMap N E c ≠ 0 := (map_ne_zero_iff _ (algebraMap N E).injective).2 hc0
      have : (z - ∑ b ∈ B, algebraMap N E (w b) * b) / ε =
          (∑ b ∈ B, algebraMap N E ((f b - w b) / c) * b) * (algebraMap N E c / ε) := by
        rw [← hf, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Algebra.smul_def, map_div₀, map_sub]
        field_simp
      rw [this]
      refine W.mul_mem _ _ (Subring.sum_mem W.toSubring fun b hb => ?_) hc2
      exact W.mul_mem _ _ ((algebraMap_mem_iff W hW).2 (hwc b)) (hBW b hb)

end Extension

section RankOne

variable {N : Type*} [Field N] {O : ValuationSubring N} {ϖ : N}

/-- The converse of `exists_rankOneData`. -/
theorem RankOneData.isRankOneComplete (D : RankOneData O ϖ) : IsRankOneComplete O := by
  set ϖ' : O := ⟨ϖ, D.mem⟩
  refine ⟨D.dim, ϖ', fun h => D.ne_zero (congrArg Subtype.val h), ?_, ?_⟩
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact D.inv_notMem (inv_mem_of_isUnit (E := N) O hu)
  · refine
      { toIsHausdorff := ⟨fun x hx => ?_⟩
        toIsPrecomplete := ⟨fun f hf => ?_⟩ }
    · refine Subtype.ext (D.hausdorff x x.property fun n => ?_)
      obtain ⟨y, hy⟩ := (smodEq_span_pow_iff ϖ' x 0 n).1 (hx n)
      refine ⟨y, y.property, ?_⟩
      rw [sub_zero] at hy
      exact congrArg Subtype.val hy
    · obtain ⟨l, hl, hl'⟩ := D.precomplete (fun n => (f n : N)) (fun n => (f n).property)
        (fun m n hmn => by
          obtain ⟨g, hg⟩ := (smodEq_span_pow_iff ϖ' _ _ m).1 (hf hmn)
          refine ⟨-(g : N), (-g).property, ?_⟩
          have := congrArg Subtype.val hg
          push_cast at this
          linear_combination -this)
      refine ⟨⟨l, hl⟩, fun n => (smodEq_span_pow_iff ϖ' _ _ n).2 ?_⟩
      obtain ⟨s, hs, e⟩ := hl' n
      refine ⟨-⟨s, hs⟩, Subtype.ext ?_⟩
      push_cast
      linear_combination -e

/-- Changing the uniformizer by a unit. -/
theorem RankOneData.mul_unit (D : RankOneData O ϖ) {u : N} (hu0 : u ≠ 0) (hu : u ∈ O)
    (hu' : u⁻¹ ∈ O) : RankOneData O (ϖ * u) := by
  refine ⟨mul_ne_zero D.ne_zero hu0, O.mul_mem _ _ D.mem hu, fun h => D.inv_notMem ?_, D.dim,
    fun r hr hn => D.hausdorff r hr fun n => ?_, fun f hf hc => ?_⟩
  · have : ϖ⁻¹ = (ϖ * u)⁻¹ * u := by field_simp
    rw [this]; exact O.mul_mem _ _ h hu
  · obtain ⟨s, hs, e⟩ := hn n
    exact ⟨u ^ n * s, O.mul_mem _ _ (O.pow_mem hu n) hs, by rw [e]; ring⟩
  · obtain ⟨l, hl, hl'⟩ := D.precomplete f hf fun m n hmn => by
      obtain ⟨s, hs, e⟩ := hc m n hmn
      exact ⟨u ^ m * s, O.mul_mem _ _ (O.pow_mem hu m) hs, by rw [e]; ring⟩
    refine ⟨l, hl, fun n => ?_⟩
    obtain ⟨s, hs, e⟩ := hl' n
    refine ⟨u⁻¹ ^ n * s, O.mul_mem _ _ (O.pow_mem hu' n) hs, ?_⟩
    rw [e, mul_pow, inv_pow]
    field_simp

/-- Hausdorffness for any nonzero element of the maximal ideal. -/
theorem RankOneData.hausdorff' (D : RankOneData O ϖ) {π : N} (hπ : π ∈ O) (hπn : π⁻¹ ∉ O)
    {z : N} (hz : z ∈ O) (h : ∀ n : ℕ, ∃ y ∈ O, z = π ^ n * y) : z = 0 := by
  have hπnu : π ∈ O.nonunits := by rw [O.mem_nonunits_iff_or]; exact Or.inr hπn
  obtain ⟨m, s, hs, hms⟩ := D.exists_pow_eq_mul hπ hπnu D.mem D.ne_zero
  refine D.hausdorff z hz fun n => ?_
  obtain ⟨y, hy, e⟩ := h (m * n)
  exact ⟨s ^ n * y, O.mul_mem _ _ (O.pow_mem hs n) hy, by rw [e, pow_mul, hms]; ring⟩

/-- **Perturbation of a basis.**  A family close enough (`ϖᵏ`-adically) to an `N`-linearly
independent family in `W` is again linearly independent. -/
theorem RankOneData.linearIndependent_of_close {E : Type*} [Field E] [Algebra N E]
    [Algebra.IsAlgebraic N E] (D : RankOneData O ϖ) {W : ValuationSubring E}
    (hW : W.comap (algebraMap N E) = O) {n : ℕ} (e : Fin n → E) (he : ∀ i, e i ∈ W)
    (hli : LinearIndependent N e) :
    ∃ k : ℕ, ∀ a : Fin n → E, (∀ i, ∃ y ∈ W, a i - e i = algebraMap N E ϖ ^ k * y) →
      LinearIndependent N a := by
  classical
  obtain ⟨k₀, hk₀⟩ := exists_bound_coeffs W D hW e he hli Finset.univ
  refine ⟨k₀ + 1, fun a ha => ?_⟩
  choose y hyW hy using ha
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨j, -, hcj, h, hh⟩ := exists_max_coeff O N Finset.univ c ⟨i₀, Finset.mem_univ _, hi₀⟩
  have hϖ0 : ϖ ≠ 0 := D.ne_zero
  have hϖ0' : algebraMap N E ϖ ≠ 0 := (map_ne_zero_iff _ (algebraMap N E).injective).2 hϖ0
  have hhj : (h j : N) = 1 := by
    have := hh j (Finset.mem_univ _)
    exact (mul_eq_right₀ hcj).1 this
  -- `Σ hᵢ aᵢ = 0`
  have hsum0 : ∑ i, (h i : N) • a i = 0 := by
    have : ∑ i, c i • a i = c j • ∑ i, (h i : N) • a i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_comm, ← hh i (Finset.mem_univ _)]
      rfl
    rw [this] at hc
    exact (smul_eq_zero.1 hc).resolve_left hcj
  set c' : Fin n → N := fun i => (h i : N) / ϖ ^ (k₀ + 1)
  have hmem : ∑ i ∈ Finset.univ, c' i • e i ∈ W := by
    have : ∑ i ∈ Finset.univ, c' i • e i = -∑ i, algebraMap N E (h i : N) * y i := by
      have h1 : ∑ i, (h i : N) • e i = -(algebraMap N E ϖ ^ (k₀ + 1) *
          ∑ i, algebraMap N E (h i : N) * y i) := by
        have : ∑ i, (h i : N) • e i = ∑ i, (h i : N) • a i - ∑ i, (h i : N) • (a i - e i) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [smul_sub]; abel
        rw [this, hsum0, zero_sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hy i, Algebra.smul_def]; ring
      have h2 : ∑ i ∈ Finset.univ, c' i • e i =
          (algebraMap N E ϖ ^ (k₀ + 1))⁻¹ * ∑ i, (h i : N) • e i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [c', Algebra.smul_def, map_div₀, map_pow]
        ring
      rw [h2, h1]
      field_simp
    rw [this]
    refine W.neg_mem _ (Subring.sum_mem W.toSubring fun i _ => W.mul_mem _ _ ?_ (hyW i))
    exact (algebraMap_mem_iff W hW).2 (h i).property
  have := hk₀ c' hmem j (Finset.mem_univ _)
  simp only [c', hhj] at this
  apply D.inv_notMem
  convert this using 1
  field_simp
  ring

end RankOne

section Hensel

variable {R : Type*} [CommRing R] [HenselianLocalRing R]

/-- **Quantitative Hensel lemma** (unit derivative): the Hensel root `b` of `f` near `a`
satisfies `f(a) = (a - b) u` with `u` a unit. -/
theorem exists_root_of_isUnit_derivative (f : R[X]) (hf : f.Monic) (a : R)
    (h1 : f.eval a ∈ maximalIdeal R) (h2 : IsUnit (f.derivative.eval a)) :
    ∃ b : R, f.IsRoot b ∧ b - a ∈ maximalIdeal R ∧
      ∃ u : R, IsUnit u ∧ f.eval a = (a - b) * u := by
  obtain ⟨b, hb, hab⟩ := HenselianLocalRing.is_henselian f hf a h1 h2
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion f b (a - b)
  have hab' : a - b ∈ maximalIdeal R := by
    rw [← neg_sub]; exact (maximalIdeal R).neg_mem hab
  have hb' : IsUnit (f.derivative.eval b) := by
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub a b f.derivative
    have hm : f.derivative.eval a - f.derivative.eval b ∈ maximalIdeal R := by
      rw [hq]; exact Ideal.mul_mem_right _ _ hab'
    rw [← residue_ne_zero_iff_isUnit] at h2 ⊢
    have : residue R (f.derivative.eval b) = residue R (f.derivative.eval a) := by
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← neg_sub, neg_mem_iff]; exact hm
    rwa [this]
  refine ⟨b, hb, hab, f.derivative.eval b + k * (a - b), ?_, ?_⟩
  · rw [← residue_ne_zero_iff_isUnit, map_add,
      (residue_eq_zero_iff _).2 (Ideal.mul_mem_left _ _ hab'), add_zero, residue_ne_zero_iff_isUnit]
    exact hb'
  · rw [show b + (a - b) = a by ring, hb.eq_zero] at hk
    rw [hk]; ring

end Hensel

section Closed

/-- **A complete subfield containing a dense subset is everything.**  `W` is rank-one complete
on `Ω` (data `D`), `Z ⊆ Ω` is an intermediate field whose valuation ring `W ∩ Z` is rank-one
complete (data `DZ`), and `Z` is dense in `Ω`.  Then `Z = Ω`. -/
theorem eq_top_of_dense {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] {W : ValuationSubring Ω}
    {ϖ : Ω} (D : RankOneData W ϖ) (Z : IntermediateField F Ω) {π : Z}
    (DZ : RankOneData (W.comap (algebraMap Z Ω)) π)
    (hdense : ∀ z ε : Ω, ε ≠ 0 → ∃ d ∈ Z, (z - d) / ε ∈ W) : Z = ⊤ := by
  set π' : Ω := (π : Ω)
  have hπW : π' ∈ W := DZ.mem
  have hπ0 : π' ≠ 0 := fun h => DZ.ne_zero (Subtype.ext h)
  have hπn : π'⁻¹ ∉ W := fun h => DZ.inv_notMem (by
    change algebraMap Z Ω π⁻¹ ∈ W; rw [map_inv₀]; exact h)
  rw [eq_top_iff]
  intro z _
  obtain ⟨d₀, hd₀Z, hd₀⟩ := hdense z 1 one_ne_zero
  rw [div_one] at hd₀
  set z₀ := z - d₀
  have happ : ∀ n : ℕ, ∃ d ∈ Z, (z₀ - d) / π' ^ n ∈ W := fun n =>
    hdense z₀ (π' ^ n) (pow_ne_zero _ hπ0)
  choose d hdZ hd using happ
  have hdec : ∀ n, z₀ - d n = π' ^ n * ((z₀ - d n) / π' ^ n) := fun n => by
    field_simp
  have hdW : ∀ n, d n ∈ W := by
    intro n
    have : d n = z₀ - π' ^ n * ((z₀ - d n) / π' ^ n) := by rw [← hdec]; ring
    rw [this]
    exact W.sub_mem hd₀ (W.mul_mem _ _ (W.pow_mem hπW n) (hd n))
  set f : ℕ → Z := fun n => ⟨d n, hdZ n⟩
  have hfm : ∀ n, f n ∈ W.comap (algebraMap Z Ω) := fun n => hdW n
  have hcauchy : ∀ m n : ℕ, m ≤ n → ∃ s ∈ W.comap (algebraMap Z Ω), f n - f m = π ^ m * s := by
    intro m n hmn
    refine ⟨(f n - f m) / π ^ m, ?_, ?_⟩
    · change ((d n - d m) / π' ^ m) ∈ W
      have : (d n - d m) / π' ^ m =
          (z₀ - d m) / π' ^ m - π' ^ (n - m) * ((z₀ - d n) / π' ^ n) := by
        have h1 : π' ^ n = π' ^ m * π' ^ (n - m) := by rw [← pow_add]; congr 1; omega
        rw [h1]
        field_simp
        ring
      rw [this]
      exact W.sub_mem (hd m) (W.mul_mem _ _ (W.pow_mem hπW _) (hd n))
    · have : (π : Z) ^ m ≠ 0 := pow_ne_zero _ DZ.ne_zero
      field_simp
  obtain ⟨l, hl, hl'⟩ := DZ.precomplete f hfm hcauchy
  have hlim : z₀ - (l : Ω) = 0 := by
    have hz₀W : z₀ - (l : Ω) ∈ W := W.sub_mem hd₀ hl
    refine D.hausdorff' hπW hπn hz₀W fun n => ?_
    obtain ⟨s, hs, e⟩ := hl' n
    have e' : (l : Ω) - d n = π' ^ n * (s : Ω) := by
      have := congrArg (fun x : Z => (x : Ω)) e
      simpa using this
    refine ⟨(z₀ - d n) / π' ^ n - s, W.sub_mem (hd n) hs, ?_⟩
    rw [mul_sub, ← hdec, ← e']
    ring
  have : z = d₀ + l := by
    have : z₀ = l := sub_eq_zero.1 hlim
    rw [← this]; ring
  rw [this]
  exact Z.add_mem hd₀Z l.property

end Closed

end DartLean
