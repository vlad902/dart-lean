module

public import DartLean.Slop.Valuation.RankOneComplete
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# Generic valuation-theoretic helpers

Helpers for the equal- and mixed-characteristic normal forms, stated for a
valuation subring `O` of a field `N` with valuation `v = O.valuation` (multiplicative notation):

* `mem_of_isIntegral_of_subfield`, `inv_mem_of_isAlgebraic_of_subfield` — elements algebraic
  over a subfield contained in `O` are `O`-units ("trivially valued" subfields stay trivially
  valued under algebraic extension).
* `valuation_le_valuation_sum` — **valuation independence**: if `b` is residually independent
  over the coefficient field (a residue-free hypothesis), then
  `v (Σ cᵢ bᵢ) = maxᵢ v(cᵢ)`.
* `IsDenseIn`, `denseSubfield` — the closure of a subring `T` is a subfield once inverses of
  elements of `T` are limits of `T` (Kuhlmann 2010, Lemma 4.9);
  `isDenseIn_inv_of_residue` provides the latter by a geometric series.
* `exists_pow_sub_self_eq` — `𝔪 ⊆ ℘(N)` for complete rank-one `O` (Hensel).
-/

universe u

namespace DartLean

open IsLocalRing Polynomial

section Valuation

variable {N : Type*} [Field N] (O : ValuationSubring N)

/-- An element integral over a subfield `S ⊆ O` lies in `O`. -/
theorem mem_of_isIntegral_of_subfield {S : Subfield N} (hS : ∀ z ∈ S, z ∈ O) {z : N}
    (hz : IsIntegral S z) : z ∈ O :=
  mem_of_isIntegral_of_algebraMap_mem O (R := S) (fun r => hS r r.property) hz

/-- An element algebraic over a subfield `S ⊆ O` is an `O`-unit (or zero). -/
theorem valuation_eq_one_of_isAlgebraic_of_subfield {S : Subfield N} (hS : ∀ z ∈ S, z ∈ O)
    {z : N} (hz : IsAlgebraic S z) (hz0 : z ≠ 0) : O.valuation z = 1 := by
  have h1 : z ∈ O := mem_of_isIntegral_of_subfield O hS hz.isIntegral
  have h2 : z⁻¹ ∈ O := mem_of_isIntegral_of_subfield O hS hz.inv.isIntegral
  rw [← O.valuation_le_one_iff] at h1 h2
  rw [map_inv₀] at h2
  have hpos : 0 < O.valuation z := pos_iff_ne_zero.2 ((_root_.map_ne_zero _).2 hz0)
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

/-- **Valuation independence** (residue-free form).  Let `C` be a subfield of `N` and `b i ∈ O`
(`i ∈ s`) be *residually independent over `C`*: a combination with `O`-integral coefficients in
`C` lies in `𝔪` only if all coefficients do.  Then for all coefficients in `C`,
`v (cᵢ) ≤ v (Σ cⱼ bⱼ)`. -/
theorem valuation_le_valuation_sum {ι : Type*} (C : Subfield N) (s : Finset ι) (b : ι → N)
    (hres : ∀ a : ι → N, (∀ i ∈ s, a i ∈ C ∧ O.valuation (a i) ≤ 1) →
      O.valuation (∑ i ∈ s, a i * b i) < 1 → ∀ i ∈ s, O.valuation (a i) < 1)
    (c : ι → N) (hc : ∀ i ∈ s, c i ∈ C) :
    ∀ i ∈ s, O.valuation (c i) ≤ O.valuation (∑ j ∈ s, c j * b j) := by
  classical
  by_cases hall : ∀ i ∈ s, c i = 0
  · intro i hi; rw [hall i hi, map_zero]; exact zero_le
  push Not at hall
  obtain ⟨i0, hi0, hci0⟩ := hall
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s (fun i => O.valuation (c i)) ⟨i0, hi0⟩
  have hj0 : c j ≠ 0 := by
    intro h0
    have := hmax i0 hi0
    rw [h0, map_zero] at this
    exact hci0 ((map_eq_zero _).1 (le_antisymm this zero_le))
  have hvj : O.valuation (c j) ≠ 0 := (_root_.map_ne_zero _).2 hj0
  set a : ι → N := fun i => c i / c j with ha
  have hsum : ∑ i ∈ s, a i * b i = (c j)⁻¹ * ∑ i ∈ s, c i * b i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ha]; ring
  have hnot : ¬ O.valuation (∑ i ∈ s, a i * b i) < 1 := by
    intro hlt
    have := hres a (fun i hi => ⟨C.div_mem (hc i hi) (hc j hj), by
      simp only [ha, map_div₀]
      exact div_le_one_of_le₀ (hmax i hi) zero_le⟩) hlt j hj
    simp [ha, div_self hj0] at this
  rw [not_lt, hsum, map_mul, map_inv₀] at hnot
  have hle : O.valuation (c j) ≤ O.valuation (∑ i ∈ s, c i * b i) := by
    have := mul_le_mul_right hnot (O.valuation (c j))
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hvj, one_mul] at this
  intro i hi
  exact (hmax i hi).trans hle

/-- `z` is in the closure of `T` (for the valuation topology). -/
def IsDenseIn (T : Set N) (z : N) : Prop :=
  ∀ ε : N, ε ≠ 0 → ∃ r ∈ T, O.valuation (z - r) ≤ O.valuation ε

variable {O}

theorem isDenseIn_of_mem {T : Set N} {z : N} (hz : z ∈ T) : IsDenseIn O T z :=
  fun _ _ => ⟨z, hz, by simp⟩

theorem IsDenseIn.trans {T T' : Set N} (hT : ∀ w ∈ T', IsDenseIn O T w) {z : N}
    (hz : IsDenseIn O T' z) : IsDenseIn O T z := by
  intro ε hε
  obtain ⟨w, hw, hzw⟩ := hz ε hε
  obtain ⟨r, hr, hwr⟩ := hT w hw ε hε
  refine ⟨r, hr, ?_⟩
  have : z - r = (z - w) + (w - r) := by ring
  rw [this]
  exact O.valuation.map_add_le hzw hwr

theorem IsDenseIn.add {T : AddSubgroup N} {z w : N} (hz : IsDenseIn O T z)
    (hw : IsDenseIn O T w) : IsDenseIn O T (z + w) := by
  intro ε hε
  obtain ⟨r, hr, hzr⟩ := hz ε hε
  obtain ⟨s, hs, hws⟩ := hw ε hε
  refine ⟨r + s, T.add_mem hr hs, ?_⟩
  have : z + w - (r + s) = (z - r) + (w - s) := by ring
  rw [this]
  exact O.valuation.map_add_le hzr hws

theorem IsDenseIn.neg {T : AddSubgroup N} {z : N} (hz : IsDenseIn O T z) :
    IsDenseIn O T (-z) := by
  intro ε hε
  obtain ⟨r, hr, hzr⟩ := hz ε hε
  refine ⟨-r, T.neg_mem hr, ?_⟩
  have : -z - -r = -(z - r) := by ring
  rwa [this, Valuation.map_neg]

theorem IsDenseIn.mul {T : Subring N} {z w : N} (hz : IsDenseIn O T z)
    (hw : IsDenseIn O T w) : IsDenseIn O T (z * w) := by
  intro ε hε
  by_cases hw0 : w = 0
  · exact ⟨0, T.zero_mem, by simp [hw0]⟩
  obtain ⟨r, hr, hzr⟩ := hz (ε / w) (div_ne_zero hε hw0)
  have h1 : O.valuation ((z - r) * w) ≤ O.valuation ε := by
    rw [map_mul]
    calc O.valuation (z - r) * O.valuation w ≤ O.valuation (ε / w) * O.valuation w :=
          mul_le_mul_left hzr _
      _ = O.valuation ε := by
          rw [← map_mul, div_mul_cancel₀ _ hw0]
  by_cases hr0 : r = 0
  · refine ⟨0, T.zero_mem, ?_⟩
    rw [sub_zero]
    rw [hr0, sub_zero] at h1
    exact h1
  obtain ⟨s, hs, hws⟩ := hw (ε / r) (div_ne_zero hε hr0)
  refine ⟨r * s, T.mul_mem hr hs, ?_⟩
  have : z * w - r * s = (z - r) * w + r * (w - s) := by ring
  rw [this]
  refine O.valuation.map_add_le h1 ?_
  rw [map_mul]
  calc O.valuation r * O.valuation (w - s) ≤ O.valuation r * O.valuation (ε / r) :=
        mul_le_mul_right hws _
    _ = O.valuation ε := by rw [← map_mul, mul_div_cancel₀ _ hr0]

theorem IsDenseIn.inv {T : Set N} (hπ : ∃ π : N, π ≠ 0 ∧ O.valuation π < 1)
    (hinv : ∀ r ∈ T, r ≠ 0 → IsDenseIn O T r⁻¹) {z : N} (hz : IsDenseIn O T z) :
    IsDenseIn O T z⁻¹ := by
  by_cases hz0 : z = 0
  · subst hz0; rw [inv_zero]; exact hz
  obtain ⟨π, hπ0, hπ1⟩ := hπ
  intro ε hε
  have key : ∀ δ : N, δ ≠ 0 → O.valuation δ ≤ O.valuation (ε * z * z) →
      O.valuation δ ≤ O.valuation (z * π) → ∃ r ∈ T, O.valuation (z⁻¹ - r) ≤ O.valuation ε := by
    intro δ hδ h1 h2
    obtain ⟨r, hr, hzr⟩ := hz δ hδ
    have hvz : O.valuation z ≠ 0 := (_root_.map_ne_zero _).2 hz0
    have hlt : O.valuation (z - r) < O.valuation z := by
      refine lt_of_le_of_lt (hzr.trans h2) ?_
      rw [map_mul]
      calc O.valuation z * O.valuation π < O.valuation z * 1 :=
            mul_lt_mul_of_pos_left hπ1 (pos_iff_ne_zero.2 hvz)
        _ = O.valuation z := mul_one _
    have hvr : O.valuation r = O.valuation z := by
      have : r = z - (z - r) := by ring
      rw [this, Valuation.map_sub_eq_of_lt_left _ hlt]
    have hr0 : r ≠ 0 := by
      intro h; rw [h, map_zero] at hvr; exact hvz hvr.symm
    obtain ⟨r', hr', hrr'⟩ := hinv r hr hr0 ε hε
    refine ⟨r', hr', ?_⟩
    have : z⁻¹ - r' = (r - z) / (z * r) + (r⁻¹ - r') := by
      field_simp
      ring
    rw [this]
    refine O.valuation.map_add_le ?_ hrr'
    rw [map_div₀, map_mul, hvr, ← Valuation.map_neg, neg_sub]
    rw [div_le_iff₀ (pos_iff_ne_zero.2 (mul_ne_zero hvz hvz))]
    refine (hzr.trans h1).trans_eq ?_
    rw [map_mul, map_mul, mul_assoc]
  rcases le_total (O.valuation (ε * z * z)) (O.valuation (z * π)) with h | h
  · exact key _ (mul_ne_zero (mul_ne_zero hε hz0) hz0) le_rfl h
  · exact key _ (mul_ne_zero hz0 hπ0) h le_rfl

variable (O) in
/-- The closure of a subring `T` is a subfield, provided `v` is nontrivial and inverses of
nonzero elements of `T` are limits of elements of `T`. -/
def denseSubfield (T : Subring N) (hπ : ∃ π : N, π ≠ 0 ∧ O.valuation π < 1)
    (hinv : ∀ r ∈ T, r ≠ 0 → IsDenseIn O T r⁻¹) : Subfield N where
  carrier := {z | IsDenseIn O T z}
  zero_mem' := isDenseIn_of_mem T.zero_mem
  one_mem' := isDenseIn_of_mem T.one_mem
  add_mem' := fun hz hw => IsDenseIn.add (T := T.toAddSubgroup) hz hw
  neg_mem' := fun hz => IsDenseIn.neg (T := T.toAddSubgroup) hz
  mul_mem' := fun hz hw => IsDenseIn.mul hz hw
  inv_mem' := fun _ hz => IsDenseIn.inv hπ hinv hz

theorem mem_denseSubfield {T : Subring N} {hπ : ∃ π : N, π ≠ 0 ∧ O.valuation π < 1}
    {hinv : ∀ r ∈ T, r ≠ 0 → IsDenseIn O T r⁻¹} {z : N} :
    z ∈ denseSubfield O T hπ hinv ↔ IsDenseIn O T z := Iff.rfl

/-- In a complete rank-one `O`, powers of an element of `𝔪` become arbitrarily small. -/
theorem RankOneData.exists_pow_le {ϖ : N} (D : RankOneData O ϖ) {t : N}
    (ht : O.valuation t < 1) {y : N} (hy : y ≠ 0) : ∃ m : ℕ, O.valuation t ^ m ≤ O.valuation y := by
  by_cases hyO : y ∈ O
  · have htO : t ∈ O := (O.valuation_le_one_iff t).1 ht.le
    obtain ⟨m, s, hs, hms⟩ := D.exists_pow_eq_mul htO (O.mem_nonunits_iff.2 ht) hyO hy
    refine ⟨m, ?_⟩
    rw [← map_pow, hms, map_mul]
    calc O.valuation y * O.valuation s ≤ O.valuation y * 1 :=
          mul_le_mul_right ((O.valuation_le_one_iff s).2 hs) _
      _ = _ := mul_one _
  · refine ⟨0, ?_⟩
    rw [pow_zero]
    rw [← O.valuation_le_one_iff, not_le] at hyO
    exact hyO.le

/-- **Kuhlmann 2010, Lemma 4.9 (inverse step).**  Let `T` be a subring such that every nonzero
`r ∈ T` is `c · r₁` with `c, c⁻¹ ∈ T` and `v r₁ = 1`, and units of `T` have inverses modulo `𝔪`
in `T`.  Then inverses of nonzero elements of `T` are limits of elements of `T` (geometric
series). -/
theorem isDenseIn_inv_of_residue {ϖ : N} (D : RankOneData O ϖ) (T : Subring N)
    (hval : ∀ r ∈ T, r ≠ 0 → ∃ c ∈ T, c ≠ 0 ∧ c⁻¹ ∈ T ∧ O.valuation (r * c⁻¹) = 1)
    (hlift : ∀ r ∈ T, O.valuation r = 1 → ∃ ℓ ∈ T, O.valuation (r * ℓ - 1) < 1) :
    ∀ r ∈ T, r ≠ 0 → IsDenseIn O T r⁻¹ := by
  intro r hr hr0 ε hε
  obtain ⟨c, hc, hc0, hci, hrc⟩ := hval r hr hr0
  obtain ⟨ℓ, hℓ, hℓ1⟩ := hlift _ (T.mul_mem hr hci) hrc
  set t := 1 - r * c⁻¹ * ℓ with ht
  have htT : t ∈ T := T.sub_mem T.one_mem (T.mul_mem (T.mul_mem hr hci) hℓ)
  have htv : O.valuation t < 1 := by
    rw [ht, ← Valuation.map_neg, neg_sub]; exact hℓ1
  have h1t : O.valuation (1 - t) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_left _ (by rw [map_one]; exact htv), map_one]
  have h1t0 : 1 - t ≠ 0 := by
    intro h; rw [h, map_zero] at h1t; exact zero_ne_one h1t
  have hℓv : O.valuation ℓ = 1 := by
    have : 1 - t = r * c⁻¹ * ℓ := by rw [ht]; ring
    rw [this, map_mul, hrc, one_mul] at h1t
    exact h1t
  obtain ⟨m, hm⟩ := D.exists_pow_le htv (mul_ne_zero hε hc0)
  refine ⟨c⁻¹ * ℓ * ∑ j ∈ Finset.range m, t ^ j,
    T.mul_mem (T.mul_mem hci hℓ) (T.sum_mem fun j _ => T.pow_mem htT j), ?_⟩
  have hg := mul_neg_geom_sum t m
  have hrinv : r⁻¹ = c⁻¹ * ℓ * (1 - t)⁻¹ := by
    have : 1 - t = r * c⁻¹ * ℓ := by rw [ht]; ring
    rw [this]
    have hℓ0 : ℓ ≠ 0 := by intro h; rw [h, map_zero] at hℓv; exact zero_ne_one hℓv
    field_simp
  have : r⁻¹ - c⁻¹ * ℓ * ∑ j ∈ Finset.range m, t ^ j = c⁻¹ * ℓ * (1 - t)⁻¹ * t ^ m := by
    rw [hrinv]
    have : t ^ m = 1 - (1 - t) * ∑ j ∈ Finset.range m, t ^ j := by rw [hg]; ring
    rw [this]
    field_simp
  rw [this, map_mul, map_mul, map_mul, map_inv₀, map_inv₀, h1t, hℓv, inv_one, mul_one,
    mul_one, map_pow]
  have hvc : O.valuation c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 hvc)]
  rw [map_mul] at hm
  rwa [mul_comm]

variable (O) in
/-- **`𝔪 ⊆ ℘(N)`** for complete rank-one `O` in characteristic `p` (Hensel's lemma applied to
`X^p - X - m` at `0`). -/
theorem exists_pow_sub_self_eq (hO : IsRankOneComplete O) (p : ℕ) [hp : Fact p.Prime]
    {m : N} (hm : O.valuation m < 1) : ∃ y ∈ O, y ^ p - y = m := by
  have := henselianLocalRing_of_isRankOneComplete O hO
  have hmO : m ∈ O := (O.valuation_le_one_iff m).1 hm.le
  let m' : O := ⟨m, hmO⟩
  let f : O[X] := X ^ p - X - C m'
  have hp1 : 1 < p := hp.out.one_lt
  have hf : f.Monic := by
    simp only [f, sub_sub]
    exact (monic_X_pow p).sub_of_left (by
      rw [degree_X_pow]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · rw [degree_X]; exact_mod_cast hp1
      · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hp.out.pos))
  have h1 : f.eval 0 ∈ maximalIdeal O := by
    simp only [f, eval_sub, eval_pow, eval_X, eval_C, zero_pow hp.out.ne_zero, sub_zero,
      zero_sub, neg_mem_iff]
    exact (O.valuation_lt_one_iff m').2 hm
  have h2 : IsUnit (f.derivative.eval 0) := by
    simp [f, derivative_X_pow, zero_pow (Nat.sub_ne_zero_of_lt hp1)]
  obtain ⟨a, ha, -⟩ := HenselianLocalRing.is_henselian f hf 0 h1 h2
  refine ⟨a, a.property, ?_⟩
  have := congrArg Subtype.val ha.eq_zero
  simp only [f, eval_sub, eval_pow, eval_X, eval_C] at this
  push_cast at this
  rw [sub_eq_zero] at this
  exact this

end Valuation

section Extension

variable {N : Type u} [Field N] {O : ValuationSubring N} {E : Type u} [Field E] [Algebra N E]

theorem valuation_algebraMap_le_one_iff {W : ValuationSubring E}
    (hW : W.comap (algebraMap N E) = O) {x : N} :
    W.valuation (algebraMap N E x) ≤ 1 ↔ O.valuation x ≤ 1 := by
  rw [W.valuation_le_one_iff, O.valuation_le_one_iff, algebraMap_mem_iff W hW]

theorem valuation_algebraMap_lt_one_iff {W : ValuationSubring E}
    (hW : W.comap (algebraMap N E) = O) {x : N} :
    W.valuation (algebraMap N E x) < 1 ↔ O.valuation x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' : algebraMap N E x ≠ 0 := (_root_.map_ne_zero _).2 hx
  have key : ∀ {F : Type u} [Field F] (A : ValuationSubring F) {y : F}, y ≠ 0 →
      (A.valuation y < 1 ↔ y⁻¹ ∉ A) := by
    intro F _ A y hy
    rw [← A.valuation_le_one_iff, map_inv₀,
      inv_le_one₀ (pos_iff_ne_zero.2 ((_root_.map_ne_zero _).2 hy)), not_le]
  rw [key W hx', key O hx, ← map_inv₀, algebraMap_mem_iff W hW]

/-- The algebra map `O → W` of a valuation subring `W` lying over `O` is local. -/
theorem isLocalHom_of_comap {W : ValuationSubring E} (hW : W.comap (algebraMap N E) = O)
    [Algebra O W] (hOW : ∀ r : O, ((algebraMap O W r : W) : E) = algebraMap N E r) :
    IsLocalHom (algebraMap O W) := by
  refine ⟨fun r hr => ?_⟩
  rw [W.valuation_eq_one_iff, hOW] at hr
  rw [O.valuation_eq_one_iff]
  refine le_antisymm (O.valuation_le_one r) ?_
  rw [← not_lt, ← valuation_algebraMap_lt_one_iff hW, hr]
  exact lt_irrefl 1

/-- **Defectlessness from a residually generating element.**  If `θ ∈ W` and the powers
`1, θ, …, θ^{n-1}` (`n = [E : N]`) are residually independent over `O` (residue-free form),
then the integral closure of `O` in `E` is `⊕ O θⁱ`, in particular `E/N` is defectless. -/
theorem isDefectless_of_residually_independent (hO : IsRankOneComplete O)
    [FiniteDimensional N E] (W : ValuationSubring E) (hW : W.comap (algebraMap N E) = O)
    {θ : E} (hθ : θ ∈ W)
    (hres : ∀ c : Fin (Module.finrank N E) → N, (∀ i, O.valuation (c i) ≤ 1) →
      W.valuation (∑ i, algebraMap N E (c i) * θ ^ (i : ℕ)) < 1 → ∀ i, O.valuation (c i) < 1) :
    IsDefectless O E := by
  classical
  set n := Module.finrank N E
  obtain ⟨ϖ, D⟩ := exists_rankOneData hO
  -- valuation independence of the powers of `θ`
  have hGVI : ∀ c : Fin n → N, ∀ i, W.valuation (algebraMap N E (c i)) ≤
      W.valuation (∑ j, algebraMap N E (c j) * θ ^ (j : ℕ)) := by
    intro c i
    refine valuation_le_valuation_sum W (algebraMap N E).fieldRange Finset.univ
      (fun j : Fin n => θ ^ (j : ℕ)) ?_ (fun j => algebraMap N E (c j)) (fun j _ => ⟨c j, rfl⟩)
      i (Finset.mem_univ _)
    intro a ha hlt
    have hpre : ∀ j, ∃ d : N, algebraMap N E d = a j := fun j => (ha j (Finset.mem_univ _)).1
    choose d hd using hpre
    have := hres d (fun j => by
      rw [← valuation_algebraMap_le_one_iff hW, hd]; exact (ha j (Finset.mem_univ _)).2)
      (by simpa only [hd] using hlt)
    intro j _
    rw [← hd, valuation_algebraMap_lt_one_iff hW]
    exact this j
  have hli : LinearIndependent N (fun i : Fin n => θ ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := hGVI g i
    have hg' : ∑ j, algebraMap N E (g j) * θ ^ (j : ℕ) = 0 := by
      rw [← hg]; exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm
    rw [hg', map_zero, nonpos_iff_eq_zero, map_eq_zero, map_eq_zero_iff _ (algebraMap N E).injective]
      at h
    exact h
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by simp [n])
  let bas : Module.Basis (Fin n) N E := Module.Basis.mk hli hsp.ge
  have hbas : ∀ i, bas i = θ ^ (i : ℕ) := fun i => Module.Basis.mk_apply _ _ _
  let : Algebra O E := ((algebraMap N E).comp (algebraMap O N)).toAlgebra
  have : IsScalarTower O N E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hWint : ∀ x : E, x ∈ W ↔ IsIntegral O x := fun x => D.mem_iff_isIntegral O W hW
  let bO : Fin n → integralClosure O E := fun i => ⟨θ ^ (i : ℕ), (hWint _).1 (W.pow_mem hθ _)⟩
  have htop : Submodule.span O (Set.range bO) = ⊤ := by
    refine eq_top_iff.2 fun e _ => ?_
    have he : (e : E) ∈ W := (hWint _).2 e.property
    have hrepr := bas.sum_repr (e : E)
    set c := bas.repr (e : E)
    have hcO : ∀ i, c i ∈ O := by
      intro i
      rw [← O.valuation_le_one_iff, ← valuation_algebraMap_le_one_iff hW]
      refine (hGVI (fun j => c j) i).trans ?_
      have : ∑ j, algebraMap N E (c j) * θ ^ (j : ℕ) = e := by
        rw [← hrepr]
        exact Finset.sum_congr rfl fun j _ => by rw [hbas, Algebra.smul_def]
      rw [this]
      exact (W.valuation_le_one_iff _).2 he
    have : e = ∑ i, (⟨c i, hcO i⟩ : O) • bO i := by
      apply Subtype.ext
      rw [← hrepr, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hbas, Subalgebra.coe_smul, Algebra.smul_def, Algebra.smul_def]
      rfl
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact Module.finite_def.2 ⟨Finset.univ.image bO, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact htop⟩

/-- Residual independence of the powers of `θ` from the degree of its residue. -/
theorem residually_independent_of_minpoly {W : ValuationSubring E} [Algebra O W]
    (hOW : ∀ r : O, ((algebraMap O W r : W) : E) = algebraMap N E r) [IsLocalHom (algebraMap O W)]
    {θ : E} (hθ : θ ∈ W) {n : ℕ}
    (hdeg : n ≤ (minpoly (ResidueField O) (residue W ⟨θ, hθ⟩)).natDegree) :
    ∀ c : Fin n → N, (∀ i, O.valuation (c i) ≤ 1) →
      W.valuation (∑ i, algebraMap N E (c i) * θ ^ (i : ℕ)) < 1 → ∀ i, O.valuation (c i) < 1 := by
  classical
  intro c hc hlt i
  let c' : Fin n → O := fun j => ⟨c j, (O.valuation_le_one_iff _).1 (hc j)⟩
  let θ' : W := ⟨θ, hθ⟩
  change n ≤ (minpoly (ResidueField O) (residue W θ')).natDegree at hdeg
  set g : (ResidueField O)[X] := ∑ j, C (residue O (c' j)) * X ^ (j : ℕ) with hg
  have hsumW : (∑ j, algebraMap O W (c' j) * θ' ^ (j : ℕ) : W) ∈ maximalIdeal W := by
    rw [W.valuation_lt_one_iff]
    convert hlt using 2
    push_cast
    exact Finset.sum_congr rfl fun j _ => by rw [hOW]
  have hroot : aeval (residue W θ') g = 0 := by
    rw [← (residue_eq_zero_iff _).2 hsumW]
    simp [hg, map_sum, map_mul, map_pow, ← IsLocalRing.ResidueField.algebraMap_residue]
  have hg0 : g = 0 := by
    by_contra hne
    have hint : IsIntegral (ResidueField O) (residue W θ') := by
      by_contra hni
      have h0 := minpoly.eq_zero hni
      rw [h0, natDegree_zero] at hdeg
      exact absurd i.isLt (by omega)
    have h1 : (minpoly (ResidueField O) (residue W θ')).natDegree ≤ g.natDegree :=
      natDegree_le_natDegree (minpoly.degree_le_of_ne_zero (ResidueField O) _ hne hroot)
    have h2 : g.natDegree < n := by
      rw [hg]
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := n - 1) fun j _ => ?_) ?_
      · refine (natDegree_C_mul_le _ _).trans ?_
        rw [natDegree_X_pow]; have := j.isLt; omega
      · have := i.isLt; omega
    omega
  have hcoef : g.coeff i = residue O (c' i) := by
    rw [hg, finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [ite_eq_right]
      exact fun h => hji (Fin.ext h.symm)
    · simp
  rw [hg0, coeff_zero, eq_comm, residue_eq_zero_iff, O.valuation_lt_one_iff] at hcoef
  exact hcoef

end Extension

end DartLean
