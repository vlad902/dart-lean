module

public import DartLean.Slop.Valuation.RaynaudGruson.MonomialFiltration
public import DartLean.Slop.Valuation.RaynaudGruson.Basic
public import Mathlib.Data.Finsupp.MonomialOrder

@[expose] public section

/-!
# Leading terms of a degree-compatible filtration over a field

For a field `κ`, a family `W d ⊆ (κ[σ]_{≤ d})^ι` of subspaces which is increasing and stable
under the variables (`x_j • W d ⊆ W (d+1)`) has, with respect to a fixed total order on
`ι × ℕ^σ` compatible with multiplication by monomials (a `MonomialOrder σ`, then the position),
leading-term sets `LT(W d)` forming a `MonomialFiltration` with `|LT(W d)| = dim W d`
(Gaussian elimination: elements with distinct leading terms are independent, and coordinates at
the leading terms are injective on `W d`). If the leading-term filtration is generated in
degree `≤ e`, then so is `W` itself: `W (d+1) ⊆ span (W d ∪ ⋃ⱼ xⱼ W d)` for `d ≥ e`, because
the right side `S` satisfies `LT(S) ⊇ LT(W d) ∪ ⋃ xⱼ LT(W d) = LT(W (d+1))`, hence
`dim S = dim W (d+1)`.

Exported:

* `exists_forall_le_span_of_finrank_eq`: **uniform generation degree over all fields.** For a
  fixed `g`, there is `e` such that for every field `κ` and every such `W` with
  `dim W d = g d`, `W` is generated in degrees `≤ e`. (From
  `MonomialFiltration.exists_forall_generatedIn`.)
-/

universe u

namespace DartLean

section Abstract

variable {κ : Type*} [Field κ] {E : Type*} [AddCommGroup E] [Module κ E] {Y : Type*}
  [LinearOrder Y] (c : E →ₗ[κ] (Y → κ))

/-- `y` is the leading index of `w`: the largest index where the coordinates of `w` are
nonzero. -/
def IsLead (w : E) (y : Y) : Prop :=
  c w y ≠ 0 ∧ ∀ y', c w y' ≠ 0 → y' ≤ y

/-- The leading indices of the nonzero elements of `W`. -/
def leads (W : Submodule κ E) : Set Y :=
  {y | ∃ w ∈ W, IsLead c w y}

variable {c}

lemma IsLead.unique {w : E} {y y' : Y} (h : IsLead c w y) (h' : IsLead c w y') : y = y' :=
  le_antisymm (h'.2 _ h.1) (h.2 _ h'.1)

lemma exists_isLead (hfin : ∀ w, (Function.support (c w)).Finite) {w : E} (hw : c w ≠ 0) :
    ∃ y, IsLead c w y := by
  have hne : (hfin w).toFinset.Nonempty := by
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hw
    exact ⟨y, by simpa using hy⟩
  obtain ⟨y, hy, hmax⟩ := (hfin w).toFinset.exists_max_image id hne
  exact ⟨y, by simpa using hy, fun y' hy' => hmax y' (by simpa using hy')⟩

lemma leads_mono {W W' : Submodule κ E} (h : W ≤ W') : leads c W ⊆ leads c W' :=
  fun _ ⟨w, hw, hl⟩ => ⟨w, h hw, hl⟩

/-- Elements with distinct leading indices are linearly independent. -/
lemma linearIndependent_of_isLead {s : Set Y} (b : s → E) (hb : ∀ y : s, IsLead c (b y) y) :
    LinearIndependent κ b := by
  classical
  rw [linearIndependent_iff']
  intro t g hg i hi
  by_contra hgi
  set t' := t.filter fun j => g j ≠ 0
  have hne : t'.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  obtain ⟨j₀, hj₀, hmax⟩ := t'.exists_max_image (fun j : s => (j : Y)) hne
  have hsum := congrArg (fun v => c v (j₀ : Y)) hg
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_zero,
    Pi.zero_apply] at hsum
  rw [Finset.sum_eq_single j₀] at hsum
  · exact (mul_ne_zero (Finset.mem_filter.mp hj₀).2 (hb j₀).1) hsum
  · intro j hj hjj₀
    by_cases hgj : g j = 0
    · simp [hgj]
    · have hle : (j : Y) ≤ j₀ := hmax j (Finset.mem_filter.mpr ⟨hj, hgj⟩)
      have hlt : (j : Y) < j₀ := lt_of_le_of_ne hle fun h => hjj₀ (Subtype.ext h)
      have : c (b j) j₀ = 0 := by
        by_contra h0
        exact absurd ((hb j).2 _ h0) (not_le.mpr hlt)
      simp [this]
  · intro h; exact absurd (Finset.mem_filter.mp hj₀).1 h

/-- **Gaussian elimination count.** For `c` injective with finite supports, the number of
leading indices of a finite-dimensional subspace is its dimension. -/
theorem leads_finite_and_ncard (hinj : Function.Injective c)
    (hfin : ∀ w, (Function.support (c w)).Finite) (W : Submodule κ E) [FiniteDimensional κ W] :
    (leads c W).Finite ∧ (leads c W).ncard = Module.finrank κ W := by
  classical
  have hw : ∀ y : leads c W, ∃ w : W, IsLead c (w : E) y := fun y => by
    obtain ⟨w, hw, hl⟩ := y.property
    exact ⟨⟨w, hw⟩, hl⟩
  choose b hb using hw
  have hli : LinearIndependent κ b := by
    have := linearIndependent_of_isLead (c := c) (s := leads c W) (fun y => (b y : E)) hb
    exact LinearIndependent.of_comp W.subtype this
  have hfinite : Finite (leads c W) := LinearIndependent.finite hli
  have := Fintype.ofFinite (leads c W)
  refine ⟨Set.toFinite _, ?_⟩
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  refine le_antisymm (LinearIndependent.fintype_card_le_finrank hli) ?_
  -- coordinates at the leading indices are injective on `W`
  let φ : W →ₗ[κ] (leads c W → κ) :=
    (LinearMap.funLeft κ κ (fun y : leads c W => (y : Y))) ∘ₗ c ∘ₗ W.subtype
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw0
    by_contra hne
    have hcw : c w ≠ 0 := fun h => hne (Subtype.ext (hinj (by simpa using h)))
    obtain ⟨y, hy⟩ := exists_isLead hfin hcw
    have := congrFun hw0 ⟨y, w, w.property, hy⟩
    exact hy.1 (by simpa [φ, LinearMap.funLeft] using this)
  have := LinearMap.finrank_le_finrank_of_injective hφ
  rwa [Module.finrank_fintype_fun_eq_card] at this

/-- A subspace of a finite-dimensional `W'` with at least the leading indices of `W'` is `W'`. -/
theorem eq_of_leads_subset (hinj : Function.Injective c)
    (hfin : ∀ w, (Function.support (c w)).Finite) {S W' : Submodule κ E}
    [FiniteDimensional κ W'] (hle : S ≤ W') (hlead : leads c W' ⊆ leads c S) : S = W' := by
  have : FiniteDimensional κ S := Submodule.finiteDimensional_of_le hle
  have h1 := leads_finite_and_ncard hinj hfin S
  have h2 := leads_finite_and_ncard hinj hfin W'
  have hEq : leads c S = leads c W' := le_antisymm (leads_mono hle) hlead
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [← h1.2, ← h2.2, hEq]

end Abstract

section Coeff

variable {κ : Type*} [Field κ] {σ ι : Type*} [LinearOrder ι] (m : MonomialOrder σ)

/-- Index set for coordinates of `κ[σ]^ι`: monomials (in the order `m`) then positions. -/
abbrev LeadIdx (m : MonomialOrder σ) (ι : Type*) [LinearOrder ι] : Type _ := Lex (m.syn × ι)

/-- The index of a position–monomial pair. -/
def leadIdxOf (p : ι × (σ →₀ ℕ)) : LeadIdx m ι := toLex (m.toSyn p.2, p.1)

lemma leadIdxOf_injective : Function.Injective (leadIdxOf (ι := ι) m) := by
  intro p q h
  simp only [leadIdxOf, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
  exact Prod.ext h.2 h.1

/-- The coordinates of a vector of polynomials. -/
noncomputable def coeffMap : (ι → MvPolynomial σ κ) →ₗ[κ] (LeadIdx m ι → κ) where
  toFun v y := (v (ofLex y).2).coeff (m.toSyn.symm (ofLex y).1)
  map_add' v w := by funext y; simp
  map_smul' a v := by funext y; simp

lemma coeffMap_leadIdxOf (v : ι → MvPolynomial σ κ) (p : ι × (σ →₀ ℕ)) :
    coeffMap m v (leadIdxOf m p) = (v p.1).coeff p.2 := by
  simp [coeffMap, leadIdxOf]

lemma leadIdxOf_surjective : Function.Surjective (leadIdxOf (ι := ι) m) := fun y =>
  ⟨((ofLex y).2, m.toSyn.symm (ofLex y).1), by simp [leadIdxOf]⟩

lemma coeffMap_injective : Function.Injective (coeffMap (κ := κ) (σ := σ) (ι := ι) m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  funext i
  ext α
  have := congrFun hv (leadIdxOf m (i, α))
  rw [coeffMap_leadIdxOf] at this
  simpa using this

lemma coeffMap_support_finite [Finite ι] (v : ι → MvPolynomial σ κ) :
    (Function.support (coeffMap m v)).Finite := by
  have : Function.support (coeffMap m v) ⊆
      ⋃ i, (fun α => leadIdxOf m (i, α)) '' ((v i).support : Set (σ →₀ ℕ)) := by
    intro y hy
    obtain ⟨p, rfl⟩ := leadIdxOf_surjective m y
    rw [Function.mem_support, coeffMap_leadIdxOf] at hy
    exact Set.mem_iUnion.mpr ⟨p.1, p.2, by simpa using hy, rfl⟩
  exact (Set.finite_iUnion fun i => ((v i).support.finite_toSet.image _)).subset this

/-- Multiplication by `x_j` on indices. -/
noncomputable def shiftIdx (j : σ) (y : LeadIdx m ι) : LeadIdx m ι :=
  toLex ((ofLex y).1 + m.toSyn (Finsupp.single j 1), (ofLex y).2)

lemma shiftIdx_leadIdxOf (j : σ) (p : ι × (σ →₀ ℕ)) :
    shiftIdx m j (leadIdxOf m p) = leadIdxOf m (monoShift j p) := by
  simp [shiftIdx, leadIdxOf, monoShift, map_add]

lemma shiftIdx_le_shiftIdx (j : σ) {y y' : LeadIdx m ι} (h : y ≤ y') :
    shiftIdx m j y ≤ shiftIdx m j y' := by
  rcases (Prod.Lex.le_iff).mp h with h | ⟨h1, h2⟩
  · exact (Prod.Lex.le_iff).mpr (Or.inl (by simpa [shiftIdx] using add_lt_add_right h (m.toSyn (Finsupp.single j 1))))
  · exact (Prod.Lex.le_iff).mpr (Or.inr ⟨by simp [shiftIdx, h1], by simpa [shiftIdx] using h2⟩)

lemma isLead_X_smul [Finite ι] (j : σ) {v : ι → MvPolynomial σ κ} {y : LeadIdx m ι}
    (h : IsLead (coeffMap m) v y) :
    IsLead (coeffMap m) ((MvPolynomial.X j : MvPolynomial σ κ) • v) (shiftIdx m j y) := by
  classical
  obtain ⟨p, rfl⟩ := leadIdxOf_surjective m y
  have hcoeff : ∀ q : ι × (σ →₀ ℕ),
      coeffMap m ((MvPolynomial.X j : MvPolynomial σ κ) • v) (leadIdxOf m (monoShift j q)) =
        coeffMap m v (leadIdxOf m q) := by
    intro q
    rw [coeffMap_leadIdxOf, coeffMap_leadIdxOf]
    simp only [monoShift, Pi.smul_apply, smul_eq_mul]
    rw [add_comm]
    exact MvPolynomial.coeff_X_mul _ _ _
  refine ⟨?_, fun y' hy' => ?_⟩
  · rw [shiftIdx_leadIdxOf, hcoeff]; exact h.1
  · obtain ⟨q, rfl⟩ := leadIdxOf_surjective m y'
    rw [coeffMap_leadIdxOf] at hy'
    have hq : q.2 ∈ ((MvPolynomial.X j : MvPolynomial σ κ) * v q.1).support :=
      MvPolynomial.mem_support_iff.mpr hy'
    rw [MvPolynomial.support_X_mul] at hq
    obtain ⟨α, hα, hαq⟩ := Finset.mem_map.mp hq
    have hq' : q = monoShift j (q.1, α) := by
      refine Prod.ext rfl ?_
      simp only [monoShift]
      rw [← hαq]
      simp [add_comm]
    rw [hq', ← shiftIdx_leadIdxOf]
    refine shiftIdx_le_shiftIdx m j (h.2 _ ?_)
    rw [coeffMap_leadIdxOf]
    exact MvPolynomial.mem_support_iff.mp hα

end Coeff

/-- Uniform generation degree of degree-compatible filtrations with a fixed Hilbert
function, over all fields at once. -/
theorem exists_forall_le_span_of_finrank_eq {σ ι : Type*} [Finite σ] [Finite ι] (g : ℕ → ℕ) :
    ∃ e, ∀ (κ : Type u) [Field κ] (W : ℕ → Submodule κ (ι → MvPolynomial σ κ)),
      (∀ d, W d ≤ degreeFiltration κ σ ι d) → (∀ d, W d ≤ W (d + 1)) →
      (∀ d (j : σ) v, v ∈ W d → (MvPolynomial.X j : MvPolynomial σ κ) • v ∈ W (d + 1)) →
      (∀ d, Module.finrank κ (W d) = g d) →
      ∀ d, e ≤ d → W (d + 1) ≤ Submodule.span κ
        ((W d : Set (ι → MvPolynomial σ κ)) ∪
          ⋃ j : σ, (fun v => (MvPolynomial.X j : MvPolynomial σ κ) • v) '' (W d)) := by
  classical
  obtain ⟨e, he⟩ := MonomialFiltration.exists_forall_generatedIn (σ := σ) (ι := ι) g
  refine ⟨e, fun κ _ W hdeg hmono hX hdim d hd => ?_⟩
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ι
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  let m : MonomialOrder σ := MonomialOrder.lex
  have hinj := coeffMap_injective (κ := κ) (σ := σ) (ι := ι) m
  have hfin := coeffMap_support_finite (κ := κ) (σ := σ) (ι := ι) m
  have hfd : ∀ d, FiniteDimensional κ (W d) := fun d =>
    have : FiniteDimensional κ (degreeFiltration κ σ ι d) :=
      Module.Finite.iff_fg.mpr (degreeFiltration_fg (k := κ) (σ := σ) (ι := ι) d)
    Submodule.finiteDimensional_of_le (hdeg d)
  let L : MonomialFiltration σ ι :=
    { set := fun d => leadIdxOf m ⁻¹' leads (coeffMap m) (W d)
      degree_le := fun d p hp => by
        obtain ⟨w, hw, hl⟩ := hp
        have h1 := hl.1
        rw [coeffMap_leadIdxOf] at h1
        have h2 := (mem_degreeFiltration.mp (hdeg d hw)) p.1
        rw [MvPolynomial.mem_restrictTotalDegree] at h2
        exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h1)).trans h2
      mono := fun d => Set.preimage_mono (leads_mono (hmono d))
      shift_mem := fun d j p hp => by
        obtain ⟨w, hw, hl⟩ := hp
        refine ⟨_, hX d j w hw, ?_⟩
        rw [← shiftIdx_leadIdxOf]
        exact isLead_X_smul m j hl }
  have hHF : ∀ d, (L.set d).ncard = g d := by
    intro d
    change (leadIdxOf m ⁻¹' leads (coeffMap m) (W d)).ncard = g d
    rw [Set.ncard_preimage_of_injective_subset_range (leadIdxOf_injective m)
      (by rw [(leadIdxOf_surjective m).range_eq]; exact Set.subset_univ _),
      (leads_finite_and_ncard hinj hfin (W d)).2, hdim]
  have hgen := he L hHF d hd
  set S := Submodule.span κ ((W d : Set (ι → MvPolynomial σ κ)) ∪
    ⋃ j : σ, (fun v => (MvPolynomial.X j : MvPolynomial σ κ) • v) '' (W d))
  have hSle : S ≤ W (d + 1) := by
    refine Submodule.span_le.mpr (Set.union_subset (fun v hv => hmono d hv) ?_)
    refine Set.iUnion_subset fun j => ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hX d j v hv
  have hWS : W d ≤ S := fun v hv => Submodule.subset_span (Or.inl hv)
  refine (eq_of_leads_subset hinj hfin hSle ?_).ge
  intro y hy
  obtain ⟨p, rfl⟩ := leadIdxOf_surjective m y
  rcases hgen hy with hp | hp
  · exact leads_mono hWS hp
  · obtain ⟨j, q, hq, hqp⟩ := Set.mem_iUnion.mp hp
    subst hqp
    obtain ⟨w, hw, hl⟩ := hq
    refine ⟨_, Submodule.subset_span (Or.inr (Set.mem_iUnion.mpr ⟨j, w, hw, rfl⟩)), ?_⟩
    rw [← shiftIdx_leadIdxOf]
    exact isLead_X_smul m j hl

end DartLean
