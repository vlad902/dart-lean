module

public import Mathlib.Combinatorics.Matroid.Init
public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic

@[expose] public section

universe u v

open Polynomial

namespace DartLean

/-! # Intersections of directed families of subfields (Stacks 07P3 / 07P4)

This file develops the field-theoretic input to Stacks
[07PH](https://stacks.math.columbia.edu/tag/07PH) that is missing from
`DartLean/Slop/CommutativeAlgebra/DerivationExistence.lean`: the fact that a suitable directed family of subfields
`K_α` of a field `K` of characteristic `p` with `⋂ K_α = K₀` stays "co-intersecting" after a finite
field extension, i.e. `⋂ (L ^ p · K_α) = L ^ p · K₀` (Stacks
[07P4](https://stacks.math.columbia.edu/tag/07P4)(2)).
-/

namespace SubfieldFamily

variable {L : Type u} [Field L] {ι : Type v}

/-- The hypotheses of Stacks [07P4](https://stacks.math.columbia.edu/tag/07P4) on a family of
subfields: it is nonempty, downward directed, every member contains `K₀`, and the intersection of
the family is exactly `K₀`. -/
structure IsDirectedInter (E : ι → Subfield L) (K₀ : Subfield L) : Prop where
  nonempty : Nonempty ι
  directed : ∀ a b, ∃ c, E c ≤ E a ∧ E c ≤ E b
  le : ∀ a, K₀ ≤ E a
  inter_le : ∀ x : L, (∀ a, x ∈ E a) → x ∈ K₀

/-- **Stacks [07P3](https://stacks.math.columbia.edu/tag/07P3)** in the form we need: if a
`L`-subspace `V` of `L ^ n` contains a nonzero vector with coordinates in `E a` for every `a`, then
it contains a nonzero vector with coordinates in the intersection `K₀`.

The proof picks the least `s` such that for every `a` there is a nonzero witness supported in the
first `s` coordinates; minimality produces an index `a₀` for which the witnesses are unique after
normalising the `s`-th coordinate to `1`, and uniqueness forces that single vector to have all its
coordinates in every `E a`. -/
theorem exists_ne_zero_mem_of_forall {E : ι → Subfield L} {K₀ : Subfield L}
    (h : IsDirectedInter E K₀) {n : ℕ} (V : Submodule L (Fin n → L))
    (hV : ∀ a, ∃ v, v ∈ V ∧ v ≠ 0 ∧ ∀ i, v i ∈ E a) :
    ∃ v, v ∈ V ∧ v ≠ 0 ∧ ∀ i, v i ∈ K₀ := by
  classical
  have hne := h.nonempty
  set P : ℕ → Prop := fun s => ∀ a, ∃ v, v ∈ V ∧ v ≠ 0 ∧ (∀ i, v i ∈ E a) ∧
    ∀ i : Fin n, s ≤ (i : ℕ) → v i = 0 with hPdef
  have hPn : P n := by
    intro a
    obtain ⟨v, hv, hv0, hvE⟩ := hV a
    exact ⟨v, hv, hv0, hvE, fun i hi => absurd i.isLt (by omega)⟩
  have hex : ∃ s, P s := ⟨n, hPn⟩
  set s₀ := Nat.find hex with hs₀def
  have hs₀ : P s₀ := Nat.find_spec hex
  have hs₀n : s₀ ≤ n := Nat.find_le hPn
  have hs₀pos : 0 < s₀ := by
    rcases Nat.eq_zero_or_pos s₀ with h0 | h0
    · exfalso
      obtain ⟨v, _, hv0, _, hsupp⟩ := hs₀ (Classical.arbitrary ι)
      exact hv0 (funext fun i => hsupp i (by omega))
    · exact h0
  have hnot : ¬ P (s₀ - 1) := Nat.find_min hex (by omega)
  rw [hPdef] at hnot
  push Not at hnot
  obtain ⟨a₀, ha₀⟩ := hnot
  have htlt : s₀ - 1 < n := by omega
  set t : Fin n := ⟨s₀ - 1, htlt⟩ with htdef
  have htval : (t : ℕ) = s₀ - 1 := rfl
  -- Uniqueness of normalised witnesses over `a₀`.
  have huniq : ∀ w₁ w₂ : Fin n → L, w₁ ∈ V → w₂ ∈ V → (∀ i, w₁ i ∈ E a₀) → (∀ i, w₂ i ∈ E a₀) →
      w₁ t = w₂ t → (∀ i : Fin n, (t : ℕ) < (i : ℕ) → w₁ i = 0) →
      (∀ i : Fin n, (t : ℕ) < (i : ℕ) → w₂ i = 0) → w₁ = w₂ := by
    intro w₁ w₂ h1 h2 he1 he2 ht hz1 hz2
    by_contra hne'
    have hd : w₁ - w₂ ∈ V := V.sub_mem h1 h2
    obtain ⟨i, hi1, hi2⟩ := ha₀ (w₁ - w₂) hd (sub_ne_zero.mpr hne')
      (fun i => Subfield.sub_mem _ (he1 i) (he2 i))
    apply hi2
    rcases eq_or_lt_of_le (show (t : ℕ) ≤ (i : ℕ) by omega) with heq | hlt
    · have : i = t := Fin.ext heq.symm
      simp [this, ht]
    · simp [Pi.sub_apply, hz1 i hlt, hz2 i hlt]
  -- Normalised witnesses exist for every `a` below `a₀`.
  have key : ∀ a, E a ≤ E a₀ → ∃ w : Fin n → L, w ∈ V ∧ (∀ i, w i ∈ E a) ∧ w t = 1 ∧
      ∀ i : Fin n, (t : ℕ) < (i : ℕ) → w i = 0 := by
    intro a hle
    obtain ⟨v, hv, hv0, hvE, hsupp⟩ := hs₀ a
    have hsupp' : ∀ i : Fin n, (t : ℕ) < (i : ℕ) → v i = 0 := by
      intro i hi; exact hsupp i (by omega)
    have hvt : v t ≠ 0 := by
      obtain ⟨i, hi1, hi2⟩ := ha₀ v hv hv0 (fun i => hle (hvE i))
      rcases eq_or_lt_of_le (show (t : ℕ) ≤ (i : ℕ) by omega) with heq | hlt
      · have : i = t := Fin.ext heq.symm
        rwa [this] at hi2
      · exact absurd (hsupp' i hlt) hi2
    refine ⟨(v t)⁻¹ • v, V.smul_mem _ hv, ?_, ?_, ?_⟩
    · intro i
      exact Subfield.mul_mem _ (Subfield.inv_mem _ (hvE t)) (hvE i)
    · simp [inv_mul_cancel₀ hvt]
    · intro i hi; simp [hsupp' i hi]
  obtain ⟨a₁, ha₁, -⟩ := h.directed a₀ a₀
  obtain ⟨w, hwV, hwE, hwt, hwsupp⟩ := key a₁ ha₁
  refine ⟨w, hwV, fun hw0 => one_ne_zero (hwt ▸ (by rw [hw0]; rfl : w t = (0 : L))), fun i => ?_⟩
  refine h.inter_le _ fun a => ?_
  obtain ⟨cix, hc1, hc2⟩ := h.directed a a₀
  obtain ⟨w', hw'V, hw'E, hw't, hw'supp⟩ := key cix hc2
  have : w' = w :=
    huniq w' w hw'V hwV (fun i => hc2 (hw'E i)) (fun i => ha₁ (hwE i))
      (by rw [hw't, hwt]) hw'supp hwsupp
  rw [← this]
  exact hc1 (hw'E i)

/-- The form of Stacks [07P3](https://stacks.math.columbia.edu/tag/07P3) we use downstream: if
`c₀, …, c_{m-1}` are linearly independent over the intersection `K₀` and `z` lies in the
`E a`-span of the `c i` for every `a`, then `z` lies in their `K₀`-span. -/
theorem exists_coeff_mem_of_forall {E : ι → Subfield L} {K₀ : Subfield L}
    (h : IsDirectedInter E K₀) {m : ℕ} (c : Fin m → L)
    (hc : ∀ g : Fin m → L, (∀ i, g i ∈ K₀) → ∑ i, g i * c i = 0 → ∀ i, g i = 0)
    {z : L} (hz : ∀ a, ∃ g : Fin m → L, (∀ i, g i ∈ E a) ∧ ∑ i, g i * c i = z) :
    ∃ g : Fin m → L, (∀ i, g i ∈ K₀) ∧ ∑ i, g i * c i = z := by
  classical
  set V : Submodule L (Fin (m + 1) → L) :=
    { carrier := {v | ∑ i : Fin m, v i.castSucc * c i = v (Fin.last m) * z}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, Pi.add_apply, add_mul] at ha hb ⊢
        rw [Finset.sum_add_distrib, ha, hb]
      smul_mem' := by
        intro r a ha
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_assoc] at ha ⊢
        rw [← Finset.mul_sum, ha] } with hVdef
  have hVmem : ∀ v : Fin (m + 1) → L,
      v ∈ V ↔ ∑ i : Fin m, v i.castSucc * c i = v (Fin.last m) * z := fun v => Iff.rfl
  have hwit : ∀ a, ∃ v, v ∈ V ∧ v ≠ 0 ∧ ∀ i, v i ∈ E a := by
    intro a
    obtain ⟨g, hgE, hgz⟩ := hz a
    set v : Fin (m + 1) → L := fun j => if h : (j : ℕ) < m then g ⟨j, h⟩ else 1 with hvdef
    have hvcast : ∀ i : Fin m, v i.castSucc = g i := by
      intro i
      simp only [hvdef, Fin.val_castSucc, dite_eq_left i.isLt]
    have hvlast : v (Fin.last m) = 1 := by
      simp only [hvdef, Fin.val_last, lt_irrefl, dite_eq_right, not_false_iff]
    refine ⟨v, ?_, ?_, ?_⟩
    · rw [hVmem, hvlast, one_mul, ← hgz]
      exact Finset.sum_congr rfl fun i _ => by rw [hvcast]
    · intro h0
      have : v (Fin.last m) = 0 := by rw [h0]; rfl
      rw [hvlast] at this
      exact one_ne_zero this
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · rw [hvcast]; exact hgE j
      · rw [hvlast]; exact one_mem _
  obtain ⟨v, hvV, hv0, hvK⟩ := exists_ne_zero_mem_of_forall h V hwit
  rw [hVmem] at hvV
  by_cases hb : v (Fin.last m) = 0
  · exfalso
    have hzero := hc (fun i => v i.castSucc) (fun i => hvK _) (by rw [hvV, hb, zero_mul])
    refine hv0 (funext fun i => ?_)
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact hzero j
    · exact hb
  · refine ⟨fun i => v i.castSucc / v (Fin.last m), fun i => div_mem (hvK _) (hvK _), ?_⟩
    have hsum : ∑ i : Fin m, v i.castSucc / v (Fin.last m) * c i
        = (v (Fin.last m))⁻¹ * ∑ i : Fin m, v i.castSucc * c i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [hsum, hvV]
    field_simp

section SpanCoeff

variable {L : Type u} [Field L]

theorem subfield_smul_def (F : Subfield L) (c : ↥F) (x : L) : c • x = (c : L) * x := rfl

/-- Elementary description of the `F`-linear span of a finite family `u` inside `L`. -/
def spanCoeff (F : Subfield L) {m : ℕ} (u : Fin m → L) : Set L :=
  {z | ∃ g : Fin m → L, (∀ i, g i ∈ F) ∧ ∑ i, g i * u i = z}

theorem mem_spanCoeff_iff (F : Subfield L) {m : ℕ} (u : Fin m → L) (z : L) :
    z ∈ spanCoeff F u ↔ z ∈ Submodule.span ↥F (Set.range u) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨fun i => ⟨g i, hg i⟩, by simp [subfield_smul_def]⟩
  · rintro ⟨c, hc⟩
    exact ⟨fun i => (c i : L), fun i => (c i).property, by rw [← hc]; simp [subfield_smul_def]⟩

theorem spanCoeff_eq_coe_span (F : Subfield L) {m : ℕ} (u : Fin m → L) :
    spanCoeff F u = (Submodule.span ↥F (Set.range u) : Set L) :=
  Set.ext fun z => mem_spanCoeff_iff F u z

theorem mem_spanCoeff_of_mem (F : Subfield L) {m : ℕ} (u : Fin m → L) (i : Fin m) :
    u i ∈ spanCoeff F u := by
  rw [mem_spanCoeff_iff]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem smul_mem_spanCoeff {F : Subfield L} {m : ℕ} {u : Fin m → L} {c z : L} (hc : c ∈ F)
    (hz : z ∈ spanCoeff F u) : c * z ∈ spanCoeff F u := by
  rw [mem_spanCoeff_iff] at hz ⊢
  have := Submodule.smul_mem _ (⟨c, hc⟩ : ↥F) hz
  simpa [subfield_smul_def] using this

theorem add_mem_spanCoeff {F : Subfield L} {m : ℕ} {u : Fin m → L} {z w : L}
    (hz : z ∈ spanCoeff F u) (hw : w ∈ spanCoeff F u) : z + w ∈ spanCoeff F u := by
  rw [mem_spanCoeff_iff] at hz hw ⊢
  exact Submodule.add_mem _ hz hw

theorem zero_mem_spanCoeff (F : Subfield L) {m : ℕ} (u : Fin m → L) :
    (0 : L) ∈ spanCoeff F u := by
  rw [mem_spanCoeff_iff]; exact Submodule.zero_mem _

theorem neg_mem_spanCoeff {F : Subfield L} {m : ℕ} {u : Fin m → L} {z : L}
    (hz : z ∈ spanCoeff F u) : -z ∈ spanCoeff F u := by
  rw [mem_spanCoeff_iff] at hz ⊢; exact Submodule.neg_mem _ hz

theorem mul_mem_spanCoeff_of_gen {F : Subfield L} {m : ℕ} {u : Fin m → L}
    (hmul : ∀ i j, u i * u j ∈ spanCoeff F u) {z w : L}
    (hz : z ∈ spanCoeff F u) (hw : w ∈ spanCoeff F u) : z * w ∈ spanCoeff F u := by
  obtain ⟨g, hg, rfl⟩ := hz
  obtain ⟨h, hh, rfl⟩ := hw
  have : (∑ i, g i * u i) * ∑ j, h j * u j
      = ∑ i, ∑ j, (g i * h j) * (u i * u j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  refine Finset.sum_induction _ (fun z => z ∈ spanCoeff F u) (fun _ _ => add_mem_spanCoeff)
    (zero_mem_spanCoeff F u) fun i _ => ?_
  refine Finset.sum_induction _ (fun z => z ∈ spanCoeff F u) (fun _ _ => add_mem_spanCoeff)
    (zero_mem_spanCoeff F u) fun j _ => ?_
  exact smul_mem_spanCoeff (Subfield.mul_mem _ (hg i) (hh j)) (hmul i j)

theorem spanCoeff_subset {F : Subfield L} {m r : ℕ} {u : Fin m → L} {w : Fin r → L}
    (h : ∀ i, u i ∈ spanCoeff F w) : spanCoeff F u ⊆ spanCoeff F w := by
  intro z hz
  rw [mem_spanCoeff_iff] at hz ⊢
  refine Submodule.span_le.mpr ?_ hz
  rintro x ⟨i, rfl⟩
  exact (mem_spanCoeff_iff F w (u i)).mp (h i)

theorem spanCoeff_mono {F G : Subfield L} (hFG : F ≤ G) {m : ℕ} {u : Fin m → L} :
    spanCoeff F u ⊆ spanCoeff G u := by
  rintro z ⟨g, hg, rfl⟩
  exact ⟨g, fun i => hFG (hg i), rfl⟩

/-- A finite span is contained in any subfield containing the coefficients and the generators. -/
theorem spanCoeff_le {F G : Subfield L} (hFG : F ≤ G) {m : ℕ} {u : Fin m → L}
    (hu : ∀ i, u i ∈ G) : spanCoeff F u ⊆ (G : Set L) := by
  rintro z ⟨g, hg, rfl⟩
  exact sum_mem fun i _ => Subfield.mul_mem _ (hFG (hg i)) (hu i)

/-- Reindex a `spanCoeff` over an arbitrary finite index type by `Fin m`. -/
theorem exists_fin_reindex {ι : Type*} [Fintype ι] (F : Subfield L) (u : ι → L) :
    ∃ (m : ℕ) (v : Fin m → L),
      spanCoeff F v = {z | ∃ g : ι → L, (∀ i, g i ∈ F) ∧ ∑ i, g i * u i = z} := by
  classical
  set e := Fintype.equivFin ι with he
  refine ⟨Fintype.card ι, fun j => u (e.symm j), Set.ext fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨fun i => g (e i), fun i => hg _, ?_⟩
    exact (Fintype.sum_equiv e.symm _ _ fun j => by simp).symm
  · rintro ⟨g, hg, rfl⟩
    refine ⟨fun j => g (e.symm j), fun j => hg _, ?_⟩
    exact Fintype.sum_equiv e.symm _ _ fun j => by simp

/-- Replace a finite spanning family by a linearly independent one with the same span. -/
theorem exists_independent_spanCoeff (F : Subfield L) {m : ℕ} (u : Fin m → L) :
    ∃ (r : ℕ) (v : Fin r → L),
      (∀ g : Fin r → L, (∀ i, g i ∈ F) → ∑ i, g i * v i = 0 → ∀ i, g i = 0) ∧
      spanCoeff F v = spanCoeff F u := by
  classical
  set S : Submodule ↥F L := Submodule.span ↥F (Set.range u) with hSdef
  have hSfin : Module.Finite ↥F ↥S := by
    rw [hSdef]; exact Module.Finite.span_of_finite _ (Set.finite_range u)
  set b := Module.finBasis ↥F ↥S with hbdef
  refine ⟨Module.finrank ↥F ↥S, fun i => ((b i : ↥S) : L), ?_, ?_⟩
  · intro g hg hsum
    have hb := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => ⟨g i, hg i⟩) ?_
    · intro i
      have := hb i
      exact congrArg Subtype.val this
    · apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, subfield_smul_def,
        ZeroMemClass.coe_zero]
      exact hsum
  · rw [spanCoeff_eq_coe_span, spanCoeff_eq_coe_span]
    have himg : Set.range (fun i => ((b i : ↥S) : L)) = S.subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    have hspanS : Submodule.span ↥F (Set.range fun i => ((b i : ↥S) : L)) = S := by
      rw [himg, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    rw [hspanS, hSdef]

/-- A multiplicatively closed finite `F`-span containing `1` is a subfield. -/
theorem exists_subfield_spanCoeff {F : Subfield L} {m : ℕ} (u : Fin m → L)
    (hmul : ∀ i j, u i * u j ∈ spanCoeff F u) (hone : (1 : L) ∈ spanCoeff F u) :
    ∃ G : Subfield L, (G : Set L) = spanCoeff F u := by
  classical
  set S : Submodule ↥F L := Submodule.span ↥F (Set.range u) with hSdef
  have hSfin : Module.Finite ↥F ↥S := by
    rw [hSdef]
    exact Module.Finite.span_of_finite _ (Set.finite_range u)
  have hSmul : ∀ z ∈ S, ∀ w ∈ S, z * w ∈ S := by
    intro z hz w hw
    rw [← mem_spanCoeff_iff] at hz hw ⊢
    exact mul_mem_spanCoeff_of_gen hmul hz hw
  have hSone : (1 : L) ∈ S := by rw [← mem_spanCoeff_iff]; exact hone
  have hinv : ∀ z ∈ S, z⁻¹ ∈ S := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · let μ : ↥S →ₗ[↥F] ↥S :=
        { toFun := fun w => ⟨z * (w : L), hSmul z hz _ w.property⟩
          map_add' := by intro a b; apply Subtype.ext; simp [mul_add]
          map_smul' := by
            intro c a
            apply Subtype.ext
            simp only [subfield_smul_def, RingHom.id_apply, Submodule.coe_smul_of_tower]
            ring }
      have hinj : Function.Injective μ := by
        intro a b hab
        have h1 : z * (a : L) = z * (b : L) := congrArg Subtype.val hab
        exact Subtype.ext (mul_left_cancel₀ hz0 h1)
      have hsurj : Function.Surjective μ :=
        LinearMap.surjective_of_injective (f := μ) hinj
      obtain ⟨w, hw⟩ := hsurj ⟨1, hSone⟩
      have hzw : z * (w : L) = 1 := congrArg Subtype.val hw
      rw [inv_eq_of_mul_eq_one_right hzw]
      exact w.property
  refine ⟨{ carrier := (S : Set L)
            mul_mem' := fun {a b} ha hb => hSmul a ha b hb
            one_mem' := hSone
            add_mem' := fun {a b} ha hb => S.add_mem ha hb
            zero_mem' := S.zero_mem
            neg_mem' := fun {a} ha => S.neg_mem ha
            inv_mem' := hinv }, ?_⟩
  rw [spanCoeff_eq_coe_span]
  rfl

/-- **Stacks [07P4](https://stacks.math.columbia.edu/tag/07P4)(2)**, span form: if `z` lies in the
`E a`-span of a fixed finite family for every `a`, it lies in the `K₀`-span of that family.
No linear independence is assumed: an independent subfamily with the same span is extracted first. -/
theorem mem_spanCoeff_of_forall {ι : Type v} {E : ι → Subfield L} {K₀ : Subfield L}
    (h : IsDirectedInter E K₀) {m : ℕ} (c : Fin m → L)
    {z : L} (hz : ∀ a, z ∈ spanCoeff (E a) c) : z ∈ spanCoeff K₀ c := by
  obtain ⟨r, v, hind, hspan⟩ := exists_independent_spanCoeff K₀ c
  have hv : ∀ a, spanCoeff (E a) v = spanCoeff (E a) c := by
    intro a
    refine Set.Subset.antisymm (spanCoeff_subset fun i => ?_) (spanCoeff_subset fun i => ?_)
    · exact spanCoeff_mono (h.le a) (hspan ▸ mem_spanCoeff_of_mem K₀ v i)
    · refine spanCoeff_mono (h.le a) ?_
      rw [hspan]; exact mem_spanCoeff_of_mem K₀ c i
  have hzv : ∀ a, z ∈ spanCoeff (E a) v := fun a => (hv a) ▸ hz a
  rw [← hspan]
  exact exists_coeff_mem_of_forall h v hind (fun a => hzv a)

end SpanCoeff

end SubfieldFamily

end DartLean
