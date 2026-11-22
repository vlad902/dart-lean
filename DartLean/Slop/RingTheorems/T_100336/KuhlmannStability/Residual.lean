module

public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.EqualChar.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

@[expose] public section

/-!
# Residue-free residue degrees

Residue-field-free substitutes for `e f = n`.  `O` is a complete rank-one valuation subring of `X`
with
divisible value group, `Y/X` finite, `W` the extension of `O` to `Y`.

* `exists_basis_of_isDefectless` — if `Y/X` is defectless, `W` has an `O`-basis which is an
  `X`-basis of `Y` and is *residually independent* (a combination with integral coefficients lies
  in `𝔪_W` only if all coefficients lie in `𝔪_O`).
* `finrank_eq_one_of_residually_trivial` — a defectless extension in which every element of `W`
  is congruent modulo `𝔪_W` to an element of `O` (an *immediate* extension) is trivial.
-/

universe u

namespace DartLean

open IsLocalRing Polynomial

section Basis

variable {X Y : Type u} [Field X] [Field Y] [Algebra X Y] [FiniteDimensional X Y]
  {O : ValuationSubring X}

/-- **Residually independent basis of a defectless extension.** -/
theorem exists_basis_of_isDefectless (hO : IsRankOneComplete O) (hdiv : HasDivisibleValueGroup O)
    (W : ValuationSubring Y) (hW : W.comap (algebraMap X Y) = O) (h : IsDefectless O Y) :
    ∃ b : Fin (Module.finrank X Y) → Y, (∀ i, b i ∈ W) ∧
      (∀ w ∈ W, ∃ c : Fin (Module.finrank X Y) → X, (∀ i, c i ∈ O) ∧
        w = ∑ i, algebraMap X Y (c i) * b i) ∧ LinearIndependent X b ∧
      (∀ c : Fin (Module.finrank X Y) → X, (∀ i, c i ∈ O) →
        W.valuation (∑ i, algebraMap X Y (c i) * b i) < 1 → ∀ i, O.valuation (c i) < 1) := by
  classical
  obtain ⟨ϖ, D⟩ := exists_rankOneData hO
  let : Algebra O Y := ((algebraMap X Y).comp (algebraMap O X)).toAlgebra
  have : IsScalarTower O X Y := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hWiff : ∀ x : Y, x ∈ W ↔ IsIntegral O x := fun x => D.mem_iff_isIntegral O W hW
  have hfin : Module.Finite O (integralClosure O Y) := h
  obtain ⟨hfree, hrank⟩ := free_integralClosure_of_finite (O := O) (K := X) (L := Y)
  set k := Module.finrank X Y
  let B := Module.finBasisOfFinrankEq O (integralClosure O Y) hrank
  set b : Fin k → Y := fun i => (B i : Y) with hbdef
  have hbW : ∀ i, b i ∈ W := fun i => (hWiff _).2 (B i).property
  have hsmul : ∀ (r : O) (y : Y), r • y = algebraMap X Y r * y := fun r y => by
    rw [Algebra.smul_def]; rfl
  have hspan : ∀ w ∈ W, ∃ c : Fin k → X, (∀ i, c i ∈ O) ∧ w = ∑ i, algebraMap X Y (c i) * b i := by
    intro w hw
    set s : integralClosure O Y := ⟨w, (hWiff w).1 hw⟩
    refine ⟨fun i => (B.repr s i : X), fun i => (B.repr s i).property, ?_⟩
    have := congrArg Subtype.val (B.sum_repr s)
    rw [AddSubmonoidClass.coe_finsetSum] at this
    change (s : Y) = _
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Subalgebra.coe_smul, hsmul]
  have hli : LinearIndependent X b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨j, -, hgj, h, hh⟩ := exists_max_coeff O X Finset.univ g ⟨i₀, Finset.mem_univ _, hi₀⟩
    have hsum : ∑ i, h i • B i = 0 := by
      apply Subtype.val_injective
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
      have : ∑ i, ((h i • B i : integralClosure O Y) : Y) =
          (algebraMap X Y (g j))⁻¹ * ∑ i, g i • b i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Subalgebra.coe_smul, hsmul, Algebra.smul_def, ← hh i (Finset.mem_univ _), map_mul]
        have : algebraMap X Y (g j) ≠ 0 := (_root_.map_ne_zero _).2 hgj
        field_simp
        rfl
      rw [this, hg, mul_zero]
    have hhj := (Fintype.linearIndependent_iff.1 B.linearIndependent) h hsum j
    have := hh j (Finset.mem_univ _)
    rw [hhj, map_zero, zero_mul] at this
    exact hgj this.symm
  refine ⟨b, hbW, hspan, hli, fun c hc hlt => ?_⟩
  set z := ∑ i, algebraMap X Y (c i) * b i with hz
  by_cases hz0 : z = 0
  · have := (Fintype.linearIndependent_iff.1 hli) c (by
      rw [← hz0]; exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _)
    intro i; rw [this i, map_zero]; exact zero_lt_one
  obtain ⟨d, hd0, h1, h2⟩ := exists_eq_mul_unit_of_divisible O hdiv Y W hW z hz0
  have hd0' : algebraMap X Y d ≠ 0 := (_root_.map_ne_zero _).2 hd0
  have hdv : O.valuation d < 1 := by
    rw [← valuation_algebraMap_lt_one_iff hW]
    have : algebraMap X Y d = (algebraMap X Y d / z) * z := by field_simp
    rw [this, map_mul]
    calc W.valuation (algebraMap X Y d / z) * W.valuation z ≤ 1 * W.valuation z :=
          mul_le_mul_left ((W.valuation_le_one_iff _).2 h2) _
      _ = W.valuation z := one_mul _
      _ < 1 := hlt
  obtain ⟨e, he, hze⟩ := hspan _ h1
  have hceq : ∀ i, c i = d * e i := by
    have hsub := (Fintype.linearIndependent_iff.1 hli) (fun i => c i - d * e i) (by
      have : z = ∑ i, algebraMap X Y (d * e i) * b i := by
        have : z = algebraMap X Y d * (z / algebraMap X Y d) := by field_simp
        rw [this, hze, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
      simp only [Algebra.smul_def, map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [← hz, ← this, sub_self])
    exact fun i => sub_eq_zero.1 (hsub i)
  intro i
  rw [hceq i, map_mul]
  calc O.valuation d * O.valuation (e i) ≤ O.valuation d * 1 :=
        mul_le_mul_right ((O.valuation_le_one_iff _).2 (he i)) _
    _ = O.valuation d := mul_one _
    _ < 1 := hdv

/-- A defectless extension which is residually trivial (immediate) is trivial. -/
theorem finrank_eq_one_of_residually_trivial (hO : IsRankOneComplete O)
    (hdiv : HasDivisibleValueGroup O) (W : ValuationSubring Y) (hW : W.comap (algebraMap X Y) = O)
    (h : IsDefectless O Y)
    (htriv : ∀ w ∈ W, ∃ a ∈ O, W.valuation (w - algebraMap X Y a) < 1) :
    Module.finrank X Y = 1 := by
  classical
  set k := Module.finrank X Y
  obtain ⟨b, hbW, hspan, hli, hres⟩ := exists_basis_of_isDefectless hO hdiv W hW h
  have hk : 0 < k := Module.finrank_pos
  by_contra hk1
  have hk2 : 1 < k := by omega
  obtain ⟨u, huO, hu⟩ := hspan 1 W.one_mem
  -- `bᵢ - aᵢ = Σⱼ (δᵢⱼ - aᵢ uⱼ) bⱼ`
  have key : ∀ i : Fin k, ∃ a ∈ O, ∀ j : Fin k,
      O.valuation ((if j = i then 1 else 0) - a * u j) < 1 := by
    intro i
    obtain ⟨a, haO, ha⟩ := htriv (b i) (hbW i)
    refine ⟨a, haO, hres _ (fun j => O.sub_mem (by split_ifs <;> simp)
      (O.mul_mem _ _ haO (huO j))) ?_⟩
    convert ha using 2
    have : algebraMap X Y a = algebraMap X Y a * ∑ j, algebraMap X Y (u j) * b j := by
      rw [← hu, mul_one]
    rw [this, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun j _ => show algebraMap X Y ((if j = i then 1 else 0) - a * u j) *
        b j = (if j = i then b j else 0) - algebraMap X Y a * (algebraMap X Y (u j) * b j) by
      split_ifs <;> simp only [map_sub, map_mul, map_one, map_zero] <;> ring,
      Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rfl
  set i₀ : Fin k := ⟨0, hk⟩
  set i₁ : Fin k := ⟨1, hk2⟩
  have h01 : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  obtain ⟨a₀, ha₀O, ha₀⟩ := key i₀
  obtain ⟨a₁, ha₁O, ha₁⟩ := key i₁
  have hv1 : ∀ z : X, z ∈ O → O.valuation z ≤ 1 := fun z hz => (O.valuation_le_one_iff z).2 hz
  -- `u₁` is a unit
  have hu1 : O.valuation (u i₁) = 1 := by
    have h := ha₁ i₁
    simp only [↓reduceIte] at h
    have hprod : O.valuation (a₁ * u i₁) = 1 := by
      by_contra hne
      have hlt : O.valuation (a₁ * u i₁) < 1 :=
        lt_of_le_of_ne (hv1 _ (O.mul_mem _ _ ha₁O (huO i₁))) hne
      have : O.valuation (1 : X) < 1 := by
        have e : (1 : X) = (1 - a₁ * u i₁) + a₁ * u i₁ := by ring
        rw [e]
        exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h hlt)
      rw [map_one] at this
      exact lt_irrefl _ this
    rw [map_mul] at hprod
    exact le_antisymm (hv1 _ (huO i₁)) (by
      by_contra hlt; push Not at hlt
      have : O.valuation a₁ * O.valuation (u i₁) < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' (hv1 _ ha₁O)) hlt
      rw [hprod] at this; exact lt_irrefl _ this)
  -- hence `a₀ ∈ 𝔪`
  have ha₀m : O.valuation a₀ < 1 := by
    have h := ha₀ i₁
    simp only [h01, ↓reduceIte, zero_sub, Valuation.map_neg, map_mul, hu1, mul_one] at h
    exact h
  have h := ha₀ i₀
  simp only [↓reduceIte] at h
  have hlt : O.valuation (a₀ * u i₀) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hv1 _ (huO i₀))) ha₀m
  have : O.valuation (1 : X) < 1 := by
    have e : (1 : X) = (1 - a₀ * u i₀) + a₀ * u i₀ := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h hlt)
  rw [map_one] at this
  exact lt_irrefl _ this

end Basis

section Comap

variable {F M : Type*} [Field F] [Field M] (W : ValuationSubring M) (f : F →+* M)

theorem valuation_lt_one_iff_inv_notMem {A : ValuationSubring F} {y : F} (hy : y ≠ 0) :
    A.valuation y < 1 ↔ y⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, map_inv₀,
    inv_le_one₀ (pos_iff_ne_zero.2 ((_root_.map_ne_zero _).2 hy)), not_le]

theorem comap_valuation_lt_one_iff {z : F} :
    (W.comap f).valuation z < 1 ↔ W.valuation (f z) < 1 := by
  by_cases hz : z = 0
  · simp [hz]
  have hz' : f z ≠ 0 := (_root_.map_ne_zero f).2 hz
  rw [valuation_lt_one_iff_inv_notMem hz, valuation_lt_one_iff_inv_notMem hz',
    ValuationSubring.mem_comap, map_inv₀]

theorem comap_valuation_le_one_iff {z : F} :
    (W.comap f).valuation z ≤ 1 ↔ W.valuation (f z) ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.mem_comap]

end Comap

section Sup

variable {X M : Type u} [Field X] [Field M] [Algebra X M] [FiniteDimensional X M]
  {O : ValuationSubring X}

/-- **Residue degrees of a compositum with a defectless extension** (the "2k-argument").  Inside
`M`, let `T/X` be defectless and `E/X` immediate (every element of `W ∩ E` is congruent to an
element of `O`).  Then `E·T/T` is immediate: every element of `W ∩ E·T` is congruent to an
element of `W ∩ T`.  (Otherwise a residually-new `w` would give `2[T : X]` elements of `E·T`,
linearly independent over `E`, while `E·T` is spanned over `E` by `[T : X]` elements.) -/
theorem exists_sub_lt_one_of_mem_sup (hO : IsRankOneComplete O) (hdiv : HasDivisibleValueGroup O)
    (W : ValuationSubring M) (hW : W.comap (algebraMap X M) = O) (E T : IntermediateField X M)
    (hT : IsDefectless O T)
    (hE : ∀ w ∈ W, w ∈ E → ∃ a ∈ O, W.valuation (w - algebraMap X M a) < 1) :
    ∀ w ∈ W, w ∈ E ⊔ T → ∃ a ∈ W, a ∈ T ∧ W.valuation (w - a) < 1 := by
  classical
  set WT := W.comap (algebraMap T M)
  have hWT : WT.comap (algebraMap X T) = O := hW
  set k := Module.finrank X T
  obtain ⟨b, hbW, -, hbli, hbres⟩ := exists_basis_of_isDefectless hO hdiv WT hWT hT
  set b' : Fin k → M := fun i => (b i : M)
  have hb'W : ∀ i, b' i ∈ W := fun i => hbW i
  -- `T` is spanned over `X` by the `b i`
  have hbsp := hbli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin])
  have hTspan : ∀ z ∈ T, ∃ c : Fin k → X, z = ∑ i, algebraMap X M (c i) * b' i := by
    intro z hz
    have hz' : (⟨z, hz⟩ : T) ∈ Submodule.span X (Set.range b) := hbsp ▸ trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun X).1 hz'
    refine ⟨c, ?_⟩
    have := congrArg (fun x : T => (x : M)) hc
    simp only [AddSubmonoidClass.coe_finsetSum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [IntermediateField.coe_smul, Algebra.smul_def]
  -- the `E`-span of the `b i` contains `E ⊔ T`
  set V := Submodule.span E (Set.range b')
  have hEsmul : ∀ (e : E) (z : M), e • z = (e : M) * z := fun e z => rfl
  have hTV : ∀ z ∈ T, z ∈ V := by
    intro z hz
    obtain ⟨c, rfl⟩ := hTspan z hz
    refine Submodule.sum_mem _ fun i _ => ?_
    have : algebraMap X M (c i) * b' i =
        (⟨algebraMap X M (c i), E.algebraMap_mem (c i)⟩ : E) • b' i := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h1V : (1 : M) ∈ V := hTV 1 T.one_mem
  have hEV : ∀ z ∈ E, z ∈ V := by
    intro z hz
    have : z = (⟨z, hz⟩ : E) • (1 : M) := by rw [hEsmul, mul_one]
    rw [this]; exact Submodule.smul_mem _ _ h1V
  have hmulV : ∀ z₁ ∈ V, ∀ z₂ ∈ V, z₁ * z₂ ∈ V := by
    intro z₁ hz₁ z₂ hz₂
    induction hz₁ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hz₂ using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        exact hTV _ (T.mul_mem (b i).property (b j).property)
      | zero => rw [mul_zero]; exact V.zero_mem
      | add y₁ y₂ _ _ h₁ h₂ => rw [mul_add]; exact V.add_mem h₁ h₂
      | smul e y _ h =>
        rw [hEsmul, mul_left_comm, ← hEsmul]; exact V.smul_mem e h
    | zero => rw [zero_mul]; exact V.zero_mem
    | add x₁ x₂ _ _ h₁ h₂ => rw [add_mul]; exact V.add_mem h₁ h₂
    | smul e x _ h => rw [hEsmul, mul_assoc, ← hEsmul]; exact V.smul_mem e h
  have hsupV : ∀ z ∈ E ⊔ T, z ∈ V := by
    intro z hz
    rw [← IntermediateField.mem_toSubalgebra, IntermediateField.sup_toSubalgebra_of_right,
      Algebra.sup_def] at hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact hEV x hx
      · exact hTV x hx
    | algebraMap c => exact hEV _ (E.algebraMap_mem c)
    | add x y _ _ hx hy => exact V.add_mem hx hy
    | mul x y _ _ hx hy => exact hmulV x hx y hy
  -- suppose `w` is residually new
  intro w hwW hwL
  by_contra hcon
  push Not at hcon
  set fam : Fin k ⊕ Fin k → M := Sum.elim b' fun i => w * b' i
  have hfamW : ∀ j, fam j ∈ W := by
    rintro (i | i)
    · exact hb'W i
    · exact W.mul_mem _ _ hwW (hb'W i)
  have hfamV : ∀ j, fam j ∈ V := by
    rintro (i | i)
    · exact Submodule.subset_span ⟨i, rfl⟩
    · exact hmulV _ (hsupV w hwL) _ (Submodule.subset_span ⟨i, rfl⟩)
  -- residual independence of `fam` over `E`
  have hvT : ∀ c : Fin k → X, (∀ i, c i ∈ O) →
      W.valuation (∑ i, algebraMap X M (c i) * b' i) < 1 → ∀ i, O.valuation (c i) < 1 := by
    intro c hc hlt
    refine hbres c hc ?_
    rw [comap_valuation_lt_one_iff]
    convert hlt using 2
    simp only [map_sum, map_mul]
    rfl
  have hres : ∀ a : Fin k ⊕ Fin k → M, (∀ j ∈ Finset.univ, a j ∈ E.toSubfield ∧
      W.valuation (a j) ≤ 1) → W.valuation (∑ j ∈ Finset.univ, a j * fam j) < 1 →
      ∀ j ∈ Finset.univ, W.valuation (a j) < 1 := by
    intro a ha hlt
    have hlift : ∀ j, ∃ a' ∈ O, W.valuation (a j - algebraMap X M a') < 1 := fun j =>
      hE _ ((W.valuation_le_one_iff _).1 (ha j (Finset.mem_univ _)).2)
        (ha j (Finset.mem_univ _)).1
    choose a' ha'O ha' using hlift
    have hsum' : W.valuation (∑ j, algebraMap X M (a' j) * fam j) < 1 := by
      have : ∑ j, algebraMap X M (a' j) * fam j =
          ∑ j, a j * fam j - ∑ j, (a j - algebraMap X M (a' j)) * fam j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hlt ?_)
      refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (hfamW j)))
        (ha' j)
    rw [Fintype.sum_sum_type] at hsum'
    set B₁ := ∑ i, algebraMap X M (a' (Sum.inl i)) * b' i
    set B₂ := ∑ i, algebraMap X M (a' (Sum.inr i)) * b' i
    have hsplit : ∑ i, algebraMap X M (a' (Sum.inl i)) * fam (Sum.inl i) +
        ∑ i, algebraMap X M (a' (Sum.inr i)) * fam (Sum.inr i) = B₁ + w * B₂ := by
      simp only [fam, Sum.elim_inl, Sum.elim_inr]
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit] at hsum'
    have hBmem : ∀ c : Fin k → X, (∀ i, c i ∈ O) →
        (∑ i, algebraMap X M (c i) * b' i) ∈ W ∧ (∑ i, algebraMap X M (c i) * b' i) ∈ T := by
      intro c hc
      refine ⟨Subring.sum_mem W.toSubring fun i _ => W.mul_mem _ _
        ((algebraMap_mem_iff W hW).2 (hc i)) (hb'W i), T.sum_mem fun i _ =>
          T.mul_mem (T.algebraMap_mem _) (b i).property⟩
    obtain ⟨hB₁W, hB₁T⟩ := hBmem _ fun i => ha'O (Sum.inl i)
    obtain ⟨hB₂W, hB₂T⟩ := hBmem _ fun i => ha'O (Sum.inr i)
    have hB₂ : W.valuation B₂ < 1 := by
      rcases lt_or_eq_of_le ((W.valuation_le_one_iff _).2 hB₂W) with h | h
      · exact h
      exfalso
      have h : W.valuation B₂ = 1 := h
      have hB₂0 : B₂ ≠ 0 := by rintro h0; rw [h0, map_zero] at h; exact zero_ne_one h
      have hinv : B₂⁻¹ ∈ W := by rw [← W.valuation_le_one_iff, map_inv₀, h, inv_one]
      refine absurd (hcon (-(B₁ * B₂⁻¹)) (W.neg_mem _ (W.mul_mem _ _ hB₁W hinv))
        (T.neg_mem (T.mul_mem hB₁T (T.inv_mem hB₂T)))) (not_le.2 ?_)
      have : w - -(B₁ * B₂⁻¹) = (B₁ + w * B₂) * B₂⁻¹ := by field_simp; ring
      rw [this, map_mul, map_inv₀, h, inv_one, mul_one]
      exact hsum'
    have hinr := hvT _ (fun i => ha'O (Sum.inr i)) hB₂
    have hB₁ : W.valuation B₁ < 1 := by
      have : B₁ = (B₁ + w * B₂) - w * B₂ := by ring
      rw [this]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hsum' ?_)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 hwW)) hB₂
    have hinl := hvT _ (fun i => ha'O (Sum.inl i)) hB₁
    have ha'v : ∀ j, W.valuation (algebraMap X M (a' j)) < 1 := by
      rintro (i | i)
      · exact (valuation_algebraMap_lt_one_iff hW).2 (hinl i)
      · exact (valuation_algebraMap_lt_one_iff hW).2 (hinr i)
    intro j _
    have : a j = (a j - algebraMap X M (a' j)) + algebraMap X M (a' j) := by ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (ha' j) (ha'v j))
  -- hence `2k ≤ k`
  have hli : LinearIndependent E fam := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h := valuation_le_valuation_sum W E.toSubfield Finset.univ fam hres (fun j => (g j : M))
      (fun j _ => (g j).property) j (Finset.mem_univ _)
    have h0 : ∑ j ∈ Finset.univ, (g j : M) * fam j = 0 := by
      rw [← hg]; rfl
    rw [h0, map_zero, nonpos_iff_eq_zero, map_eq_zero] at h
    exact Subtype.ext h
  have hk : 0 < k := Module.finrank_pos
  have hle := linearIndependent_le_span_aux' fam hli
    ((Finset.univ.image b' : Finset M) : Set M) (by
      rintro _ ⟨j, rfl⟩
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact hfamV j)
  rw [Fintype.card_sum, Fintype.card_fin] at hle
  simp only [Finset.coe_sort_coe, Fintype.card_coe] at hle
  have := Finset.card_image_le (s := Finset.univ) (f := b')
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

end Sup

end DartLean
