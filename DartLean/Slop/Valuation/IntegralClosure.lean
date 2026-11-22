module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Localization.Integral

@[expose] public section

/-!
# Integral closure of a valuation ring in a finite extension


`O` is a valuation ring with fraction field `K`, `L/K` finite, `S = integralClosure O L`,
`κ = ResidueField O`.  Exported:

* `DartLean.linearIndependent_of_linearIndependent_residue'` — elements of a torsion-free `O`-module whose
  images in `κ ⊗ M` are `κ`-independent are `K`-independent (so `dim_κ (κ ⊗ S) ≤ [L : K]`).
* `finite_integralClosure_iff` — **dimension criterion**: `S` is a finite `O`-module iff
  `dim_κ (κ ⊗_O S) = [L : K]`.
* `integralClosure_le_of_isReduced` — **reduced-fibre criterion**: a finite free `O`-subalgebra of
  `L` of full rank with reduced special fibre contains (hence is) the integral closure.
* `free_integralClosure_of_finite` — (extra) finite `S` is free of rank `[L : K]`.
* `isReduced_of_finite_integralClosure` — converse when the value group has no least positive
  element (`𝔪 = 𝔪²`).
-/

universe u

namespace DartLean

open IsLocalRing TensorProduct

variable {O : Type u} [CommRing O] [IsDomain O] [ValuationRing O]
  {K L : Type u} [Field K] [Algebra O K] [IsFractionRing O K] [Field L] [Algebra O L]
  [Algebra K L] [IsScalarTower O K L]

section Aux

variable (O K) in
/-- In `K = Frac O` (`O` a valuation ring), among finitely many coefficients not all zero there is
a nonzero one `c j` of maximal valuation, i.e. dividing (over `O`) all the others. -/
lemma exists_max_coeff {ι : Type*} (s : Finset ι) (c : ι → K) (hc : ∃ i ∈ s, c i ≠ 0) :
    ∃ j ∈ s, c j ≠ 0 ∧ ∃ h : ι → O, ∀ i ∈ s, algebraMap O K (h i) * c j = c i := by
  classical
  obtain ⟨i0, hi0, -⟩ := id hc
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s
    (fun i => ValuationRing.valuation O K (c i)) ⟨i0, hi0⟩
  have hjne : c j ≠ 0 := by
    intro h0
    obtain ⟨i, hi, hine⟩ := hc
    have := hmax i hi
    rw [h0, map_zero] at this
    exact hine ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have key : ∀ i ∈ s, ∃ h : O, algebraMap O K h * c j = c i := by
    intro i hi
    have : c i / c j ∈ (ValuationRing.valuation O K).integer := by
      rw [Valuation.mem_integer_iff, map_div₀]
      exact div_le_one_of_le₀ (hmax i hi) zero_le
    obtain ⟨h, hh⟩ := (ValuationRing.mem_integer_iff O K _).1 this
    exact ⟨h, by rw [hh, div_mul_cancel₀ _ hjne]⟩
  choose! h hh using key
  exact ⟨j, hj, hjne, h, hh⟩

variable (O K) in
/-- If `x ∈ K` is not integral over `O` (not in the image of `O`), its inverse comes from the
maximal ideal. -/
lemma exists_mem_maximalIdeal_of_not_mem_range {x : K} (hx : x ∉ Set.range (algebraMap O K)) :
    ∃ m ∈ maximalIdeal O, algebraMap O K m = x⁻¹ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx ⟨0, map_zero _⟩
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨a, ha⟩ | ⟨m, hm⟩
  · exact absurd ⟨a, ha⟩ hx
  · refine ⟨m, ?_, hm⟩
    by_contra hmem
    have hu : IsUnit m := by simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hmem
    obtain ⟨u, rfl⟩ := hu
    refine hx ⟨↑u⁻¹, ?_⟩
    have : algebraMap O K ↑u⁻¹ = (algebraMap O K ↑u)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
    rw [this, hm, inv_inv]

/-- `1 ⊗ (r • m) = r̄ • (1 ⊗ m)` in `κ ⊗_O M`. -/
lemma one_tmul_smul_residue {M : Type*} [AddCommGroup M] [Module O M] (r : O) (m : M) :
    (1 : ResidueField O) ⊗ₜ[O] (r • m) =
      algebraMap O (ResidueField O) r • ((1 : ResidueField O) ⊗ₜ[O] m) := by
  rw [TensorProduct.tmul_smul, algebraMap_smul]

/-- `1 ⊗ (r • m) = 0` for `r ∈ 𝔪`. -/
lemma one_tmul_smul_eq_zero {M : Type*} [AddCommGroup M] [Module O M] {r : O}
    (hr : r ∈ maximalIdeal O) (m : M) : (1 : ResidueField O) ⊗ₜ[O] (r • m) = 0 := by
  rw [one_tmul_smul_residue]
  have : algebraMap O (ResidueField O) r = 0 := (IsLocalRing.residue_eq_zero_iff r).2 hr
  rw [this, zero_smul]

/-- Every element of `κ ⊗_O M` is of the form `1 ⊗ m`. -/
lemma exists_eq_one_tmul {M : Type*} [AddCommGroup M] [Module O M] (z : ResidueField O ⊗[O] M) :
    ∃ m : M, z = (1 : ResidueField O) ⊗ₜ[O] m := by
  induction z using TensorProduct.inductionOn with
  | tmul a m =>
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective a
    refine ⟨r • m, ?_⟩
    rw [one_tmul_smul_residue, TensorProduct.smul_tmul']
    simp
  | add x y hx hy =>
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨n, rfl⟩ := hy
    exact ⟨m + n, by rw [TensorProduct.tmul_add]⟩

/-- Kernel of `m ↦ 1 ⊗ m`: `1 ⊗ m = 0` iff `m ∈ 𝔪 • ⊤`. -/
lemma one_tmul_eq_zero_iff {M : Type*} [AddCommGroup M] [Module O M] (m : M) :
    (1 : ResidueField O) ⊗ₜ[O] m = 0 ↔ m ∈ maximalIdeal O • (⊤ : Submodule O M) := by
  let e := TensorProduct.quotTensorEquivQuotSMul M (maximalIdeal O)
  have h1 : e ((1 : O ⧸ maximalIdeal O) ⊗ₜ[O] m) = Submodule.Quotient.mk m := by
    simp [e]
  have : ((1 : ResidueField O) ⊗ₜ[O] m = 0) ↔
      e ((1 : O ⧸ maximalIdeal O) ⊗ₜ[O] m) = 0 := by
    rw [map_eq_zero_iff _ e.injective]; rfl
  rw [this, h1, Submodule.Quotient.mk_eq_zero]

/-- **Key lemma.** Let `b : ι → S` have `κ`-independent images in `κ ⊗_O S`, and let
`c : ι → K` (on a finite set `s`) not vanish identically.  Then there is `j ∈ s` with `c j ≠ 0`,
coefficients `h i ∈ O` and `t = Σ hᵢ bᵢ ∈ S` with `t = (c j)⁻¹ • Σ cᵢ bᵢ` in `L` and
`1 ⊗ t ≠ 0` (the `j`-th coefficient of `t` is `1`). -/
lemma exists_normalized {S : Subalgebra O L} {ι : Type*} (b : ι → S)
    (hb : LinearIndependent (ResidueField O) (fun i => (1 : ResidueField O) ⊗ₜ[O] b i))
    (s : Finset ι) (c : ι → K) (hc : ∃ i ∈ s, c i ≠ 0) :
    ∃ j ∈ s, c j ≠ 0 ∧ (∀ i ∈ s, ∃ h : O, algebraMap O K h * c j = c i) ∧
      ∃ t : S, (1 : ResidueField O) ⊗ₜ[O] t ≠ 0 ∧
        (t : L) = (c j)⁻¹ • ∑ i ∈ s, c i • (b i : L) := by
  obtain ⟨j, hj, hjne, h, hh⟩ := exists_max_coeff O K s c hc
  refine ⟨j, hj, hjne, fun i hi => ⟨h i, hh i hi⟩, ∑ i ∈ s, h i • b i, ?_, ?_⟩
  · intro h0
    rw [tmul_sum] at h0
    simp_rw [one_tmul_smul_residue] at h0
    have := linearIndependent_iff'.1 hb s (fun i => algebraMap O (ResidueField O) (h i)) h0 j hj
    have hj1 : h j = 1 := by
      have := hh j hj
      have h1 : algebraMap O K (h j) * c j = 1 * c j := by rw [this, one_mul]
      exact (IsFractionRing.injective O K) (by simpa using mul_right_cancel₀ hjne h1)
    rw [hj1, map_one] at this
    exact one_ne_zero this
  · rw [AddSubmonoidClass.coe_finsetSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Subalgebra.coe_smul, smul_smul, ← hh i hi, ← algebraMap_smul K (h i) (b i : L)]
    congr 1
    field_simp

/-- Universe-polymorphic form of `DartLean.linearIndependent_of_linearIndependent_residue'`. -/
theorem linearIndependent_of_linearIndependent_residue' (S : Subalgebra O L) {ι : Type*}
    (b : ι → S)
    (hb : LinearIndependent (ResidueField O) (fun i => (1 : ResidueField O) ⊗ₜ[O] b i)) :
    LinearIndependent K (fun i => (b i : L)) := by
  rw [linearIndependent_iff']
  intro s g hg
  by_contra hne
  push Not at hne
  have hg' : ∑ i ∈ s, g i • (b i : L) = 0 := hg
  obtain ⟨j, hj, hjne, -, t, ht, htL⟩ := exists_normalized b hb s g hne
  have h0 : t = 0 := Subtype.ext (by rw [htL, hg', smul_zero]; rfl)
  exact ht (by rw [h0, TensorProduct.tmul_zero])

/-- **Key lemma, maximal-ideal form.**  If `b : ι → S` has `κ`-independent images and some
coordinate `c i` is not in `O`, there are `m ∈ 𝔪` and `t ∈ S` with `1 ⊗ t ≠ 0` and
`t = m • Σ cᵢ bᵢ` in `L`. -/
lemma exists_maximalIdeal_normalized {S : Subalgebra O L} {ι : Type*} [Fintype ι] (b : ι → S)
    (hb : LinearIndependent (ResidueField O) (fun i => (1 : ResidueField O) ⊗ₜ[O] b i))
    (c : ι → K) (hc : ∃ i, c i ∉ Set.range (algebraMap O K)) :
    ∃ m ∈ maximalIdeal O, ∃ t : S, (1 : ResidueField O) ⊗ₜ[O] t ≠ 0 ∧
      (t : L) = m • ∑ i, c i • (b i : L) := by
  obtain ⟨i0, hi0⟩ := hc
  have hne : ∃ i ∈ Finset.univ, c i ≠ 0 :=
    ⟨i0, Finset.mem_univ _, fun h => hi0 ⟨0, by simp [h]⟩⟩
  obtain ⟨j, -, hjne, hdiv, t, ht, htL⟩ := exists_normalized b hb Finset.univ c hne
  have hj : c j ∉ Set.range (algebraMap O K) := by
    rintro ⟨a, ha⟩
    obtain ⟨h, hh⟩ := hdiv i0 (Finset.mem_univ _)
    exact hi0 ⟨h * a, by rw [map_mul, ha, hh]⟩
  obtain ⟨m, hm, hmx⟩ := exists_mem_maximalIdeal_of_not_mem_range O K hj
  refine ⟨m, hm, t, ht, ?_⟩
  rw [htL, ← hmx, algebraMap_smul]

/-- **Coordinates are integral.**  If `b : ι → S` has `κ`-independent images and spans `L` over
`K`, then every element of `S` is an `O`-linear combination of the `bᵢ`. -/
lemma mem_span_of_residue_basis {S : Subalgebra O L} {ι : Type*} [Finite ι] (b : ι → S)
    (hb : LinearIndependent (ResidueField O) (fun i => (1 : ResidueField O) ⊗ₜ[O] b i))
    (hspan : Submodule.span K (Set.range fun i => (b i : L)) = ⊤) (s : S) :
    s ∈ Submodule.span O (Set.range b) := by
  have := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
    (hspan ▸ Submodule.mem_top : (s : L) ∈ Submodule.span K (Set.range fun i => (b i : L)))
  by_cases hall : ∀ i, c i ∈ Set.range (algebraMap O K)
  · choose h hh using hall
    have : s = ∑ i, h i • b i := by
      apply Subtype.ext
      rw [← hc, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Subalgebra.coe_smul, ← hh i, algebraMap_smul]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · push Not at hall
    obtain ⟨m, hm, t, ht, htL⟩ := exists_maximalIdeal_normalized b hb c hall
    exfalso
    have : t = m • s := by
      apply Subtype.ext
      rw [htL, hc, Subalgebra.coe_smul]
    exact ht (this ▸ one_tmul_smul_eq_zero hm s)

omit [ValuationRing O] in
/-- A family `f` spanning `S ⊆ integralClosure O L` over `O`, where `S = integralClosure O L`,
spans `L` over `K`. -/
lemma span_K_eq_top_of_span_O [FiniteDimensional K L] {ι : Type*} (f : ι → integralClosure O L)
    (hf : Submodule.span O (Set.range f) = ⊤) :
    Submodule.span K (Set.range fun i => (f i : L)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have halg : IsAlgebraic O x :=
    (IsFractionRing.isAlgebraic_iff O K L).2 (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨r, hr, hint⟩ := halg.exists_integral_multiple
  have hmem : (⟨r • x, hint⟩ : integralClosure O L) ∈ Submodule.span O (Set.range f) := by
    rw [hf]; trivial
  have h1 : r • x ∈ Submodule.span K (Set.range fun i => (f i : L)) := by
    have : Submodule.span O (Set.range f) ≤
        Submodule.comap (integralClosure O L).val.toLinearMap
          ((Submodule.span K (Set.range fun i => (f i : L))).restrictScalars O) :=
      Submodule.span_le.2 fun _ ⟨i, hi⟩ => by
        subst hi
        exact Submodule.subset_span ⟨i, rfl⟩
    exact this hmem
  have hr' : algebraMap O K r ≠ 0 :=
    fun h => hr ((map_eq_zero_iff _ (IsFractionRing.injective O K)).1 h)
  have : x = (algebraMap O K r)⁻¹ • (r • x) := by
    rw [← algebraMap_smul K r x, smul_smul, inv_mul_cancel₀ hr', one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ h1

/-- **Dimension criterion.** The integral closure `S` of `O` in a finite extension `L/K` is
a finite `O`-module iff `dim_κ (κ ⊗_O S) = [L : K]`.  (`⇒`: `S` is free of rank `[L:K]`;
`⇐`: lift a `κ`-basis; it is a `K`-basis by `DartLean.linearIndependent_of_linearIndependent_residue'`, and
`S = ⊕ O bⱼ` because an element with a
coefficient of negative valuation `c₁` would give `c₁⁻¹ s ∈ 𝔪S` with nonzero image.) -/
theorem finite_integralClosure_iff [FiniteDimensional K L] :
    Module.Finite O (integralClosure O L) ↔
      Module.finrank (ResidueField O) (ResidueField O ⊗[O] integralClosure O L) =
        Module.finrank K L := by
  constructor
  · intro hfin
    let b := Module.finBasis (ResidueField O) (ResidueField O ⊗[O] integralClosure O L)
    choose f hf using fun i => exists_eq_one_tmul (b i)
    have hf' : ∀ i, (1 : ResidueField O) ⊗ₜ[O] f i = b i := fun i => (hf i).symm
    have hli : LinearIndependent (ResidueField O)
        (fun i => (1 : ResidueField O) ⊗ₜ[O] f i) := by
      have : (fun i => (1 : ResidueField O) ⊗ₜ[O] f i) = b := funext hf'
      rw [this]; exact b.linearIndependent
    have hKli := linearIndependent_of_linearIndependent_residue' (K := K) _ f hli
    have hO := IsLocalRing.span_eq_top_of_tmul_eq_basis f b hf'
    have hsp := span_K_eq_top_of_span_O (K := K) f hO
    have hbK := Module.finrank_eq_card_basis (Module.Basis.mk hKli hsp.ge)
    rw [hbK]; simp
  · intro hrank
    have hn : 0 < Module.finrank K L := Module.finrank_pos
    have : Module.Finite (ResidueField O) (ResidueField O ⊗[O] integralClosure O L) :=
      Module.finite_of_finrank_pos (hrank ▸ hn)
    let b := Module.finBasisOfFinrankEq (ResidueField O)
      (ResidueField O ⊗[O] integralClosure O L) hrank
    choose f hf using fun i => exists_eq_one_tmul (b i)
    have hf' : ∀ i, (1 : ResidueField O) ⊗ₜ[O] f i = b i := fun i => (hf i).symm
    have hli : LinearIndependent (ResidueField O)
        (fun i => (1 : ResidueField O) ⊗ₜ[O] f i) := by
      have : (fun i => (1 : ResidueField O) ⊗ₜ[O] f i) = b := funext hf'
      rw [this]; exact b.linearIndependent
    have hKli := linearIndependent_of_linearIndependent_residue' (K := K) _ f hli
    have hsp := hKli.span_eq_top_of_card_eq_finrank' (by simp)
    have htop : Submodule.span O (Set.range f) = ⊤ :=
      eq_top_iff.2 fun s _ => mem_span_of_residue_basis f hli hsp s
    exact Module.finite_def.2 (htop ▸ Submodule.fg_span (Set.finite_range f))

/-- If the integral closure `S` of `O` in a finite extension `L/K` is a finite `O`-module, then it
is free of rank `[L : K]` (a finitely generated torsion-free module over a valuation ring is free;
here proved directly via the two preceding results). -/
theorem free_integralClosure_of_finite [FiniteDimensional K L]
    [hfin : Module.Finite O (integralClosure O L)] :
    Module.Free O (integralClosure O L) ∧
      Module.finrank O (integralClosure O L) = Module.finrank K L := by
  let b := Module.finBasis (ResidueField O) (ResidueField O ⊗[O] integralClosure O L)
  choose f hf using fun i => exists_eq_one_tmul (b i)
  have hf' : ∀ i, (1 : ResidueField O) ⊗ₜ[O] f i = b i := fun i => (hf i).symm
  have hli : LinearIndependent (ResidueField O)
      (fun i => (1 : ResidueField O) ⊗ₜ[O] f i) := by
    have : (fun i => (1 : ResidueField O) ⊗ₜ[O] f i) = b := funext hf'
    rw [this]; exact b.linearIndependent
  have hKli := linearIndependent_of_linearIndependent_residue' (K := K) _ f hli
  have hO := IsLocalRing.span_eq_top_of_tmul_eq_basis f b hf'
  have hOli : LinearIndependent O f :=
    LinearIndependent.of_comp (integralClosure O L).val.toLinearMap
      (hKli.restrict_scalars' O)
  let B := Module.Basis.mk hOli hO.ge
  exact ⟨Module.Free.of_basis B, by rw [Module.finrank_eq_card_basis B]; simpa using
    (finite_integralClosure_iff (O := O) (K := K) (L := L)).1 hfin⟩

/-- **Reduced-fibre criterion.** Let `S ⊆ L` be an `O`-subalgebra which is finite free of
rank `[L : K]` with reduced special fibre `κ ⊗_O S`.  Then every element of `L` integral over `O`
lies in `S`.  (Write `s = Σ cⱼ bⱼ`; if `min v(cⱼ) = v(c₁) < 0` then `t = c₁⁻¹ s ∈ S` satisfies a
monic equation whose lower coefficients lie in `𝔪S`, so `t` is nilpotent mod `𝔪S`, but its
coefficient on `b₁` is `1`.) -/
theorem integralClosure_le_of_isReduced [FiniteDimensional K L] (S : Subalgebra O L)
    [Module.Free O S] [Module.Finite O S] (hrank : Module.finrank O S = Module.finrank K L)
    (hred : IsReduced (ResidueField O ⊗[O] S)) :
    (integralClosure O L).toSubmodule ≤ S.toSubmodule := by
  intro y hy
  have hyint : IsIntegral O y := hy
  let bS := Module.Free.chooseBasis O S
  let bκ := Algebra.TensorProduct.basis (ResidueField O) bS
  have hbκ : LinearIndependent (ResidueField O)
      (fun i => (1 : ResidueField O) ⊗ₜ[O] bS i) := by
    have : (fun i => (1 : ResidueField O) ⊗ₜ[O] bS i) = bκ :=
      funext fun i => (Algebra.TensorProduct.basis_apply bS i).symm
    rw [this]; exact bκ.linearIndependent
  have hli := linearIndependent_of_linearIndependent_residue' (K := K) S (fun i => bS i) hbκ
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex O S) = Module.finrank K L := by
    rw [← hrank, Module.finrank_eq_card_chooseBasisIndex]
  have hsp := hli.span_eq_top_of_card_eq_finrank' hcard
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
    (hsp ▸ Submodule.mem_top : y ∈ Submodule.span K (Set.range fun i => ((bS i : S) : L)))
  by_cases hall : ∀ i, c i ∈ Set.range (algebraMap O K)
  · choose h hh using hall
    have : y = ((∑ i, h i • bS i : S) : L) := by
      rw [← hc, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Subalgebra.coe_smul, ← hh i, algebraMap_smul]
    rw [Subalgebra.mem_toSubmodule, this]
    exact Subtype.coe_prop _
  · exfalso
    push Not at hall
    obtain ⟨m, hm, t, ht, htL⟩ := exists_maximalIdeal_normalized (fun i => bS i) hbκ c hall
    rw [hc] at htL
    obtain ⟨p, hpm, hp⟩ := hyint
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hpm.coeff_natDegree, map_one,
      one_mul] at hp
    obtain ⟨N, hN⟩ : ∃ N, N = p.natDegree := ⟨_, rfl⟩
    rw [← hN] at hp
    have hteq : t ^ N = - ∑ i ∈ Finset.range N, (p.coeff i * m ^ (N - i)) • t ^ i := by
      have ht' : (t : L) = algebraMap O L m * y := by rw [htL, Algebra.smul_def]
      have hsum : ∑ i ∈ Finset.range N, algebraMap O L (p.coeff i) * algebraMap O L m ^ (N - i) *
          (algebraMap O L m * y) ^ i =
          ∑ i ∈ Finset.range N, algebraMap O L m ^ N * (algebraMap O L (p.coeff i) * y ^ i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have : N = (N - i) + i := by have := Finset.mem_range.1 hi; omega
        conv_rhs => rw [this, pow_add]
        simp only [mul_pow]; ring
      have hY : algebraMap O L m ^ N * ∑ i ∈ Finset.range N, algebraMap O L (p.coeff i) * y ^ i =
          ∑ i ∈ Finset.range N, algebraMap O L m ^ N * (algebraMap O L (p.coeff i) * y ^ i) :=
        Finset.mul_sum _ _ _
      apply Subtype.ext
      rw [Subalgebra.coe_pow, Subalgebra.coe_neg, AddSubmonoidClass.coe_finsetSum]
      simp only [Algebra.smul_def]
      push_cast
      rw [ht']
      linear_combination (algebraMap O L m ^ N) * hp - hY + hsum
    have hz : ((1 : ResidueField O) ⊗ₜ[O] t) ^ N = 0 := by
      rw [Algebra.TensorProduct.tmul_pow, one_pow, hteq, TensorProduct.tmul_neg, tmul_sum]
      rw [Finset.sum_eq_zero, neg_zero]
      intro i hi
      apply one_tmul_smul_eq_zero
      have hi' := Finset.mem_range.1 hi
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hm _ (by omega))
    exact ht (hred.eq_zero _ ⟨N, hz⟩)

end Aux

/-- If `𝔪 = 𝔪²` then every `a ∈ 𝔪` is divisible by a `k`-th power of an element of `𝔪`. -/
lemma exists_pow_dvd_of_idempotent (hm : IsIdempotentElem (maximalIdeal O)) (k : ℕ) :
    ∀ a ∈ maximalIdeal O, ∃ m ∈ maximalIdeal O, m ^ k ∣ a := by
  induction k with
  | zero => exact fun a _ => ⟨0, Submodule.zero_mem _, by simp⟩
  | succ k ih =>
    intro a ha
    rw [← hm.eq] at ha
    refine Submodule.mul_induction_on ha (fun u hu v hv => ?_) (fun x y hx hy => ?_)
    · obtain ⟨w, hw, hwv⟩ := ih v hv
      rcases ValuationRing.dvd_total u w with h | h
      · exact ⟨u, hu, by rw [pow_succ']; exact mul_dvd_mul dvd_rfl ((pow_dvd_pow_of_dvd h k).trans hwv)⟩
      · exact ⟨w, hw, by rw [pow_succ']; exact mul_dvd_mul h hwv⟩
    · obtain ⟨a, ha, hax⟩ := hx
      obtain ⟨b, hb, hby⟩ := hy
      rcases ValuationRing.dvd_total a b with h | h
      · exact ⟨a, ha, dvd_add hax ((pow_dvd_pow_of_dvd h _).trans hby)⟩
      · exact ⟨b, hb, dvd_add ((pow_dvd_pow_of_dvd h _).trans hax) hby⟩

/-- If `𝔪 = 𝔪²` (the value group has no least positive element, e.g. it is divisible)
and the integral closure `S` of `O` in `L` is finite, then `κ ⊗_O S` is reduced.  (`S` is
semilocal with localizations the extensions `Wᵢ`; `𝔪Wᵢ = 𝔪_{Wᵢ}` because `Γ_{Wᵢ}/Γ` is torsion and
`Γ` has elements below `γ/n` for every positive `γ`; so `S/𝔪S ≅ ∏ κ(Wᵢ)`.) -/
theorem isReduced_of_finite_integralClosure [FiniteDimensional K L]
    (hm : IsIdempotentElem (maximalIdeal O)) [Module.Finite O (integralClosure O L)] :
    IsReduced (ResidueField O ⊗[O] integralClosure O L) := by
  refine ⟨fun z ⟨N, hz⟩ => ?_⟩
  obtain ⟨x, rfl⟩ := exists_eq_one_tmul z
  rw [Algebra.TensorProduct.tmul_pow, one_pow] at hz
  rcases N.eq_zero_or_pos with rfl | hN
  · rw [pow_zero] at hz
    have h10 : (1 : ResidueField O ⊗[O] integralClosure O L) = 0 := hz
    exact (subsingleton_of_zero_eq_one h10.symm).elim _ _
  have hx : x ^ N ∈ maximalIdeal O • (⊤ : Submodule O (integralClosure O L)) :=
    (one_tmul_eq_zero_iff _).1 hz
  -- `x ^ N = μ • s` with `μ ∈ 𝔪`
  let P : Submodule O (integralClosure O L) :=
    { carrier := {a | ∃ μ ∈ maximalIdeal O, ∃ s : integralClosure O L, a = μ • s}
      zero_mem' := ⟨0, Submodule.zero_mem _, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨μ₁, h₁, s₁, rfl⟩ ⟨μ₂, h₂, s₂, rfl⟩
        rcases ValuationRing.dvd_total μ₁ μ₂ with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · exact ⟨μ₁, h₁, s₁ + q • s₂, by rw [smul_add, smul_smul]⟩
        · exact ⟨μ₂, h₂, q • s₁ + s₂, by rw [smul_add, smul_smul]⟩
      smul_mem' := by
        rintro r _ ⟨μ, h, s, rfl⟩
        exact ⟨r * μ, Ideal.mul_mem_left _ _ h, s, by rw [smul_smul]⟩ }
  have hP : maximalIdeal O • (⊤ : Submodule O (integralClosure O L)) ≤ P :=
    Submodule.smul_le.2 fun r hr n _ => ⟨r, hr, n, rfl⟩
  obtain ⟨μ, hμ, s, hxs⟩ := hP hx
  by_cases hx0 : x = 0
  · rw [hx0, TensorProduct.tmul_zero]
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hxs
    exact hx0 (pow_eq_zero_iff hN.ne' |>.1 hxs)
  obtain ⟨m, hm', q, hq⟩ := exists_pow_dvd_of_idempotent hm N μ hμ
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne', zero_mul] at hq
    exact hμ0 hq
  have hinj : Function.Injective (algebraMap O L) := by
    rw [IsScalarTower.algebraMap_eq O K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective O K)
  have hmL : algebraMap O L m ≠ 0 := fun h => hm0 ((map_eq_zero_iff _ hinj).1 h)
  -- `y = x / m` has `y ^ N ∈ S`
  set y : L := (algebraMap O L m)⁻¹ * (x : L) with hy
  have hyN : y ^ N = algebraMap O L q * (s : L) := by
    have h1 : ((x : integralClosure O L) : L) ^ N = algebraMap O L μ * (s : L) := by
      have := congrArg (fun z : integralClosure O L => (z : L)) hxs
      simpa [Algebra.smul_def] using this
    rw [hy, mul_pow, h1, hq, map_mul, map_pow]
    have h2 : ((algebraMap O L m)⁻¹) ^ N * algebraMap O L m ^ N = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hmL, one_pow]
    linear_combination (algebraMap O L q * (s : L)) * h2
  have hint : IsIntegral O y := by
    refine IsIntegral.of_pow hN ?_
    rw [hyN]
    exact (integralClosure O L).mul_mem (Subalgebra.algebraMap_mem _ _) s.property
  have hxy : x = m • (⟨y, hint⟩ : integralClosure O L) := by
    apply Subtype.ext
    change (x : L) = m • y
    rw [Algebra.smul_def, hy, ← mul_assoc, mul_inv_cancel₀ hmL, one_mul]
  exact (one_tmul_eq_zero_iff x).2 (hxy ▸ Submodule.smul_mem_smul hm' Submodule.mem_top)

end DartLean
