module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.Dimension.AlmostDedekindDimOne
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

universe u

/-! # `T_100791` — commutative ∧ coherent ∧ semilocal ⟹ finitely generated socle

**Proof.**  Elementary; no published statement is known, so it is uncited.  Let `R` be commutative and coherent with maximal ideals
`𝔪₁, …, 𝔪_r`, and write `A(𝔪) = (0 : 𝔪)`.
1. `Soc R = ⨆ᵢ A(𝔪ᵢ)`.  A simple ideal `Rx` has `ann(x)` maximal and `x ∈ A(ann x)`; conversely
   every `0 ≠ x ∈ A(𝔪)` generates a simple ideal, because `r ∉ 𝔪` is invertible modulo `𝔪`.
2. Each `A(𝔪)` is finitely generated.  If `0 ≠ x ∈ A(𝔪)` then `ann(x) = 𝔪`, and `ann(x)` is the
   kernel of `R ↠ Rx`, finitely generated because `Rx` is finitely presented (coherence).  So
   `𝔪 = (a₁, …, aₙ)` and `A(𝔪) = ⋂ⱼ ann(aⱼ)`, a finite intersection of finitely generated ideals;
   in a coherent ring `I ∩ J` is the image of the kernel of `I × J ↠ I + J`, hence finitely
   generated.
3. A finite sum of finitely generated ideals is finitely generated.

Semilocal cannot be dropped (`∏_ℕ 𝔽₂` is von Neumann regular, hence coherent, with socle
`⊕_ℕ 𝔽₂`), and neither can coherence.
-/

namespace DartLean

namespace CoherentSocle

variable {R : Type u} [CommRing R]

/-- The annihilator ideal `(0 : S) = {x | s x = 0 for all s ∈ S}`. -/
def ann (S : Set R) : Ideal R where
  carrier := {x | ∀ s ∈ S, s * x = 0}
  add_mem' ha hb s hs := by rw [mul_add, ha s hs, hb s hs, add_zero]
  zero_mem' s _ := mul_zero s
  smul_mem' c x hx s hs := by rw [smul_eq_mul, mul_left_comm, hx s hs, mul_zero]

theorem mem_ann {S : Set R} {x : R} : x ∈ ann S ↔ ∀ s ∈ S, s * x = 0 := Iff.rfl

theorem ann_span (S : Set R) : ann (Ideal.span S : Set R) = ann S := by
  ext x
  refine ⟨fun h s hs => h s (Ideal.subset_span hs), fun h s hs => ?_⟩
  have : Ideal.span S ≤ ann {x} := by
    rw [Ideal.span_le]
    intro t ht
    simp only [SetLike.mem_coe, mem_ann, Set.mem_singleton_iff, forall_eq]
    rw [mul_comm]
    exact h t ht
  have := this hs
  simp only [mem_ann, Set.mem_singleton_iff, forall_eq] at this
  rwa [mul_comm]

theorem ann_insert (a : R) (S : Set R) : ann (insert a S) = ann {a} ⊓ ann S := by
  ext x
  simp [mem_ann]

variable (hc : P_87.left R)
include hc

/-- In a coherent ring the annihilator of an element is finitely generated. -/
theorem fg_ann_singleton (a : R) : (ann {a}).FG := by
  have hfp : Module.FinitePresentation R (Ideal.span {a} : Ideal R) :=
    hc _ ⟨{a}, by simp⟩
  let f : R →ₗ[R] (Ideal.span {a} : Ideal R) :=
    LinearMap.toSpanSingleton R _ ⟨a, Ideal.subset_span rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨r, Subtype.ext (by simp [f, smul_eq_mul])⟩
  have hker : LinearMap.ker f = ann {a} := by
    ext x
    simp only [LinearMap.mem_ker, mem_ann, Set.mem_singleton_iff, forall_eq, f]
    rw [Subtype.ext_iff]
    simp [smul_eq_mul, mul_comm]
  rw [← hker]
  exact Module.FinitePresentation.fg_ker f hf

/-- In a coherent ring the intersection of two finitely generated ideals is finitely generated. -/
theorem fg_inf {I J : Ideal R} (hI : I.FG) (hJ : J.FG) : (I ⊓ J).FG := by
  have hfp : Module.FinitePresentation R (I ⊔ J : Ideal R) := hc _ (Submodule.FG.sup hI hJ)
  have : Module.Finite R I := Module.Finite.iff_fg.mpr hI
  have : Module.Finite R J := Module.Finite.iff_fg.mpr hJ
  have : Module.Finite R (I × J) := Module.Finite.prod
  let f : (I × J) →ₗ[R] (I ⊔ J : Ideal R) :=
    LinearMap.coprod (Submodule.inclusion le_sup_left) (-Submodule.inclusion le_sup_right)
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    refine ⟨(⟨a, ha⟩, -⟨b, hb⟩), Subtype.ext ?_⟩
    simp [f]
  have hker := Module.FinitePresentation.fg_ker f hf
  have heq : Submodule.map (I.subtype ∘ₗ LinearMap.fst R I J) (LinearMap.ker f) = I ⊓ J := by
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.fst_apply, Submodule.subtype_apply, Submodule.mem_inf, Prod.exists]
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      have : (a : R) - b = 0 := by
        have := congrArg Subtype.val hab
        simpa [f, sub_eq_add_neg] using this
      refine ⟨a.property, ?_⟩
      rw [sub_eq_zero.mp this]
      exact b.property
    · rintro ⟨hzI, hzJ⟩
      exact ⟨⟨z, hzI⟩, ⟨z, hzJ⟩, Subtype.ext (by simp [f]), rfl⟩
  rw [← heq]
  exact hker.map _

/-- In a coherent ring the annihilator of a finite set is finitely generated. -/
theorem fg_ann_finset (s : Finset R) : (ann (s : Set R)).FG := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : ann ((∅ : Finset R) : Set R) = ⊤ := by ext; simp [mem_ann]
    rw [this]
    exact ⟨{1}, by simp⟩
  | insert a s _ ih =>
    rw [Finset.coe_insert, ann_insert]
    exact fg_inf hc (fg_ann_singleton hc a) ih

/-- In a coherent ring, `(0 : 𝔪)` is finitely generated for every maximal ideal `𝔪`. -/
theorem fg_ann_maximal (𝔪 : Ideal R) [h𝔪 : 𝔪.IsMaximal] : (ann (𝔪 : Set R)).FG := by
  by_cases hbot : ann (𝔪 : Set R) = ⊥
  · rw [hbot]; exact Submodule.fg_bot
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  -- `ann x = 𝔪`
  have hle : 𝔪 ≤ ann {x} := fun m hm => by simpa [mem_ann, mul_comm] using hx m hm
  have hne : ann {x} ≠ ⊤ := fun h => hx0 (by
    have : (1 : R) ∈ ann {x} := h ▸ Submodule.mem_top
    simpa [mem_ann] using this)
  have heq : ann {x} = 𝔪 := (h𝔪.eq_of_le hne hle).symm
  obtain ⟨s, hs⟩ := heq ▸ fg_ann_singleton hc x
  rw [← hs, ann_span]
  exact fg_ann_finset hc s

end CoherentSocle

open CoherentSocle

section CommSection

variable {R : Type u} [CommRing R]

/-- The socle of a commutative ring is the sum of the annihilators of its maximal ideals. -/
theorem CoherentSocle.socle_eq_iSup :
    Ring.socle R = ⨆ 𝔪 ∈ {I : Ideal R | I.IsMaximal}, ann (𝔪 : Set R) := by
  apply le_antisymm
  · apply TauCeti.socle_le
    intro m hm
    have hat : IsAtom m := (isSimpleModule_iff_isAtom).mp hm
    obtain ⟨x, hxm, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hat.1
    have hspan : m = Ideal.span {x} := by
      have hle : Ideal.span {x} ≤ m := (Ideal.span_singleton_le_iff_mem _).mpr hxm
      rcases hat.le_iff.mp hle with h | h
      · exact absurd (h ▸ Ideal.subset_span rfl : x ∈ (⊥ : Ideal R)) (by simpa using hx0)
      · exact h.symm
    -- `ann x` is maximal
    have hmax : (ann ({x} : Set R)).IsMaximal := by
      rw [Ideal.isMaximal_iff]
      refine ⟨fun h1 => hx0 (by simpa [mem_ann] using h1), fun J r hJ hrx hrJ => ?_⟩
      have hrx0 : r * x ≠ 0 := fun h => hrx (by simpa [mem_ann, mul_comm] using h)
      have hrxm : r * x ∈ m := m.smul_mem r hxm
      have hle : Ideal.span {r * x} ≤ m := (Ideal.span_singleton_le_iff_mem _).mpr hrxm
      rcases hat.le_iff.mp hle with h | h
      · exact absurd (h ▸ Ideal.subset_span rfl : r * x ∈ (⊥ : Ideal R)) (by simpa using hrx0)
      · have : x ∈ Ideal.span {r * x} := h ▸ hxm
        obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp this
        have h1 : 1 - s * r ∈ ann ({x} : Set R) := by
          simp only [mem_ann, Set.mem_singleton_iff, forall_eq]
          rw [mul_comm, sub_mul, one_mul, mul_assoc, hs, sub_self]
        have := J.add_mem (hJ h1) (J.mul_mem_left s hrJ)
        simpa using this
    rw [hspan, Ideal.span_le, Set.singleton_subset_iff]
    refine (le_iSup₂ (f := fun 𝔪 (_ : 𝔪 ∈ {I : Ideal R | I.IsMaximal}) => ann (𝔪 : Set R))
      (ann ({x} : Set R)) hmax) ?_
    intro s hs
    rw [mul_comm]
    exact hs x rfl
  · refine iSup₂_le fun 𝔪 h𝔪 => ?_
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    have hsimple : IsSimpleModule R (Ideal.span {x} : Ideal R) := by
      rw [isSimpleModule_iff_isAtom]
      refine ⟨fun h => hx0 (by simpa using (h ▸ Ideal.subset_span rfl : x ∈ (⊥ : Ideal R))),
        fun N hN => ?_⟩
      by_contra hNbot
      obtain ⟨y, hyN, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNbot
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp (hN.le hyN)
      have hr : r ∉ 𝔪 := fun hr => hy0 (hx r hr)
      obtain ⟨s, i, hi, hsi⟩ := (h𝔪 : 𝔪.IsMaximal).exists_inv hr
      have hxN : x ∈ N := by
        have e : x = s • (r * x) := by
          rw [smul_eq_mul, ← mul_assoc]
          calc x = (s * r + i) * x := by rw [hsi, one_mul]
            _ = s * r * x := by rw [add_mul, hx i hi, add_zero]
        rw [e]
        exact N.smul_mem s hyN
      exact hN.ne (le_antisymm hN.le (fun z hz => by
        obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hz
        exact N.smul_mem t hxN))
    exact TauCeti.le_socle hsimple (Ideal.subset_span rfl)

/-- **Commutative ∧ coherent ∧ semilocal ⟹ finitely generated socle.** -/
theorem CoherentSocle.fg_socle (hc : P_87.left R) (hs : P_24 R) : (Ring.socle R).FG := by
  rw [CoherentSocle.socle_eq_iSup]
  have hfin := AlmostDedekindDim.finite_maximal_of_P_24 hs
  rw [← hfin.coe_toFinset]
  simp only [Finset.mem_coe]
  rw [← Finset.sup_eq_iSup]
  exact Submodule.fg_finset_sup _ _ fun 𝔪 h𝔪 =>
    haveI : 𝔪.IsMaximal := (hfin.mem_toFinset).mp h𝔪
    fg_ann_maximal hc 𝔪

end CommSection

/-- **T_100791** (matching `T_100791/LOG.yaml`, side codes `0:1 ∧ 2:87 ∧ 0:24 ⟹ 2:99`):
*commutative ∧ left coherent ∧ semilocal ⟹ finitely generated left socle.* -/
@[dart_ring_theorem]
theorem T_100791 {R : Type u} [Ring R] : P_1 R ∧ P_87.left R ∧ P_24 R → P_99.left R := by
  rintro ⟨h1, h87, h24⟩
  have hc : IsMulCommutative R := h1
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact CoherentSocle.fg_socle h87 h24

/-- **T_100791, mirror** (`0:1 ∧ 3:87 ∧ 0:24 ⟹ 3:99`). -/
theorem T_100791_right {R : Type u} [Ring R] : P_1 R ∧ P_87.right R ∧ P_24 R → P_99.right R :=
  fun ⟨h1, h87, h24⟩ => T_100791 (R := Rᵐᵒᵖ) ⟨P_1.symmetric h1, h87, P_24.symmetric h24⟩

end DartLean
