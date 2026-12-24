module

public import DartLean.Slop.QuasiFrobenius.ACCPDual.Defs
public import DartLean.Slop.QuasiFrobenius.ACCPDual.MinimalBimoduleGeneric
public import Mathlib.LinearAlgebra.Isomorphisms
public import DartLean.Slop.RingProperties.P_88.Def

@[expose] public section

/-! # Left ACCP and right duality: good elements from a minimal bimodule (part B of `T_102089`)

Let `H` be the homogeneous component of type `R/N` in the right socle of a right dual ring `R`.
The generic result `MinimalBimodule.exists_generic`, applied to `R` acting on `H` by left
multiplication, gives a two-sided ideal `B ⊆ H` and `a₀` such that `a₀ B` is a simple right
ideal and `a₀ C ≠ 0` for every nonzero two-sided ideal `C ⊆ B`. A generator `x` of `a₀ B` with
`r(x) = N` and `a = a₀ r₁` with `a x ≠ 0` form a good pair. Left ACCP is not used. -/

universe u

namespace DartLean

namespace ACCPDual

open MulOpposite MinimalBimodule

variable {R : Type u} [Ring R]

/-- The right ideal `R y R` (as an `Ideal Rᵐᵒᵖ`): the span of all `r y`. -/
def twoSpan (y : R) : Ideal Rᵐᵒᵖ := Submodule.span Rᵐᵒᵖ (Set.range fun r : R => op (r * y))

theorem op_mem_twoSpan (y : R) : op y ∈ twoSpan y :=
  Submodule.subset_span ⟨1, by simp⟩

theorem twoSpan_left {y : R} {w : Rᵐᵒᵖ} (hw : w ∈ twoSpan y) (r : R) :
    op (r * w.unop) ∈ twoSpan y := by
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r', rfl⟩ := hz
    exact Submodule.subset_span ⟨r * r', by simp [mul_assoc]⟩
  | zero => simp
  | add x z _ _ hx hz => simpa [mul_add] using add_mem hx hz
  | smul s x _ hx =>
    have := Submodule.smul_mem _ s hx
    simpa [smul_eq_mul, mul_assoc] using this

theorem twoSpan_le {y : R} {B : Ideal Rᵐᵒᵖ} (hB : ∀ w ∈ B, ∀ r : R, op (r * w.unop) ∈ B)
    (hy : op y ∈ B) : twoSpan y ≤ B :=
  Submodule.span_le.mpr fun _ ⟨r, hr⟩ => hr ▸ by simpa using hB _ hy r

/-- If `a` kills every `r y`, it kills `R y R`. -/
theorem twoSpan_ann {y a : R} (h : ∀ r : R, a * (r * y) = 0) {w : Rᵐᵒᵖ} (hw : w ∈ twoSpan y) :
    a * w.unop = 0 := by
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, rfl⟩ := hz
    simpa using h r
  | zero => simp
  | add x z _ _ hx hz => simp [mul_add, hx, hz]
  | smul s x _ hx => simp [smul_eq_mul, ← mul_assoc, hx]

theorem exists_ne_of_twoSpan {y a c : R} (hc : op c ∈ twoSpan y) (hac : a * c ≠ 0) :
    ∃ r : R, a * (r * y) ≠ 0 := by
  by_contra h
  push Not at h
  exact hac (by simpa using twoSpan_ann h hc)

/-- `x R` is a minimal right ideal: as a submodule of `Rᵐᵒᵖ`, `span {op x}` is an atom. -/
theorem isAtom_span_of_rMin {x : R} (hx : RMin x) :
    IsAtom (Submodule.span Rᵐᵒᵖ {op x} : Ideal Rᵐᵒᵖ) := by
  refine ⟨fun h => hx.1 (by simpa using h), fun X hX => ?_⟩
  by_contra hne
  obtain ⟨z, hzX, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp (hX.le hzX)
  have hxs : x * s.unop ≠ 0 := fun h => hz0 (by
    rw [smul_eq_mul, ← op_unop s, ← op_mul, h, op_zero])
  obtain ⟨t, ht⟩ := hx.2 _ hxs
  have hxX : op x ∈ X := by
    have := X.smul_mem (op t) hzX
    rwa [smul_eq_mul, smul_eq_mul, ← op_unop s, ← op_mul, ← op_mul, ht] at this
  exact (not_le_of_gt hX) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxX))

/-- **Every simple right type has a good element.** In a right dual ring, the homogeneous
component `H` of `R/N` in the right socle contains a two-sided ideal `B` and a cutter `a₀` with
`a₀ B` a minimal right ideal and `a₀ C ≠ 0` for each nonzero two-sided `C ⊆ B`
(`MinimalBimodule.exists_generic`). A generator `x` of `a₀ B` with `r(x) = N` and a suitable
`a = a₀ r₁` form a good pair. Left ACCP is not needed. -/
theorem exists_good (_hacc : P_88.left R) (hd : RightDual R) {N : Ideal Rᵐᵒᵖ} (hN : N.IsMaximal) :
    ∃ x a : R, Good N x a := by
  classical
  have : IsSimpleModule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN.out
  set H := isotypicComponent Rᵐᵒᵖ Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ N) with hHdef
  have hHinv : ∀ (r : R) (z : Rᵐᵒᵖ), z ∈ H → op (r * z.unop) ∈ H := fun r z hz =>
    LinearMap.le_comap_isotypicComponent _ (LinearMap.mulRight Rᵐᵒᵖ (op r)) hz
  let Lr : R → Module.End Rᵐᵒᵖ H := fun r =>
    (LinearMap.mulRight Rᵐᵒᵖ (op r)).restrict (fun z hz => hHinv r z hz)
  have hLr : ∀ r (z : H), (Lr r z : Rᵐᵒᵖ) = op (r * (z : Rᵐᵒᵖ).unop) := fun _ _ => rfl
  let L : Submonoid (Module.End Rᵐᵒᵖ H) :=
    { carrier := Set.range Lr
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a * b, LinearMap.ext fun z => Subtype.ext (by
          simp only [mul_apply_eq_comp, hLr, unop_op, mul_assoc])⟩
      one_mem' := ⟨1, LinearMap.ext fun z => Subtype.ext (by simp [hLr])⟩ }
  -- the cut property from right duality
  have hcut : ∀ (X : Submodule Rᵐᵒᵖ H) (y : H), y ∉ X →
      ∃ f ∈ L, (∀ x ∈ X, f x = 0) ∧ f y ≠ 0 := by
    intro X y hy
    have hy' : op (y : Rᵐᵒᵖ).unop ∉ (X.map H.subtype : Ideal Rᵐᵒᵖ) := by
      rw [op_unop]
      rintro ⟨z, hz, hzy⟩
      exact hy (Subtype.ext hzy ▸ hz)
    obtain ⟨a, ha, hay⟩ := hd _ _ hy'
    refine ⟨Lr a, ⟨a, rfl⟩, fun x hx => Subtype.ext ?_, fun h => hay ?_⟩
    · have hx0 := ha _ ⟨x, hx, rfl⟩
      rw [Submodule.subtype_apply] at hx0
      rw [hLr, hx0, op_zero]
      rfl
    · have := congrArg (fun z : H => (z : Rᵐᵒᵖ).unop) h
      simpa [hLr] using this
  -- `H ≠ 0`: duality embeds `R/N` as a right ideal
  have : Nontrivial H := by
    have h1 : op (1 : R) ∉ N := fun h => hN.ne_top ((Ideal.eq_top_iff_one N).mpr h)
    obtain ⟨k, hk, hk1⟩ := hd N 1 h1
    rw [mul_one] at hk1
    let φ := LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (op k)
    have hker : N = LinearMap.ker φ := by
      refine hN.eq_of_le (fun h => ?_) fun n hn => ?_
      · have h1' : (1 : Rᵐᵒᵖ) ∈ LinearMap.ker φ := h ▸ Submodule.mem_top
        apply hk1
        simpa [φ] using congrArg unop (LinearMap.mem_ker.mp h1')
      · rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul, ← op_unop n,
          ← op_mul, hk _ hn, op_zero]
    have hle : LinearMap.range φ ≤ H :=
      le_sSup ⟨((Submodule.quotEquivOfEq _ _ hker).trans φ.quotKerEquivRange).symm⟩
    have hkH : op k ∈ H := hle ⟨1, by simp [φ]⟩
    exact nontrivial_of_ne (⟨op k, hkH⟩ : H) 0 fun h => hk1 (by
      simpa using congrArg (fun z : H => (z : Rᵐᵒᵖ).unop) h)
  obtain ⟨B, hBinv, hB0, f, ⟨a₀, rfl⟩, hK1, hK2⟩ :=
    exists_generic (IsIsotypicOfType.isotypicComponent _ _ _) L hcut
  -- transfer to right ideals of `R`
  set B' : Submodule Rᵐᵒᵖ Rᵐᵒᵖ := Submodule.map H.subtype B with hB'
  have hB'H : B' ≤ H := fun z ⟨w, _, hw⟩ => hw ▸ w.property
  have hB'left : ∀ w ∈ B', ∀ r : R, op (r * w.unop) ∈ B' := by
    rintro _ ⟨w, hw, rfl⟩ r
    exact ⟨Lr r w, hBinv _ ⟨r, rfl⟩ w hw, hLr r w⟩
  have hmemB : ∀ w (hw : w ∈ B'), (⟨w, hB'H hw⟩ : H) ∈ B := by
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  have K1 : ∀ C : Ideal Rᵐᵒᵖ, (∀ w ∈ C, ∀ r : R, op (r * w.unop) ∈ C) → C ≠ ⊥ → C ≤ B' →
      ∃ c : R, op c ∈ C ∧ a₀ * c ≠ 0 := by
    intro C hCl hC0 hCB
    have hinv : IsLInv L (Submodule.comap H.subtype C) := by
      rintro _ ⟨r, rfl⟩ z hz
      change ((Lr r z : H) : Rᵐᵒᵖ) ∈ C
      rw [hLr]
      exact hCl _ hz r
    have hne : Submodule.comap H.subtype C ≠ ⊥ := by
      obtain ⟨z, hzC, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC0
      intro h
      have : (⟨z, hB'H (hCB hzC)⟩ : H) ∈ Submodule.comap H.subtype C := hzC
      rw [h, Submodule.mem_bot] at this
      exact hz0 (congrArg Subtype.val this)
    have hle : Submodule.comap H.subtype C ≤ B := fun z hz => hmemB _ (hCB hz)
    obtain ⟨c, hcC, hc⟩ := hK1 _ hinv hne hle
    refine ⟨(c : Rᵐᵒᵖ).unop, by simpa using hcC, fun h => hc (Subtype.ext ?_)⟩
    rw [hLr, h, op_zero]
    rfl
  have K2 : ∀ b c : R, op b ∈ B' → op c ∈ B' → a₀ * c ≠ 0 → ∃ s : R, a₀ * b = a₀ * c * s := by
    intro b c hb hc hac
    obtain ⟨s, hs⟩ := hK2 _ (hmemB _ hb) _ (hmemB _ hc) (fun h => hac (by
      simpa [hLr] using congrArg (fun z : H => (z : Rᵐᵒᵖ).unop) h))
    refine ⟨s.unop, ?_⟩
    have := congrArg (fun z : H => (z : Rᵐᵒᵖ).unop) hs
    simpa [hLr, smul_eq_mul] using this
  have hB'right : ∀ c r : R, op c ∈ B' → op (c * r) ∈ B' := fun c r hc => by
    have := B'.smul_mem (op r) hc
    rwa [smul_eq_mul, ← op_mul] at this
  have hBl : ∀ z r : R, op z ∈ B' → op (r * z) ∈ B' := fun z r hz => by
    simpa only [unop_op] using hB'left _ hz r
  have hB'ne : B' ≠ ⊥ := by
    obtain ⟨z, hzB, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB0
    intro h
    have : (z : Rᵐᵒᵖ) ∈ B' := ⟨z, hzB, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact hz0 (Subtype.ext this)
  -- a nonzero element of `a₀ B`, generating a minimal right ideal
  obtain ⟨c₀, hc₀B, hc₀⟩ := K1 B' hB'left hB'ne le_rfl
  have huB : op (a₀ * c₀) ∈ B' := hBl _ _ hc₀B
  have hu : RMin (a₀ * c₀) := by
    refine ⟨hc₀, fun r hr => ?_⟩
    obtain ⟨s, hs⟩ := K2 c₀ (c₀ * r) hc₀B (hB'right _ _ hc₀B) (by rwa [← mul_assoc])
    exact ⟨s, by rw [mul_assoc a₀ c₀ r, ← hs]⟩
  set U : Submodule Rᵐᵒᵖ Rᵐᵒᵖ := Submodule.span Rᵐᵒᵖ {op (a₀ * c₀)} with hUdef
  have hUH : U ≤ H := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hB'H huB))
  have : IsSimpleModule Rᵐᵒᵖ U := isSimpleModule_iff_isAtom.mpr (isAtom_span_of_rMin hu)
  obtain ⟨e⟩ := isIsotypicOfType_submodule_iff.mp
    (IsIsotypicOfType.isotypicComponent Rᵐᵒᵖ Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ N)) U hUH
  -- the generator `x` of `U` with `r(x) = N`
  set x₀ : U := e.symm (Submodule.Quotient.mk 1) with hx₀
  set x : R := (x₀ : Rᵐᵒᵖ).unop with hxdef
  have hann : ∀ r : R, x * r = 0 ↔ op r ∈ N := by
    intro r
    have h1 : op (x * r) = ((op r • x₀ : U) : Rᵐᵒᵖ) := by
      rw [Submodule.coe_smul, smul_eq_mul, op_mul, hxdef, op_unop]
    rw [← op_eq_zero_iff, h1, ZeroMemClass.coe_eq_zero, hx₀, ← map_smul,
      LinearEquiv.map_eq_zero_iff, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      smul_eq_mul, mul_one]
  have hx0 : x ≠ 0 := fun h => hN.ne_top ((Ideal.eq_top_iff_one N).mpr (by
    simpa using (hann 1).mp (by rw [h, zero_mul])))
  have hxmin : RMin x := by
    refine ⟨hx0, fun r hr => ?_⟩
    obtain ⟨y, i, hi, hyi⟩ := hN.exists_inv (x := op r) (fun h => hr ((hann r).mpr h))
    refine ⟨y.unop, ?_⟩
    have hxi : x * i.unop = 0 := (hann i.unop).mpr (by rwa [op_unop])
    have h2 := congrArg (fun z : Rᵐᵒᵖ => x * z.unop) hyi
    simp only [unop_add, unop_mul, unop_op, unop_one, mul_add, mul_one, hxi, add_zero] at h2
    rw [mul_assoc, h2]
  obtain ⟨t, ht⟩ : ∃ t : R, x = a₀ * c₀ * t := by
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp x₀.property
    refine ⟨s.unop, ?_⟩
    rw [hxdef, ← hs, smul_eq_mul, unop_mul, unop_op]
  have hc₁B : op (c₀ * t) ∈ B' := hB'right _ _ hc₀B
  have hac₁ : a₀ * (c₀ * t) = x := by rw [ht, mul_assoc]
  have hxB : op x ∈ B' := hac₁ ▸ hBl _ _ hc₁B
  -- every nonzero two-sided ideal `R y R ⊆ B` sees `a₀`
  have hsee : ∀ y : R, op y ∈ B' → y ≠ 0 → ∃ r : R, a₀ * (r * y) ≠ 0 := by
    intro y hyB hy0
    have hne : twoSpan y ≠ ⊥ := fun h => hy0 (by
      have := op_mem_twoSpan y
      rw [h, Submodule.mem_bot, op_eq_zero_iff] at this
      exact this)
    obtain ⟨c, hcC, hc⟩ := K1 (twoSpan y) (fun w hw r => twoSpan_left hw r) hne
      (twoSpan_le hB'left hyB)
    exact exists_ne_of_twoSpan hcC hc
  obtain ⟨r₁, hr₁⟩ := hsee x hxB hx0
  refine ⟨x, a₀ * r₁, ⟨hxmin, hann, by rwa [mul_assoc], fun r => ?_, fun b hb => ?_⟩⟩
  · -- `proj`
    obtain ⟨s, hs⟩ := K2 _ (c₀ * t) (hBl _ (r₁ * r) hxB) hc₁B (by rwa [hac₁])
    rw [hac₁] at hs
    exact ⟨s, by rw [← hs]; simp only [mul_assoc]⟩
  · -- `back`
    have hbxB : op (b * x) ∈ B' := hBl _ _ hxB
    obtain ⟨r₂, hr₂⟩ := hsee (b * x) hbxB hb
    obtain ⟨s, hs⟩ := K2 (c₀ * t) (r₂ * (b * x)) hc₁B (hBl _ _ hbxB) hr₂
    rw [hac₁] at hs
    have h1 : op (a₀ * (r₂ * (b * x))) ∈ twoSpan (b * x) := by
      have := twoSpan_left (op_mem_twoSpan (b * x)) (a₀ * r₂)
      rwa [unop_op, mul_assoc] at this
    have hxC : op x ∈ twoSpan (b * x) := by
      have := (twoSpan (b * x)).smul_mem (op s) h1
      rwa [smul_eq_mul, ← op_mul, ← hs] at this
    obtain ⟨r₃, hr₃⟩ := exists_ne_of_twoSpan hxC (by rwa [mul_assoc])
    exact ⟨r₃, by simpa only [mul_assoc] using hr₃⟩

end ACCPDual

end DartLean
