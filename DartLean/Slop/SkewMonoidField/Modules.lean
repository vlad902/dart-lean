module

public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.RingTheory.SimpleRing.Basic

@[expose] public section

/-! # Modules over `R(F) = F ∗ M`: the canonical module and change of field

A left `R(F)`-module is an `F`-space `N` with a monoid action of `M` such that
`m(fn) = m(f)m(n)`; `F` itself is the canonical module.

* `rAct` — the canonical action `(Σ f_m m) ⬝ g = Σ f_m m(g)` of `R(F)` on `F`, and the module
  `Can F M` (a type synonym of `F`; not an instance on `F` itself, to avoid an `SMul R R` diamond).
* `mapRingHom σ` — an `M`-equivariant ring map `σ : F →+* F'` induces `R(F) →+* R(F')`
  (coefficientwise), and `σ (r ⬝ g) = mapRingHom σ r ⬝ σ g`.
* `exists_mapRingHom_eq` — an element of `R(F')` with all coefficients in `σ(F)` comes from
  `R(F)`.
-/

open SkewMonoidAlgebra

namespace DartLean

namespace SkewMonoidField

variable {F : Type*} [Field F] {M : Type*} [Monoid M] [MulSemiringAction M F]

/-! ### The canonical module -/

variable (F M) in
/-- The representation of `R(F)` on `F`: `f m ↦ (g ↦ f · m(g))`. -/
noncomputable def canonicalRep : SkewMonoidAlgebra F M →+* Module.End ℤ F :=
  liftNCRingHom (Algebra.lmul ℤ F).toRingHom (DistribMulAction.toModuleEnd ℤ F) (by
    intro x y
    ext g
    simp [smul_mul'])

theorem canonicalRep_single (m : M) (a g : F) : canonicalRep F M (single m a) g = a * (m • g) := by
  simp [canonicalRep, liftNCRingHom]

/-- The canonical action `r ⬝ g` of `R(F)` on `F`: `(Σ f_m m) ⬝ g = Σ f_m m(g)`.

It is deliberately **not** an instance `Module (SkewMonoidAlgebra F M) F`: together with
Mathlib's coefficientwise `SMul S (SkewMonoidAlgebra k G)` (for `[SMulZeroClass S k]`) such an
instance would create a second, non-defeq `SMul R R`. The module is available as the type
synonym `Can F M`. -/
noncomputable def rAct (r : SkewMonoidAlgebra F M) (g : F) : F := canonicalRep F M r g

@[simp] theorem rAct_single (m : M) (a g : F) :
    rAct (single m a : SkewMonoidAlgebra F M) g = a * (m • g) :=
  canonicalRep_single m a g

@[simp] theorem rAct_one (g : F) : rAct (1 : SkewMonoidAlgebra F M) g = g := by
  simp [rAct]

theorem rAct_mul (r s : SkewMonoidAlgebra F M) (g : F) : rAct (r * s) g = rAct r (rAct s g) := by
  simp [rAct]

@[simp] theorem rAct_add (r s : SkewMonoidAlgebra F M) (g : F) :
    rAct (r + s) g = rAct r g + rAct s g := by
  simp [rAct]

@[simp] theorem rAct_zero (g : F) : rAct (0 : SkewMonoidAlgebra F M) g = 0 := by
  simp [rAct]

@[simp] theorem rAct_add_right (r : SkewMonoidAlgebra F M) (g h : F) :
    rAct r (g + h) = rAct r g + rAct r h := map_add _ g h

@[simp] theorem rAct_zero_right (r : SkewMonoidAlgebra F M) : rAct r (0 : F) = 0 := map_zero _

@[simp] theorem rAct_neg_right (r : SkewMonoidAlgebra F M) (g : F) : rAct r (-g) = -rAct r g :=
  map_neg _ g

theorem rAct_sum {ι : Type*} (s : Finset ι) (r : ι → SkewMonoidAlgebra F M) (g : F) :
    rAct (∑ i ∈ s, r i) g = ∑ i ∈ s, rAct (r i) g := by
  simp [rAct, _root_.map_sum, LinearMap.sum_apply]

theorem rAct_sum_right {ι : Type*} (s : Finset ι) (r : SkewMonoidAlgebra F M) (g : ι → F) :
    rAct r (∑ i ∈ s, g i) = ∑ i ∈ s, rAct r (g i) := map_sum _ g s

/-- The canonical action is cyclic: any nonzero `h` generates. -/
theorem rAct_single_one_div (g : F) {h : F} (hh : h ≠ 0) :
    rAct (single 1 (g / h) : SkewMonoidAlgebra F M) h = g := by
  simp [div_mul_cancel₀ _ hh]

/-- The **canonical left `R(F)`-module**: a type synonym for `F` (see `rAct`). -/
def Can (F : Type*) (_M : Type*) : Type _ := F

namespace Can

noncomputable instance : AddCommGroup (Can F M) := inferInstanceAs (AddCommGroup F)

noncomputable instance : Module (SkewMonoidAlgebra F M) (Can F M) :=
  Module.compHom F (canonicalRep F M)

variable (F M) in
/-- The identity `F ≃+ Can F M`. -/
def equiv : F ≃+ Can F M := AddEquiv.refl F

theorem smul_equiv (r : SkewMonoidAlgebra F M) (g : F) :
    r • equiv F M g = equiv F M (rAct r g) := rfl

theorem smul_def (r : SkewMonoidAlgebra F M) (g : Can F M) :
    r • g = equiv F M (rAct r ((equiv F M).symm g)) := rfl

end Can

/-! ### Change of field -/

section Map

variable {F' : Type*} [Field F'] [MulSemiringAction M F']

/-- An `M`-equivariant ring map `σ : F → F'` induces `R(F) →+* R(F')`, coefficientwise. -/
noncomputable def mapRingHom (σ : F →+* F') (hσ : ∀ (m : M) (f : F), σ (m • f) = m • σ f) :
    SkewMonoidAlgebra F M →+* SkewMonoidAlgebra F' M :=
  liftNCRingHom ((singleOneRingHom (G := M)).comp σ) (of F' M) (by
    intro x y
    simp [singleOneRingHom, single_mul_single, hσ])

variable (σ : F →+* F') (hσ : ∀ (m : M) (f : F), σ (m • f) = m • σ f)

@[simp] theorem mapRingHom_single (m : M) (a : F) :
    mapRingHom σ hσ (single m a) = single m (σ a) := by
  simp [mapRingHom, liftNCRingHom, singleOneRingHom, single_mul_single]

theorem coeff_mapRingHom (r : SkewMonoidAlgebra F M) (m : M) :
    (mapRingHom σ hσ r).coeff m = σ (r.coeff m) := by
  classical
  induction r using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single n a =>
    rw [mapRingHom_single, coeff_single_apply, coeff_single_apply]
    split_ifs <;> simp
  | add x y hx hy => rw [map_add, coeff_add, coeff_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy,
      map_add]

/-- `σ` intertwines the canonical actions: `σ (r ⬝ g) = σ_*(r) ⬝ σ g`. -/
theorem map_rAct (r : SkewMonoidAlgebra F M) (g : F) :
    σ (rAct r g) = rAct (mapRingHom σ hσ r) (σ g) := by
  induction r using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single m a => simp [hσ]
  | add x y hx hy => rw [rAct_add, map_add, hx, hy, map_add, rAct_add]

theorem mapRingHom_injective : Function.Injective (mapRingHom σ hσ) := by
  intro x y h
  ext m
  have := congrArg (fun r => r.coeff m) h
  simp only [coeff_mapRingHom] at this
  exact σ.injective this

/-- An element of `R(F')` all of whose coefficients lie in `σ(F)` comes from `R(F)`. -/
theorem exists_mapRingHom_eq (r : SkewMonoidAlgebra F' M)
    (hr : ∀ m ∈ r.support, r.coeff m ∈ Set.range σ) :
    ∃ r' : SkewMonoidAlgebra F M, mapRingHom σ hσ r' = r := by
  classical
  choose! g hg using hr
  refine ⟨∑ m ∈ r.support, single m (g m), ?_⟩
  rw [_root_.map_sum]
  conv_rhs => rw [← sum_coeff_single r]
  simp only [mapRingHom_single]
  rw [Finsupp.sum, support_coeff]
  exact Finset.sum_congr rfl fun m hm => by rw [hg m hm]

end Map

end SkewMonoidField

end DartLean
