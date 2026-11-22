module

public import DartLean.Slop.FreeAlgebra.FreeAlgebraWords
public import DartLean.Slop.RingProperties.P_94.Def
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import DartLean.Slop.Localization.OreCentralMultiple
public import DartLean.Slop.Localization.OreOfRegularUnits

@[expose] public section

/-!
# Menal's ring: the Ore condition is not Morita invariant

P. Menal, *Morita equivalence and quotient rings*, Results in Math. **13** (1988) 137–139, builds a
**classical** ring `R` (every non-zero-divisor is invertible, so `R` is left and right Ore) with
`Mₙ(R)` neither left nor right Ore for every `n > 1`.  His `R` is `F ⋉ (D/(V ⊔ V))` for a skew
field `D` produced by Cohn's fir theory; DART records the `n = 2`, `K = ℚ` case as
`RING_000196` / `RING_000197`.

Cohn's theory is out of reach in Mathlib, but it is **not needed**: the skew field only ever
serves to produce an `F`-bimodule `M` with three properties, and those can be had by hand.  This
file carries out that replacement.  With `A` the free algebra on `σ`:

```
Quo f    = A ⧸ A·f                     -- left A-module
L        = ∀ f : A, Quo f              -- one summand for every f at once
MenalMod = L ⊗[K] A                    -- A-bimodule: A on L on the left, on A on the right
MenalRing = A ⋉ MenalMod               -- `TrivSqZeroExt`
```

The three properties are:

* `exists_ne_zero_smul_eq_zero` — every non-unit `f` of `A` annihilates something nonzero (the
  class of `1` in the `f`-th factor of `L`): this makes `MenalRing` **classical**
  (`isUnit_of_mem_nonZeroDivisors`), hence Ore on both sides;
* `left_inj` — a `2 × 2` matrix of distinct generators acts injectively on `MenalMod²` on the left
  (this is `FA.key_lemma`, spread over the factors of `L` and then over `⊗ A` by flatness);
* `right_inj` — and on the right (this is the easy `FA.mul_gen_add_eq_zero`).

Consequences: `not_nonempty_oreSet_matrix` and `not_nonempty_oreSet_matrix_op`
(`M₂(MenalRing)` is neither left nor right Ore), packaged over `ℚ` as
`ore_not_morita_invariant`.

Nothing in this file is a formalization of DART's `RING_000196`, which uses a *different*
bimodule.
-/

namespace DartLean

namespace Menal

open MonoidAlgebra TensorProduct MulOpposite

variable (K : Type*) [Field K] (σ : Type*)

/-- `A ⧸ A·f`, a cyclic left module over the free algebra. -/
abbrev Quo (f : FA K σ) := (FA K σ) ⧸ (Submodule.span (FA K σ) {f})

/-- The left `A`-module `∏_f A ⧸ A·f`: it has, for *every* `f` at once, a nonzero element killed
by `f`.  This is the concrete stand-in for `D/(V ⊔ V)` as a left module. -/
abbrev L := ∀ f : FA K σ, Quo K σ f

/-- The `A`-bimodule `L ⊗_K A`: the free algebra acts on `L` on the left and on the tensor factor
`A` on the right. -/
abbrev MenalMod := TensorProduct K (L K σ) (FA K σ)

variable {K σ}

/-- The right action of `A` on `L ⊗_K A`, as a ring map into the `K`-linear endomorphisms. -/
noncomputable def rightEnd : (FA K σ)ᵐᵒᵖ →+* Module.End K (MenalMod K σ) where
  toFun a := LinearMap.lTensor (L K σ) (LinearMap.mulRight K a.unop)
  map_one' := by
    refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | tmul l u => simp
    | add x y hx hy => simp
  map_mul' a b := by
    refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | tmul l u => simp [mul_assoc]
    | add x y hx hy =>
        simp only [map_add, mul_apply_eq_comp] at hx hy ⊢
        rw [hx, hy]
  map_zero' := by
    refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | tmul l u => simp
    | add x y hx hy => simp
  map_add' a b := by
    refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | tmul l u => simp [mul_add, TensorProduct.tmul_add]
    | add x y hx hy =>
        simp only [map_add, LinearMap.add_apply] at hx hy ⊢
        rw [hx, hy]

noncomputable instance : Module (FA K σ)ᵐᵒᵖ (MenalMod K σ) :=
  Module.compHom _ (rightEnd (K := K) (σ := σ))

theorem op_smul_def (a : FA K σ) (z : MenalMod K σ) :
    (op a) • z = LinearMap.lTensor (L K σ) (LinearMap.mulRight K a) z := rfl

@[simp] theorem op_smul_tmul (a : FA K σ) (l : L K σ) (u : FA K σ) :
    (op a) • (l ⊗ₜ[K] u) = l ⊗ₜ[K] (u * a) := rfl

@[simp] theorem smul_tmul_left (a : FA K σ) (l : L K σ) (u : FA K σ) :
    a • (l ⊗ₜ[K] u) = (a • l) ⊗ₜ[K] u := rfl

instance : SMulCommClass (FA K σ) (FA K σ)ᵐᵒᵖ (MenalMod K σ) where
  smul_comm a b z := by
    induction z using TensorProduct.inductionOn with
    | tmul l u =>
        have hb : b = op b.unop := rfl
        rw [hb, op_smul_tmul, smul_tmul_left, smul_tmul_left, op_smul_tmul]
    | add x y hx hy => simp only [smul_add, hx, hy]

/-! ### (M1) every non-unit annihilates something nonzero -/

/-- The `K`-linear functional `l ⊗ u ↦ ε(u) • l`, used only to see that `l ⊗ 1 ≠ 0`. -/
noncomputable def epsRight : MenalMod K σ →ₗ[K] L K σ :=
  (TensorProduct.rid K (L K σ)).toLinearMap ∘ₗ
    LinearMap.lTensor (L K σ) (FA.eps : FA K σ →ₐ[K] K).toLinearMap

@[simp] theorem epsRight_tmul (l : L K σ) (u : FA K σ) :
    epsRight (l ⊗ₜ[K] u) = FA.eps u • l := rfl

theorem tmul_one_ne_zero {l : L K σ} (hl : l ≠ 0) : l ⊗ₜ[K] (1 : FA K σ) ≠ 0 := by
  intro h
  apply hl
  have := congrArg (epsRight (K := K) (σ := σ)) h
  simpa using this

/-- **(M1)**  A non-unit of the free algebra annihilates a nonzero element of the bimodule:
the class of `1` in the `f`-th factor. -/
theorem exists_ne_zero_smul_eq_zero {f : FA K σ} (hf : ¬ IsUnit f) :
    ∃ m : MenalMod K σ, m ≠ 0 ∧ f • m = 0 := by
  classical
  set l : L K σ := Pi.single f (Submodule.Quotient.mk 1) with hl
  have hone : (Submodule.Quotient.mk 1 : Quo K σ f) ≠ 0 := by
    intro hc
    rw [Submodule.Quotient.mk_eq_zero] at hc
    obtain ⟨p, hp⟩ := Submodule.mem_span_singleton.mp hc
    exact hf (FA.isUnit_of_mul_eq_one (g := p) (by simpa [smul_eq_mul] using hp))
  refine ⟨l ⊗ₜ[K] 1, tmul_one_ne_zero ?_, ?_⟩
  · intro hc
    exact hone (by simpa [hl, Pi.single_apply] using congrFun hc f)
  · rw [smul_tmul_left]
    have hfl : f • l = 0 := by
      funext g
      rcases eq_or_ne g f with rfl | hg
      · simp only [hl, Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply]
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_span_singleton_self _
      · simp [hl, hg]
    rw [hfl, TensorProduct.zero_tmul]

/-! ### (M2) the left action of a two-row matrix of distinct generators -/

/-- The two rows, componentwise on `L = ∏_f A ⧸ A·f`: this is `FA.key_lemma`. -/
theorem L_left_inj [Finite σ] {a b c d : σ} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) {l₁ l₂ : L K σ}
    (h₁ : FA.gen (K := K) a • l₁ + FA.gen (K := K) b • l₂ = 0) (h₂ : FA.gen (K := K) c • l₁ + FA.gen (K := K) d • l₂ = 0) :
    l₁ = 0 ∧ l₂ = 0 := by
  have comp : ∀ f : FA K σ, l₁ f = 0 ∧ l₂ f = 0 := by
    intro f
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (l₁ f)
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (l₂ f)
    have mk_eq : ∀ (x y : σ), FA.gen (K := K) x • l₁ f + FA.gen (K := K) y • l₂ f
        = Submodule.Quotient.mk (FA.gen x * u + FA.gen y * v) := by
      intro x y
      rw [← hu, ← hv, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
        ← Submodule.Quotient.mk_add, smul_eq_mul, smul_eq_mul]
    have mem : ∀ (x y : σ), FA.gen (K := K) x • l₁ f + FA.gen (K := K) y • l₂ f = 0 →
        ∃ p : FA K σ, FA.gen x * u + FA.gen y * v = p * f := by
      intro x y hxy
      rw [mk_eq, Submodule.Quotient.mk_eq_zero] at hxy
      obtain ⟨p, hp⟩ := Submodule.mem_span_singleton.mp hxy
      exact ⟨p, by simpa [smul_eq_mul] using hp.symm⟩
    have e₁ := mem a b (by simpa using congrFun h₁ f)
    have e₂ := mem c d (by simpa using congrFun h₂ f)
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := FA.key_lemma hab hcd hac had hbc hbd e₁ e₂
    constructor
    · rw [← hu, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_span_singleton.mpr ⟨s, by simpa [smul_eq_mul] using hs.symm⟩
    · rw [← hv, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_span_singleton.mpr ⟨t, by simpa [smul_eq_mul] using ht.symm⟩
  exact ⟨funext fun f => (comp f).1, funext fun f => (comp f).2⟩

section LeftInj

variable {a b c d : σ}

/-- Left multiplication by an element of the free algebra, as a `K`-linear map on `L`. -/
noncomputable def lsmulL (x : FA K σ) : L K σ →ₗ[K] L K σ where
  toFun l := x • l
  map_add' l₁ l₂ := smul_add x l₁ l₂
  map_smul' c l := (smul_comm x c l)

@[simp] theorem lsmulL_apply (x : FA K σ) (l : L K σ) : lsmulL x l = x • l := rfl

/-- The two rows of the matrix `X`, as a `K`-linear endomorphism of `L × L`. -/
noncomputable def rowsL (a b c d : σ) : (L K σ × L K σ) →ₗ[K] (L K σ × L K σ) :=
  LinearMap.prod (LinearMap.coprod (lsmulL (FA.gen a)) (lsmulL (FA.gen b)))
    (LinearMap.coprod (lsmulL (FA.gen c)) (lsmulL (FA.gen d)))

@[simp] theorem rowsL_apply (a b c d : σ) (p : L K σ × L K σ) :
    rowsL a b c d p = (FA.gen (K := K) a • p.1 + FA.gen (K := K) b • p.2, FA.gen (K := K) c • p.1 + FA.gen (K := K) d • p.2) := rfl

/-- **(M2)**  A `2 × 2` matrix of four distinct generators acts injectively on `MenalMod²`
on the left. -/
theorem left_inj [Finite σ] (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) {z₁ z₂ : MenalMod K σ}
    (h₁ : FA.gen (K := K) a • z₁ + FA.gen (K := K) b • z₂ = 0) (h₂ : FA.gen (K := K) c • z₁ + FA.gen (K := K) d • z₂ = 0) :
    z₁ = 0 ∧ z₂ = 0 := by
  set e := TensorProduct.prodLeft K K (L K σ) (L K σ) (FA K σ) with he
  have hSinj : Function.Injective (rowsL (K := K) a b c d) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    rw [rowsL_apply, Prod.ext_iff] at hp
    obtain ⟨h1, h2⟩ := hp
    obtain ⟨u, v⟩ := L_left_inj hab hcd hac had hbc hbd h1 h2
    exact Prod.ext u v
  have hRT := Module.Flat.rTensor_preserves_injective_linearMap
    (M := FA K σ) (rowsL (K := K) a b c d) hSinj
  have hinter : ∀ w : (L K σ × L K σ) ⊗[K] (FA K σ),
      e (LinearMap.rTensor (FA K σ) (rowsL a b c d) w)
        = (FA.gen (K := K) a • (e w).1 + FA.gen (K := K) b • (e w).2,
           FA.gen (K := K) c • (e w).1 + FA.gen (K := K) d • (e w).2) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul p u =>
        obtain ⟨p₁, p₂⟩ := p
        simp only [LinearMap.rTensor_tmul, rowsL_apply, he, TensorProduct.prodLeft_tmul,
          smul_tmul_left]
        rw [TensorProduct.add_tmul, TensorProduct.add_tmul]
    | add x y hx hy =>
        simp only [map_add, hx, hy, Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk]
        rw [Prod.ext_iff]
        constructor <;> abel_nf
  set y := e.symm (z₁, z₂) with hy
  have hEy : e y = (z₁, z₂) := e.apply_symm_apply _
  have hzero : LinearMap.rTensor (FA K σ) (rowsL a b c d) y = 0 := by
    refine e.injective ?_
    rw [hinter, hEy, map_zero]
    simp [h₁, h₂]
  have hy0 : y = 0 := hRT (by rw [hzero]; exact (map_zero _).symm)
  have : (z₁, z₂) = ((0 : MenalMod K σ), (0 : MenalMod K σ)) := by
    rw [← hEy, hy0, map_zero, Prod.mk_zero_zero]
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

end LeftInj

/-! ### (M3) the right action of two distinct generators -/

/-- Right multiplication by `u * gen a + v * gen b`, as a `K`-linear map `A × A → A`. -/
noncomputable def rowsR (a b : σ) : (FA K σ × FA K σ) →ₗ[K] FA K σ :=
  LinearMap.coprod (LinearMap.mulRight K (FA.gen a)) (LinearMap.mulRight K (FA.gen b))

@[simp] theorem rowsR_apply (a b : σ) (p : FA K σ × FA K σ) :
    rowsR a b p = p.1 * FA.gen (K := K) a + p.2 * FA.gen (K := K) b := rfl

/-- **(M3)**  Two distinct generators act injectively on `MenalMod²` on the right. -/
theorem right_inj {a b : σ} (hab : a ≠ b) {z₁ z₂ : MenalMod K σ}
    (h : (op (FA.gen (K := K) a)) • z₁ + (op (FA.gen (K := K) b)) • z₂ = 0) : z₁ = 0 ∧ z₂ = 0 := by
  set e := TensorProduct.prodRight K K (L K σ) (FA K σ) (FA K σ) with he
  have hSinj : Function.Injective (rowsR (K := K) a b) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    rw [rowsR_apply] at hp
    obtain ⟨u, v⟩ := FA.mul_gen_add_eq_zero hab hp
    exact Prod.ext u v
  have hLT := Module.Flat.lTensor_preserves_injective_linearMap
    (M := L K σ) (rowsR (K := K) a b) hSinj
  have hinter : ∀ w : (L K σ) ⊗[K] (FA K σ × FA K σ),
      LinearMap.lTensor (L K σ) (rowsR a b) w
        = (op (FA.gen (K := K) a)) • (e w).1 + (op (FA.gen (K := K) b)) • (e w).2 := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul l p =>
        obtain ⟨u, v⟩ := p
        simp only [LinearMap.lTensor_tmul, rowsR_apply, he, TensorProduct.prodRight_tmul,
          op_smul_tmul]
        rw [TensorProduct.tmul_add]
    | add x y hx hy =>
        simp only [map_add, hx, hy, Prod.fst_add, Prod.snd_add, smul_add]
        abel
  set y := e.symm (z₁, z₂) with hy
  have hEy : e y = (z₁, z₂) := e.apply_symm_apply _
  have hzero : LinearMap.lTensor (L K σ) (rowsR a b) y = 0 := by
    rw [hinter, hEy]
    simpa using h
  have hy0 : y = 0 := hLT (by rw [hzero]; exact (map_zero _).symm)
  have : (z₁, z₂) = ((0 : MenalMod K σ), (0 : MenalMod K σ)) := by
    rw [← hEy, hy0, map_zero, Prod.mk_zero_zero]
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-! ### The ring `A ⋉ (L ⊗ A)` and its non-zero-divisors -/

variable (K σ)

/-- **Menal's ring**, Cohn-free: the trivial extension of the free algebra by `L ⊗_K A`. -/
abbrev MenalRing := TrivSqZeroExt (FA K σ) (MenalMod K σ)

variable {K σ}

open TrivSqZeroExt

/-- **The ring is classical**: every non-zero-divisor is a unit.  (Menal's first step, with
`f⁻¹ ∈ V ⊔ V ⟹ f ∈ K` replaced by `A·f = A ⟹ f` a unit.) -/
theorem isUnit_of_mem_nonZeroDivisors {r : MenalRing K σ} (hr : r ∈ nonZeroDivisors _) :
    IsUnit r := by
  refine (isUnit_iff_isUnit_fst (x := r)).mpr ?_
  by_contra hf
  obtain ⟨m, hm0, hm⟩ := exists_ne_zero_smul_eq_zero hf
  have hzero : r * (inr m : MenalRing K σ) = 0 := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp [hm]
  have hL : ∀ y : MenalRing K σ, r * y = 0 → y = 0 := (Submonoid.mem_inf.mp hr).1
  have hz := hL _ hzero
  exact hm0 (by simpa using congrArg TrivSqZeroExt.snd hz)

/-- A **classical** ring — one in which every non-zero-divisor is invertible — is (left) Ore:
take `oreDenom = 1` and `oreNum r s = r s⁻¹`. -/
@[instance_reducible]
noncomputable def oreSetOfIsUnit {R : Type*} [Ring R]
    (h : ∀ s ∈ nonZeroDivisors R, IsUnit s) :
    OreLocalization.OreSet (nonZeroDivisors R) where
  ore_right_cancel r₁ r₂ s hrs := by
    refine ⟨1, ?_⟩
    have hu : (((h (s : R) s.property).unit : Rˣ) : R) = (s : R) := (h (s : R) s.property).unit_spec
    have h2 : r₁ * (((h (s : R) s.property).unit : Rˣ) : R) = r₂ * (((h (s : R) s.property).unit : Rˣ) : R) := by
      rw [hu]; exact hrs
    have := (Units.mul_left_inj _).mp h2
    rw [OneMemClass.coe_one, one_mul, one_mul, this]
  oreNum r s := r * ((((h (s : R) s.property).unit)⁻¹ : Rˣ) : R)
  oreDenom _ _ := 1
  ore_eq r s := by
    have hu : (((h (s : R) s.property).unit : Rˣ) : R) = (s : R) := (h (s : R) s.property).unit_spec
    rw [OneMemClass.coe_one, one_mul]
    calc r
        = r * ((((h (s : R) s.property).unit)⁻¹ : Rˣ) : R) * (((h (s : R) s.property).unit : Rˣ) : R) := by
          rw [mul_assoc, Units.inv_mul, mul_one]
      _ = r * ((((h (s : R) s.property).unit)⁻¹ : Rˣ) : R) * (s : R) := by rw [hu]

/-- `MenalRing` is left Ore. -/
@[instance_reducible]
noncomputable def menalOreSet : OreLocalization.OreSet (nonZeroDivisors (MenalRing K σ)) :=
  oreSetOfIsUnit (R := MenalRing K σ) fun _ hs => isUnit_of_mem_nonZeroDivisors hs

/-! ### The `2 × 2` matrix ring is neither left nor right Ore -/

/-- The matrix `X = ((x_ij))` of four generators, sitting in `M₂(MenalRing)`. -/
noncomputable def XMat (a b c d : σ) : Matrix (Fin 2) (Fin 2) (MenalRing K σ) :=
  !![inl (FA.gen a), inl (FA.gen b); inl (FA.gen c), inl (FA.gen d)]

theorem col_right {a b : σ} (hab : a ≠ b) {x y : MenalRing K σ}
    (h : x * inl (FA.gen a) + y * inl (FA.gen b) = 0) : x = 0 ∧ y = 0 := by
  have hfst : x.fst * FA.gen a + y.fst * FA.gen b = 0 := by
    simpa using congrArg TrivSqZeroExt.fst h
  have hsnd : (op (FA.gen (K := K) a)) • x.snd + (op (FA.gen (K := K) b)) • y.snd = 0 := by
    simpa using congrArg TrivSqZeroExt.snd h
  obtain ⟨h1, h2⟩ := FA.mul_gen_add_eq_zero hab hfst
  obtain ⟨h3, h4⟩ := right_inj hab hsnd
  exact ⟨TrivSqZeroExt.ext h1 h3, TrivSqZeroExt.ext h2 h4⟩

theorem col_left [Finite σ] {a b c d : σ} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) {x y : MenalRing K σ}
    (h₁ : inl (FA.gen a) * x + inl (FA.gen b) * y = 0)
    (h₂ : inl (FA.gen c) * x + inl (FA.gen d) * y = 0) : x = 0 ∧ y = 0 := by
  have hfst : FA.gen a * x.fst + FA.gen b * y.fst = 0 := by
    simpa using congrArg TrivSqZeroExt.fst h₁
  have hsnd₁ : FA.gen (K := K) a • x.snd + FA.gen (K := K) b • y.snd = 0 := by
    simpa using congrArg TrivSqZeroExt.snd h₁
  have hsnd₂ : FA.gen (K := K) c • x.snd + FA.gen (K := K) d • y.snd = 0 := by
    simpa using congrArg TrivSqZeroExt.snd h₂
  obtain ⟨h1, h2⟩ := FA.gen_mul_add_eq_zero hab hfst
  obtain ⟨h3, h4⟩ := left_inj hab hcd hac had hbc hbd hsnd₁ hsnd₂
  exact ⟨TrivSqZeroExt.ext h1 h3, TrivSqZeroExt.ext h2 h4⟩

theorem XMat_mem_nonZeroDivisors [Finite σ] {a b c d : σ} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    XMat (K := K) a b c d ∈ nonZeroDivisors (Matrix (Fin 2) (Fin 2) (MenalRing K σ)) := by
  refine Submonoid.mem_inf.mpr ⟨?_, ?_⟩
  · -- left: `X * z = 0 → z = 0`, by the Key Lemma
    intro z hz
    have hrow : ∀ j, inl (FA.gen a) * z 0 j + inl (FA.gen b) * z 1 j = 0 ∧
        inl (FA.gen c) * z 0 j + inl (FA.gen d) * z 1 j = 0 := by
      intro j
      constructor
      · simpa [XMat, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hz 0) j
      · simpa [XMat, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hz 1) j
    refine Matrix.ext fun i j => ?_
    obtain ⟨h1, h2⟩ := col_left hab hcd hac had hbc hbd (hrow j).1 (hrow j).2
    fin_cases i
    · simpa using h1
    · simpa using h2
  · -- right: `z * X = 0 → z = 0`, from the first column alone
    intro z hz
    have hcol : ∀ i, z i 0 * inl (FA.gen a) + z i 1 * inl (FA.gen c) = 0 := by
      intro i
      simpa [XMat, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hz i) 0
    refine Matrix.ext fun i j => ?_
    obtain ⟨h1, h2⟩ := col_right hac (hcol i)
    fin_cases j
    · simpa using h1
    · simpa using h2

/-- A matrix all of whose entries lie in the square-zero ideal squares to zero. -/
theorem mul_self_eq_zero_of_fst_eq_zero {z : Matrix (Fin 2) (Fin 2) (MenalRing K σ)}
    (h : ∀ i j, (z i j).fst = 0) : z * z = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  refine TrivSqZeroExt.ext ?_ ?_ <;>
    simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, h]

theorem eq_zero_of_mem_nonZeroDivisors_of_fst_eq_zero
    {z : Matrix (Fin 2) (Fin 2) (MenalRing K σ)}
    (hz : z ∈ nonZeroDivisors (Matrix (Fin 2) (Fin 2) (MenalRing K σ)))
    (h : ∀ i j, (z i j).fst = 0) : False := by
  have hL : ∀ y, z * y = 0 → y = 0 := (Submonoid.mem_inf.mp hz).1
  have hz0 : z = 0 := hL z (mul_self_eq_zero_of_fst_eq_zero h)
  have : (1 : Matrix (Fin 2) (Fin 2) (MenalRing K σ)) = 0 := by
    refine hL 1 ?_
    rw [hz0, zero_mul]
  exact one_ne_zero this

/-- **`M₂(MenalRing)` is not left Ore.**  Menal's second step: `X` and `X'` are regular, but
`d · X = n · X'` forces the free-algebra part of `d` to vanish, so `d² = 0` and `d` is not
regular. -/
theorem not_nonempty_oreSet_matrix [Finite σ] {a b c d a' b' c' d' : σ}
    (_hab : a ≠ b) (_hcd : c ≠ d) (hac : a ≠ c) (_had : a ≠ d) (_hbc : b ≠ c) (_hbd : b ≠ d)
    (hab' : a' ≠ b') (hcd' : c' ≠ d') (hac' : a' ≠ c') (had' : a' ≠ d') (hbc' : b' ≠ c')
    (hbd' : b' ≠ d')
    (h1 : a ≠ a') (h2 : a ≠ c') (h3 : c ≠ a') (h4 : c ≠ c') :
    ¬ Nonempty (OreLocalization.OreSet
      (nonZeroDivisors (Matrix (Fin 2) (Fin 2) (MenalRing K σ)))) := by
  rintro ⟨inst⟩
  set S := nonZeroDivisors (Matrix (Fin 2) (Fin 2) (MenalRing K σ)) with hS
  have hmem' : XMat (K := K) a' b' c' d' ∈ S :=
    XMat_mem_nonZeroDivisors hab' hcd' hac' had' hbc' hbd'
  set s : S := ⟨XMat (K := K) a' b' c' d', hmem'⟩ with hs
  set r : Matrix (Fin 2) (Fin 2) (MenalRing K σ) := XMat a b c d with hr
  have hore := inst.ore_eq r s
  set dd := inst.oreDenom r s with hdd
  set nn := inst.oreNum r s with hnn
  -- the free-algebra part of the first column of `dd · X = nn · X'`
  have hcol : ∀ i : Fin 2,
      ((dd : Matrix (Fin 2) (Fin 2) (MenalRing K σ)) i 0).fst = 0 ∧
      ((dd : Matrix (Fin 2) (Fin 2) (MenalRing K σ)) i 1).fst = 0 := by
    intro i
    have hentry := congrFun (congrFun hore i) 0
    have hfst : ((dd : Matrix (Fin 2) (Fin 2) (MenalRing K σ)) i 0).fst * FA.gen a
        + ((dd : Matrix (Fin 2) (Fin 2) (MenalRing K σ)) i 1).fst * FA.gen c
        = (nn i 0).fst * FA.gen a' + (nn i 1).fst * FA.gen c' := by
      simpa [hr, hs, XMat, Matrix.mul_apply, Fin.sum_univ_two, TrivSqZeroExt.fst_mul] using
        congrArg TrivSqZeroExt.fst hentry
    obtain ⟨e1, e2, _, _⟩ := FA.mul_gen_pair_eq hac hac' h1 h2 h3 h4 hfst
    exact ⟨e1, e2⟩
  refine eq_zero_of_mem_nonZeroDivisors_of_fst_eq_zero dd.property ?_
  intro i j
  fin_cases j
  · exact (hcol i).1
  · exact (hcol i).2

/-! ### The opposite side -/

/-- `MenalRing` is right Ore as well: `(MenalRing)ᵐᵒᵖ` is classical. -/
@[instance_reducible]
noncomputable def menalOreSetOp :
    OreLocalization.OreSet (nonZeroDivisors (MenalRing K σ)ᵐᵒᵖ) :=
  oreSetOfIsUnit (R := (MenalRing K σ)ᵐᵒᵖ)
    (DartLean.forall_isUnit_op_of_forall_isUnit fun _ hs => isUnit_of_mem_nonZeroDivisors hs)

/-- Abstract shape of the right-Ore refutation: if `X'` is regular and every solution of
`X · D = X' · N` has `D² = 0`, then `Rᵐᵒᵖ` has no Ore set on its non-zero-divisors. -/
theorem not_nonempty_oreSet_op_aux {R : Type*} [Ring R] [Nontrivial R] {X X' : R}
    (hX' : X' ∈ nonZeroDivisors R)
    (key : ∀ D N : R, X * D = X' * N → D * D = 0) :
    ¬ Nonempty (OreLocalization.OreSet (nonZeroDivisors Rᵐᵒᵖ)) := by
  rintro ⟨inst⟩
  have hmem : (op X') ∈ nonZeroDivisors Rᵐᵒᵖ := DartLean.OreCentralMultiple.op_mem_nonZeroDivisors hX'
  have hore := inst.ore_eq (op X) ⟨op X', hmem⟩
  set dd := inst.oreDenom (op X) ⟨op X', hmem⟩ with hdd
  set nn := inst.oreNum (op X) ⟨op X', hmem⟩ with hnn
  have h1 : X * (dd : Rᵐᵒᵖ).unop = X' * nn.unop := by
    have := congrArg MulOpposite.unop hore
    simpa using this
  have h3 := DartLean.OreCentralMultiple.unop_mem_nonZeroDivisors dd.property
  have hL : ∀ y : R, (dd : Rᵐᵒᵖ).unop * y = 0 → y = 0 := (Submonoid.mem_inf.mp h3).1
  have h4 : (dd : Rᵐᵒᵖ).unop = 0 := hL _ (key _ _ h1)
  exact one_ne_zero (hL 1 (by rw [h4, zero_mul]))

/-- **`M₂(MenalRing)` is not right Ore.**  The mirror of `not_nonempty_oreSet_matrix`: in the
opposite ring the Ore relation reads `X · D = X' · N`, and now it is the *rows* of `X` and `X'`
that use disjoint letters. -/
theorem not_nonempty_oreSet_matrix_op [Finite σ] {a b c d a' b' c' d' : σ}
    (hab : a ≠ b) (_hcd : c ≠ d) (_hac : a ≠ c) (_had : a ≠ d) (_hbc : b ≠ c) (_hbd : b ≠ d)
    (hab' : a' ≠ b') (hcd' : c' ≠ d') (hac' : a' ≠ c') (had' : a' ≠ d') (hbc' : b' ≠ c')
    (hbd' : b' ≠ d')
    (h1 : a ≠ a') (h2 : a ≠ b') (h3 : b ≠ a') (h4 : b ≠ b') :
    ¬ Nonempty (OreLocalization.OreSet
      (nonZeroDivisors (Matrix (Fin 2) (Fin 2) (MenalRing K σ))ᵐᵒᵖ)) := by
  refine not_nonempty_oreSet_op_aux (R := Matrix (Fin 2) (Fin 2) (MenalRing K σ))
    (X := XMat (K := K) a b c d) (X' := XMat (K := K) a' b' c' d')
    (XMat_mem_nonZeroDivisors hab' hcd' hac' had' hbc' hbd') ?_
  intro D N hDN
  have hrow : ∀ j : Fin 2, (D 0 j).fst = 0 ∧ (D 1 j).fst = 0 := by
    intro j
    have hentry := congrFun (congrFun hDN 0) j
    have hfst : FA.gen a * (D 0 j).fst + FA.gen b * (D 1 j).fst
        = FA.gen a' * (N 0 j).fst + FA.gen b' * (N 1 j).fst := by
      simpa [XMat, Matrix.mul_apply, Fin.sum_univ_two, TrivSqZeroExt.fst_mul] using
        congrArg TrivSqZeroExt.fst hentry
    obtain ⟨e1, e2, _, _⟩ := FA.gen_mul_pair_eq hab hab' h1 h2 h3 h4 hfst
    exact ⟨e1, e2⟩
  refine mul_self_eq_zero_of_fst_eq_zero ?_
  intro i j
  fin_cases i
  · exact (hrow j).1
  · exact (hrow j).2

/-! ### The concrete pair, in DART's language

`P_94` is `Nonempty (OreLocalization.OreSet R⁰)`, i.e. the **left** Ore condition, and
`P_94.right R = P_94.left Rᵐᵒᵖ` is the right one.  Over `ℚ` with eight free generators we get a
ring that is Ore on both sides whose `2 × 2` matrix ring is Ore on neither — exactly the pair
`RING_000196` / `RING_000197` is recorded for, though not those rings. -/

/-- The concrete Menal ring: `ℚ⟨g₀,…,g₇⟩ ⋉ (L ⊗_ℚ ℚ⟨g₀,…,g₇⟩)`. -/
noncomputable abbrev MenalQ : Type := MenalRing ℚ (Fin 8)

theorem P_94_MenalQ_left : P_94.left MenalQ := by
  dsimp [P_94, RingProperty.left]
  exact ⟨menalOreSet⟩

theorem P_94_MenalQ_right : P_94.right MenalQ := by
  dsimp [P_94, RingProperty.right]
  exact ⟨menalOreSetOp⟩

theorem not_P_94_matrix_left : ¬ P_94.left (Matrix (Fin 2) (Fin 2) MenalQ) := by
  dsimp [P_94, RingProperty.left]
  exact not_nonempty_oreSet_matrix (K := ℚ) (σ := Fin 8)
    (a := 0) (b := 1) (c := 2) (d := 3) (a' := 4) (b' := 5) (c' := 6) (d' := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem not_P_94_matrix_right : ¬ P_94.right (Matrix (Fin 2) (Fin 2) MenalQ) := by
  dsimp [P_94, RingProperty.right]
  exact not_nonempty_oreSet_matrix_op (K := ℚ) (σ := Fin 8)
    (a := 0) (b := 1) (c := 2) (d := 3) (a' := 4) (b' := 5) (c' := 6) (d' := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- **Menal's theorem, Cohn-free**: the Ore condition (`PROP_000094`) is not a Morita invariant. -/
theorem ore_not_morita_invariant :
    (P_94.left MenalQ ∧ P_94.right MenalQ) ∧
      (¬ P_94.left (Matrix (Fin 2) (Fin 2) MenalQ) ∧
        ¬ P_94.right (Matrix (Fin 2) (Fin 2) MenalQ)) :=
  ⟨⟨P_94_MenalQ_left, P_94_MenalQ_right⟩, ⟨not_P_94_matrix_left, not_P_94_matrix_right⟩⟩

end Menal

end DartLean
