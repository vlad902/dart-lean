module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

namespace DartLean

universe u

/-! # The `K`-dual of a cyclic flat left module is an injective right module

Let `A` be an algebra over a field `K` and `M` a left `A`-module which is also a `K`-module
compatibly.  Then `Hom_K(M, K)` is a **right** `A`-module (a left `Aᵐᵒᵖ`-module) via
`(φ · a)(m) = φ (a • m)`.

`baer_dual_of_cyclic` shows it satisfies **Baer's criterion** provided `M` is cyclic, say
`M = A m₀`, and the generator satisfies the one-element *equational criterion for flatness*

  `a • m₀ = 0  →  ∃ p, a * p = a ∧ p • m₀ = 0`.

This is the reason both simple right modules of Michler–Villamayor's ring `RING_000093` are
injective (`M = V` and `M = R/soc R = ℚ`), and is exactly the elementary content of the
Cartan–Eilenberg argument *"`K` is a flat left `R` module, hence `Hom_K(V,K)` and `K` are injective
right `R` modules"* used in Michler & Villamayor, *On rings whose simple modules are injective*,
J. Algebra **25** (1973) 185–201, Remark 4.5.

The proof is a single Baer extension.  Given a right ideal `I ⊆ A` and a right-`A`-map
`g : I → Hom_K(M,K)`, the assignment `a • m₀ ↦ g(a)(m₀)` is a well-defined `K`-linear functional on
the `K`-subspace `I • m₀ ⊆ M` (well-definedness is exactly the flatness hypothesis).  Extend it
`K`-linearly to `Λ : M → K` (possible since `K` is a field) and then `φ ↦ Λ · a` extends `g`:
for `m = b • m₀` one has `(Λ · a)(m) = Λ((a b) • m₀) = g(a b)(m₀) = (g(a) · b)(m₀) = g(a)(m)`. -/

section

variable {K : Type u} {A : Type u} {M : Type u}
variable [Field K] [Ring A] [Algebra K A] [AddCommGroup M] [Module K M] [Module A M]
variable [IsScalarTower K A M]

/-- The right `A`-action on `Hom_K(M, K)`, packaged as a left `Aᵐᵒᵖ`-module structure:
`(op a • φ) m = φ (a • m)`. -/
def dualRightHom (K : Type u) (A : Type u) (M : Type u) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M] [SMulCommClass A K M] :
    Aᵐᵒᵖ →+* Module.End K (M →ₗ[K] K) where
  toFun a := (Algebra.lsmul K K M a.unop).dualMap
  map_one' := by
    ext φ m
    change φ ((1 : Aᵐᵒᵖ).unop • m) = φ m
    rw [MulOpposite.unop_one, one_smul]
  map_mul' a b := by
    ext φ m
    change φ ((a * b).unop • m) = φ (b.unop • (a.unop • m))
    rw [MulOpposite.unop_mul, mul_smul]
  map_zero' := by
    ext φ m
    change φ ((0 : Aᵐᵒᵖ).unop • m) = 0
    rw [MulOpposite.unop_zero, zero_smul, map_zero]
  map_add' a b := by
    ext φ m
    change φ ((a + b).unop • m) = φ (a.unop • m) + φ (b.unop • m)
    rw [MulOpposite.unop_add, add_smul, map_add]

/-- The right ideal of `A` underlying a left ideal of `Aᵐᵒᵖ`, as a `K`-subspace. -/
def unopSubspace (I : Ideal Aᵐᵒᵖ) : Submodule K A where
  carrier := {a | MulOpposite.op a ∈ I}
  add_mem' {a b} ha hb := by
    simpa [MulOpposite.op_add] using I.add_mem ha hb
  zero_mem' := by simp
  smul_mem' c a ha := by
    have : MulOpposite.op (algebraMap K A c) * MulOpposite.op a ∈ I := I.mul_mem_left _ ha
    rwa [← MulOpposite.op_mul, ← Algebra.commutes, ← Algebra.smul_def] at this

@[simp] theorem mem_unopSubspace {I : Ideal Aᵐᵒᵖ} {a : A} :
    a ∈ unopSubspace (K := K) I ↔ MulOpposite.op a ∈ I := Iff.rfl

theorem unopSubspace_mul_mem {I : Ideal Aᵐᵒᵖ} {a : A} (ha : a ∈ unopSubspace (K := K) I) (b : A) :
    a * b ∈ unopSubspace (K := K) I := by
  simpa [MulOpposite.op_mul] using I.mul_mem_left (MulOpposite.op b) ha

/-- `a ↦ a • m₀`, as a `K`-linear map `A → M`. -/
def genMap (m₀ : M) : A →ₗ[K] M where
  toFun a := a • m₀
  map_add' a b := by simp [add_smul]
  map_smul' c a := by
    simp only [RingHom.id_apply]
    rw [Algebra.smul_def, mul_smul, algebraMap_smul]

@[simp] theorem genMap_apply (m₀ : M) (a : A) : genMap (K := K) m₀ a = a • m₀ := rfl

/-- **Baer's criterion for the `K`-dual of a cyclic module with a flat generator.** -/
theorem baer_dual_of_cyclic [Module Aᵐᵒᵖ (M →ₗ[K] K)]
    (hact : ∀ (a : A) (φ : M →ₗ[K] K) (m : M), (MulOpposite.op a • φ) m = φ (a • m))
    (m₀ : M)
    (hcyc : ∀ m : M, ∃ b : A, b • m₀ = m)
    (hflat : ∀ a : A, a • m₀ = 0 → ∃ p : A, a * p = a ∧ p • m₀ = 0) :
    Module.Baer Aᵐᵒᵖ (M →ₗ[K] K) := by
  intro I g
  set Isub : Submodule K A := unopSubspace I with hIsub
  -- `ev : Isub → M`, `a ↦ a • m₀`
  set ev : ↥Isub →ₗ[K] M := (genMap (K := K) m₀).comp Isub.subtype with hev
  -- `Λ₀ : Isub → K`, `a ↦ g a m₀`
  have hmem : ∀ a : ↥Isub, MulOpposite.op (a : A) ∈ I := fun a => a.property
  set Λ₀ : ↥Isub →ₗ[K] K :=
    { toFun := fun a => g ⟨MulOpposite.op (a : A), hmem a⟩ m₀
      map_add' := fun a b => by
        have hop : (⟨MulOpposite.op ((a + b : ↥Isub) : A), hmem (a + b)⟩ : I) =
            ⟨MulOpposite.op (a : A), hmem a⟩ + ⟨MulOpposite.op (b : A), hmem b⟩ := by
          apply Subtype.ext
          change MulOpposite.op ((a + b : ↥Isub) : A) =
            MulOpposite.op (a : A) + MulOpposite.op (b : A)
          rw [← MulOpposite.op_add]
          rfl
        rw [hop, map_add]
        rfl
      map_smul' := fun c a => by
        simp only [RingHom.id_apply]
        have hop : (⟨MulOpposite.op ((c • a : ↥Isub) : A), hmem (c • a)⟩ : I) =
            MulOpposite.op (algebraMap K A c) • ⟨MulOpposite.op (a : A), hmem a⟩ := by
          apply Subtype.ext
          change MulOpposite.op ((c • a : ↥Isub) : A) =
            MulOpposite.op (algebraMap K A c) * MulOpposite.op (a : A)
          rw [← MulOpposite.op_mul, ← Algebra.commutes, ← Algebra.smul_def]
          rfl
        rw [hop, map_smul, hact, algebraMap_smul, map_smul, smul_eq_mul] } with hΛ₀
  -- the flatness hypothesis is exactly well-definedness
  have hle : LinearMap.ker ev ≤ LinearMap.ker Λ₀ := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    obtain ⟨p, hp, hpm⟩ := hflat (a : A) ha
    have hop : (⟨MulOpposite.op (a : A), hmem a⟩ : I) =
        MulOpposite.op p • ⟨MulOpposite.op (a : A), hmem a⟩ := by
      apply Subtype.ext
      change MulOpposite.op (a : A) = MulOpposite.op p * MulOpposite.op (a : A)
      rw [← MulOpposite.op_mul, hp]
    change g ⟨MulOpposite.op (a : A), hmem a⟩ m₀ = 0
    conv_lhs => rw [hop]
    rw [map_smul, hact, hpm, map_zero]
  -- factor `Λ₀` through `range ev` and extend to all of `M`
  set lam : ↥(LinearMap.range ev) →ₗ[K] K :=
    (Submodule.liftQ _ Λ₀ hle).comp ev.quotKerEquivRange.symm.toLinearMap with hlam
  have hlamev : ∀ a : ↥Isub, lam ⟨ev a, ⟨a, rfl⟩⟩ = Λ₀ a := by
    intro a
    have hsym : ev.quotKerEquivRange.symm ⟨ev a, ⟨a, rfl⟩⟩ =
        Submodule.Quotient.mk (p := LinearMap.ker ev) a := by
      rw [LinearEquiv.symm_apply_eq]
      apply Subtype.ext
      rfl
    rw [hlam]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap, hsym]
    rfl
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_extend lam
  have hΛev : ∀ a : ↥Isub, Λ (ev a) = Λ₀ a := by
    intro a
    have := congrArg (fun t : ↥(LinearMap.range ev) →ₗ[K] K => t ⟨ev a, ⟨a, rfl⟩⟩) hΛ
    simpa [hlamev a] using this
  refine ⟨LinearMap.toSpanSingleton Aᵐᵒᵖ (M →ₗ[K] K) Λ, ?_⟩
  intro x hx
  ext m
  obtain ⟨b, hb⟩ := hcyc m
  have hxb : (x.unop * b) ∈ Isub := unopSubspace_mul_mem (by simpa using hx) b
  have h1 : Λ (x.unop • m) = Λ₀ ⟨x.unop * b, hxb⟩ := by
    rw [← hΛev ⟨x.unop * b, hxb⟩]
    congr 1
    change x.unop • m = (x.unop * b) • m₀
    rw [mul_smul, hb]
  have h2 : (⟨MulOpposite.op (x.unop * b), hmem ⟨_, hxb⟩⟩ : I) =
      MulOpposite.op b • ⟨x, hx⟩ := by
    apply Subtype.ext
    change MulOpposite.op (x.unop * b) = MulOpposite.op b * x
    rw [← MulOpposite.op_unop x, ← MulOpposite.op_mul]
    simp
  change ((MulOpposite.op x.unop) • Λ) m = _
  rw [hact, h1]
  change g ⟨MulOpposite.op (x.unop * b), hmem ⟨_, hxb⟩⟩ m₀ = _
  rw [h2, map_smul, hact, hb]

end

end DartLean
