module

public import DartLean.Slop.Products.PiBooleanProducts
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

/-! # `R_100102`: `S ⋉ Hom_{𝔽₂}(S, 𝔽₂)`, `S = End_C(C^{(ℕ)})`, `C = ∏_ℕ 𝔽₂`

The trivial extension of `S = End_C(C^{(ℕ)})` (column-finite `ℕ × ℕ` matrices over `C = ∏_ℕ 𝔽₂`)
by its `𝔽₂`-linear dual, made an `S`-bimodule by `(a • f) x = f (x * a)`, `(f • a) x = f (a * x)`.
`Properties.lean` proves it is left Kasch while its centre `C` is not. -/

universe u

namespace DartLean

namespace R_100102

/-! ## The `k`-linear dual of a `k`-algebra, as a bimodule -/

/-- The `k`-linear dual of a `k`-algebra `S`, carrying the `S`-bimodule structure
`(a • f) x = f (x * a)`, `(f • a) x = f (a * x)`.  The two actions differ precisely because `S` is
noncommutative, and that is what kills the centre of the trivial extension below. -/
def BiDual (k S : Type*) [Field k] [Ring S] [Algebra k S] : Type _ := S →ₗ[k] k

namespace BiDual

variable {k S : Type*} [Field k] [Ring S] [Algebra k S]

instance : AddCommGroup (BiDual k S) := inferInstanceAs (AddCommGroup (S →ₗ[k] k))
instance : FunLike (BiDual k S) S k := inferInstanceAs (FunLike (S →ₗ[k] k) S k)

/-- Package a `k`-linear functional as an element of the bimodule. -/
def of (f : S →ₗ[k] k) : BiDual k S := f

@[simp] theorem of_apply (f : S →ₗ[k] k) (x : S) : of f x = f x := rfl

@[ext] theorem ext {f g : BiDual k S} (h : ∀ x, f x = g x) : f = g :=
  LinearMap.ext (f := (f : S →ₗ[k] k)) (g := (g : S →ₗ[k] k)) h

@[simp] theorem add_apply (f g : BiDual k S) (x : S) : (f + g) x = f x + g x := rfl
@[simp] theorem zero_apply (x : S) : (0 : BiDual k S) x = 0 := rfl
@[simp] theorem apply_add (f : BiDual k S) (x y : S) : f (x + y) = f x + f y :=
  (f : S →ₗ[k] k).map_add x y
@[simp] theorem apply_zero (f : BiDual k S) : f (0 : S) = 0 := (f : S →ₗ[k] k).map_zero

instance : SMul S (BiDual k S) :=
  ⟨fun a f => of ((f : S →ₗ[k] k).comp (LinearMap.mulRight k a))⟩

@[simp] theorem smul_apply (a : S) (f : BiDual k S) (x : S) : (a • f) x = f (x * a) := rfl

instance : Module S (BiDual k S) where
  one_smul _ := ext fun x => by simp
  mul_smul a b f := ext fun x => by simp [mul_assoc]
  smul_zero _ := ext fun _ => rfl
  smul_add _ _ _ := ext fun _ => rfl
  add_smul a b f := ext fun x => by simp [mul_add]
  zero_smul f := ext fun x => by simp

instance : SMul Sᵐᵒᵖ (BiDual k S) :=
  ⟨fun a f => of ((f : S →ₗ[k] k).comp (LinearMap.mulLeft k a.unop))⟩

@[simp] theorem opSMul_apply (a : Sᵐᵒᵖ) (f : BiDual k S) (x : S) :
    (a • f) x = f (a.unop * x) := rfl

instance : Module Sᵐᵒᵖ (BiDual k S) where
  one_smul _ := ext fun x => by simp
  mul_smul a b f := ext fun x => by simp [mul_assoc]
  smul_zero _ := ext fun _ => rfl
  smul_add _ _ _ := ext fun _ => rfl
  add_smul a b f := ext fun x => by simp [add_mul]
  zero_smul f := ext fun x => by simp

instance : SMulCommClass S Sᵐᵒᵖ (BiDual k S) where
  smul_comm _ _ _ := ext fun x => by simp [mul_assoc]

end BiDual

/-! ## The ring -/

/-- The base field `𝔽₂`. -/
abbrev Kw : Type u := F2Witness.{u}

/-- The prescribed centre `∏_ℕ 𝔽₂`, which is **not** Kasch (`not_P_81_piBooleanWitness`,
`DartLean/Slop/RingProperties/P_81/Meta.lean`). -/
abbrev Cw : Type u := PiBooleanWitness.{u}

/-- A free `Cw`-module of countably infinite rank. -/
abbrev Fw : Type u := ℕ → Cw.{u}

/-- The ring of column-finite `ℕ × ℕ` matrices over `Cw`. -/
abbrev Sw : Type u := Module.End Cw.{u} Fw.{u}

/-- The `𝔽₂`-linear dual of `Sw`, as an `Sw`-bimodule. -/
abbrev Mw : Type u := BiDual Kw.{u} Sw.{u}

end R_100102

/-- Ring `R_100102`: the trivial extension `Sw ⋉ Sw^∨`. -/
abbrev R_100102 : Type u := TrivSqZeroExt R_100102.Sw.{u} R_100102.Mw.{u}

end DartLean
