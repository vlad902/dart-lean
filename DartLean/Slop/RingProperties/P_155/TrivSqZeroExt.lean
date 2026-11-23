module

public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.Polynomial.CoeffVanishTwisted
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! # Armendariz for trivial extensions of fields

`K ⋉ V` (`TrivSqZeroExt K V`, `K` a field, `V` a `K`-vector space with the same action on both
sides) is Armendariz (`PROP_000155`, `P_155_trivSqZeroExt`): if `fg = 0` and some coefficient of
`g` has nonzero `K`-part, then reducing to `K[t]` kills the `K`-parts of `f`, and then each
functional `λ : V → K` sees `Σ λ(fᵢ.snd) tⁱ · Σ (gⱼ.fst) tʲ = 0` in `K[t]`, so `f = 0`
(`McCoy.coeff_vanish_twisted`).  Symmetrically for `f`; and if both lie in `0 ⋉ V` every product
of coefficients vanishes. -/

namespace DartLean

namespace TrivSqZeroExtArmendariz

open Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V]
  [IsCentralScalar K V]

/-- `fst` as an additive map. -/
def fstAdd : TrivSqZeroExt K V →+ K := AddMonoidHom.mk' TrivSqZeroExt.fst (fun _ _ => rfl)

/-- `λ ∘ snd` as an additive map. -/
def sndAdd (l : Module.Dual K V) : TrivSqZeroExt K V →+ K :=
  AddMonoidHom.mk' (fun x => l x.snd) (fun x y => by simp)

omit [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] in
@[simp] theorem fstAdd_apply (x : TrivSqZeroExt K V) : fstAdd x = x.fst := rfl

omit [Module Kᵐᵒᵖ V] [IsCentralScalar K V] in
@[simp] theorem sndAdd_apply (l : Module.Dual K V) (x : TrivSqZeroExt K V) :
    sndAdd l x = l x.snd := rfl

/-- If `fg = 0` and some coefficient of `g` has nonzero `K`-part, then `f = 0`. -/
theorem eq_zero_of_mul_eq_zero {f g : Polynomial (TrivSqZeroExt K V)} (hfg : f * g = 0)
    {j₁ : ℕ} (hj₁ : (g.coeff j₁).fst ≠ 0) : f = 0 := by
  have hfst : ∀ i, (f.coeff i).fst = 0 :=
    McCoy.coeff_vanish_twisted (fstAdd (K := K) (V := V)) fstAdd fstAdd (fun _ => True)
      (fun _ => True) (fun u s _ _ => by simp [mul_comm]) (fun _ => trivial)
      (fun _ => trivial) hfg (j₁ := j₁) hj₁
  have hsnd : ∀ (l : Module.Dual K V) i, l (f.coeff i).snd = 0 := fun l =>
    McCoy.coeff_vanish_twisted (sndAdd l) fstAdd (sndAdd l)
      (fun u => TrivSqZeroExt.fst u = 0) (fun _ => True)
      (fun u s hu _ => by
        simp [TrivSqZeroExt.snd_mul, hu, op_smul_eq_smul])
      hfst (fun _ => trivial) hfg (j₁ := j₁) hj₁
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun i => ?_
  rw [coeff_zero]
  refine TrivSqZeroExt.ext ((hfst i).trans TrivSqZeroExt.fst_zero.symm) ?_
  exact ((Module.forall_dual_apply_eq_zero_iff K _).mp fun l => hsnd l i).trans
    TrivSqZeroExt.snd_zero.symm

end TrivSqZeroExtArmendariz

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V]
  [IsCentralScalar K V]

open Polynomial TrivSqZeroExtArmendariz in
/-- **`K ⋉ V` is Armendariz** for a field `K`. -/
theorem P_155_trivSqZeroExt : P_155 (TrivSqZeroExt K V) := by
  intro f g hfg i j
  by_cases hg : ∃ j₁, (g.coeff j₁).fst ≠ 0
  · obtain ⟨j₁, hj₁⟩ := hg
    rw [eq_zero_of_mul_eq_zero hfg hj₁, coeff_zero, zero_mul]
  by_cases hf : ∃ i₁, (f.coeff i₁).fst ≠ 0
  · obtain ⟨i₁, hi₁⟩ := hf
    rw [eq_zero_of_mul_eq_zero (f := g) (g := f) (by rw [mul_comm, hfg]) hi₁, coeff_zero,
      mul_zero]
  push Not at hf hg
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [TrivSqZeroExt.fst_mul, hf i]
  · simp [TrivSqZeroExt.snd_mul, hf i, hg j]

end DartLean
