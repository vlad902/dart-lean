module

public import DartLean.Slop.CommutativeAlgebra.IntJacobson
public import DartLean.Attributes
public import DartLean.Ring
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Jacobson.Ring

@[expose] public section

open Cardinal

namespace DartLean

@[implicit_reducible]
def R_76 := GaussianInt

instance : CommRing R_76 := by unfold R_76; infer_instance

instance : IsDomain R_76 := by unfold R_76; infer_instance

/-- `Zsqrtd d` is a free `ℤ`-module of rank 2 with basis `{1, sqrtd}`: every element
`⟨x, y⟩ = x + sqrtd * y` (`Zsqrtd.decompose`) is an integer combination of the two. -/
instance Zsqrtd.instModuleFinite {d : ℤ} : Module.Finite ℤ (Zsqrtd d) := by
  rw [Module.finite_def, Submodule.fg_def]
  refine ⟨{1, Zsqrtd.sqrtd}, (Set.finite_singleton _).insert _, eq_top_iff.mpr ?_⟩
  rintro x -
  rw [Submodule.mem_span_pair]
  refine ⟨x.re, x.im, ?_⟩
  have : x = (⟨x.re, x.im⟩ : Zsqrtd d) := rfl
  rw [this, Zsqrtd.decompose]
  simp [zsmul_eq_mul, mul_comm]

/-- Every finite-type algebra over a Jacobson ring is Jacobson (`isJacobsonRing_of_finiteType`),
applied to the module-finite (hence finite-type) `ℤ`-algebra `GaussianInt`. -/
instance R_76_jacobson : IsJacobsonRing GaussianInt :=
  isJacobsonRing_of_finiteType (A := ℤ) (B := GaussianInt)

theorem R_76_not_isField : ¬ IsField GaussianInt := fun ⟨_, _, h⟩ => by
  obtain ⟨b, hb⟩ := h (a := (2 : GaussianInt)) (by decide)
  have hre : (2 * b : GaussianInt).re = (1 : GaussianInt).re := by rw [hb]
  simp [Zsqrtd.re_mul] at hre
  omega

attribute [dart_ring] R_76

end DartLean
