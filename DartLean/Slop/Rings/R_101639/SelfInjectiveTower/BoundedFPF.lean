module

public import DartLean.Slop.RingProperties.P_79.Def
public import Mathlib.Algebra.Module.Injective
public import Mathlib.RingTheory.LocalRing.Basic

@[expose] public section

/-! # Self-injective + strongly bounded ⟹ FPF (Faith–Page Cor. 1.4, left-handed)

C. Faith and S. Page, *FPF Ring Theory: Faithful Modules and Generators of Mod-R*, LMS Lecture
Note Series 88, CUP 1984, Cor. 1.4: a right self-injective, strongly right bounded ring is right
FPF.  Left-handed version here, with "strongly bounded" in the elementwise form used:

* `P_79_left_of_injective_of_bounded`: if `R` is left self-injective and every nonzero left
  ideal contains some `y ≠ 0` with `y R ⊆ R y`, then `R` is left FPF.  For a faithful module
  `M = Σ R mᵢ`, the kernel of `R → Mⁿ, r ↦ (r mᵢ)ᵢ` would contain such a `y`, and then
  `y M = Σ y R mᵢ ⊆ Σ R y mᵢ = 0`; so `R ↪ Mⁿ` splits.
* `exists_mul_eq_mul_ne_zero`: a left self-injective local ring is left uniform. -/

namespace DartLean

namespace R_101639

universe u

variable {R : Type u} [Ring R]

/-- **Faith–Page Cor. 1.4, left-handed**: left self-injective and (elementwise) strongly left
bounded ⟹ left FPF. -/
theorem P_79_left_of_injective_of_bounded (hinj : Module.Injective R R)
    (hb : ∀ L : Ideal R, L ≠ ⊥ → ∃ y ∈ L, y ≠ 0 ∧ ∀ r : R, ∃ r' : R, y * r = r' * y) :
    P_79.left R := by
  intro M _ _ hfin hfaith
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let φ : R →ₗ[R] (Fin n → M) := LinearMap.pi fun i => LinearMap.toSpanSingleton R M (s i)
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    obtain ⟨y, hyL, hy0, hyr⟩ := hb _ hne
    have hys : ∀ i, y • s i = 0 := fun i => congrFun (LinearMap.mem_ker.mp hyL) i
    have hyM : ∀ m : M, y • m = 0 := by
      intro m
      have hm : m ∈ Submodule.span R (Set.range s) := hs ▸ Submodule.mem_top
      induction hm using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact hys i
      | zero => exact smul_zero y
      | add x z _ _ hx hz => rw [smul_add, hx, hz, add_zero]
      | smul r x _ hx =>
        obtain ⟨r', hr'⟩ := hyr r
        rw [smul_smul, hr', ← smul_smul, hx, smul_zero]
    exact hy0 (hfaith.eq_of_smul_eq_smul fun m => by rw [hyM, zero_smul])
  obtain ⟨h, hh⟩ := hinj.out φ hφ LinearMap.id
  exact ⟨n, h, fun r => ⟨φ r, hh r⟩⟩

/-- A left self-injective local ring is left uniform: two nonzero cyclic left ideals meet. -/
theorem exists_mul_eq_mul_ne_zero [IsLocalRing R] (hinj : Module.Injective R R) {a b : R}
    (ha : a ≠ 0) (hb : b ≠ 0) : ∃ r s : R, r * a = s * b ∧ r * a ≠ 0 := by
  by_contra hcon
  push Not at hcon
  let A := Submodule.span R {a}
  let B := Submodule.span R {b}
  have hdisj : ∀ x ∈ A, x ∈ B → x = 0 := by
    intro x hxA hxB
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hxA
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hxB
    exact hcon r s (by rw [smul_eq_mul, smul_eq_mul] at hs; exact hs.symm)
  let f : (A × B) →ₗ[R] R := A.subtype.coprod B.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨x, y⟩ hxy
    have hxy' : (x : R) + y = 0 := hxy
    have hx0 : (x : R) = 0 := hdisj x x.property (by
      rw [eq_neg_of_add_eq_zero_left hxy']; exact B.neg_mem y.property)
    have hy0 : (y : R) = 0 := by rw [hx0, zero_add] at hxy'; exact hxy'
    rw [Submodule.mem_bot, Prod.ext_iff]
    exact ⟨Subtype.ext hx0, Subtype.ext hy0⟩
  obtain ⟨h, hh⟩ := hinj.out f hf (A.subtype ∘ₗ LinearMap.fst R A B)
  have hmul : ∀ x : R, h x = x * h 1 := fun x => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h1 := hh (⟨a, Submodule.mem_span_singleton_self a⟩, 0)
  have h2 := hh (0, ⟨b, Submodule.mem_span_singleton_self b⟩)
  simp only [f, LinearMap.coprod_apply, Submodule.subtype_apply, ZeroMemClass.coe_zero,
    add_zero, zero_add, LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply] at h1 h2
  rw [hmul] at h1 h2
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (h 1) with hu | hu
  · exact hb (hu.mul_left_eq_zero.mp h2)
  · apply ha
    have : a * (1 - h 1) = 0 := by rw [mul_sub, mul_one, h1, sub_self]
    exact hu.mul_left_eq_zero.mp this

end R_101639

end DartLean
