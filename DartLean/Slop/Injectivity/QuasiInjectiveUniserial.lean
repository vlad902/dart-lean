module

public import DartLean.Slop.Distributive.SerialSemiprimeSIHelpers
public import Mathlib.LinearAlgebra.LinearPMap

@[expose] public section

/-! # Endomorphisms of a uniserial quasi-injective module

Let `M` be a uniserial left module such that every map from a submodule of `M` to `M` extends to
`M`, and let `S = End(M)ᵐᵒᵖ` act on the right. Kernels in `M` are comparable, so `S` is a right
chain ring. Compatible maps on a chain of kernels glue, so nested cosets of principal right
ideals of `S` have a common point. Hence `S` is a domain as soon as it is semiprime
(`QuasiInjUniserial.isDomain_end_op`).
-/

universe u

namespace DartLean.QuasiInjUniserial

open MulOpposite FibredChain

variable {R : Type u} [Ring R]

/-- A linear map vanishing on the kernel of `T` factors through the range of `T`. -/
theorem exists_factor {P M N : Type*} [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (T : P →ₗ[R] M) (θ : P →ₗ[R] N)
    (h : LinearMap.ker T ≤ LinearMap.ker θ) :
    ∃ g : LinearMap.range T →ₗ[R] N, ∀ p, g ⟨T p, LinearMap.mem_range_self T p⟩ = θ p :=
  ⟨(LinearMap.ker T).liftQ θ h ∘ₗ T.quotKerEquivRange.symm.toLinearMap, fun p => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.quotKerEquivRange_symm_apply_image,
      Submodule.mkQ_apply, Submodule.liftQ_apply]⟩

variable {M : Type u} [AddCommGroup M] [Module R M]

/-- In a quasi-injective module, `ker β ≤ ker α` makes `α` factor through `β`. -/
theorem exists_eq_comp
    (hqi : ∀ (X : Submodule R M) (g : X →ₗ[R] M), ∃ h : M →ₗ[R] M, ∀ x : X, h x = g x)
    {α β : Module.End R M} (h : LinearMap.ker β ≤ LinearMap.ker α) : ∃ ρ, α = ρ * β := by
  obtain ⟨g, hg⟩ := exists_factor β α h
  obtain ⟨ρ, hρ⟩ := hqi _ g
  exact ⟨ρ, LinearMap.ext fun x => ((hρ ⟨β x, LinearMap.mem_range_self β x⟩).trans (hg x)).symm⟩

/-- Totally ordered families of cosets of principal right ideals of `End(M)ᵐᵒᵖ` have a common
point when `M` is quasi-injective. -/
theorem exists_common
    (hqi : ∀ (X : Submodule R M) (g : X →ₗ[R] M), ∃ h : M →ₗ[R] M, ∀ x : X, h x = g x)
    {ι : Type u} (w z : ι → (Module.End R M)ᵐᵒᵖ)
    (hch : ∀ i j, CosetLE (w i) (z i) (w j) (z j) ∨ CosetLE (w j) (z j) (w i) (z i)) :
    ∃ y, ∀ i, ∃ r, y - w i = z i * r := by
  let p : ι → (M →ₗ.[R] M) := fun i =>
    ⟨LinearMap.ker (unop (z i)), (unop (w i)).domRestrict _⟩
  have hle {i j : ι} (h : CosetLE (w i) (z i) (w j) (z j)) : p j ≤ p i := by
    obtain ⟨⟨r, hr⟩, s, hs⟩ := h
    have hkill (q : (Module.End R M)ᵐᵒᵖ) {x : M} (hx : unop (z j) x = 0) :
        unop (z j * q) x = 0 := by
      rw [unop_mul, mul_apply_eq_comp, hx, map_zero]
    refine ⟨fun x hx => ?_, fun x y hxy => ?_⟩
    · change unop (z i) x = 0
      rw [hs]
      exact hkill s hx
    · change unop (w j) (x : M) = unop (w i) (y : M)
      have h0 := hkill r x.property
      rw [← hr, unop_sub, LinearMap.sub_apply, sub_eq_zero] at h0
      rw [← hxy, h0]
  have hdir : DirectedOn (· ≤ ·) (Set.range p) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rcases hch i j with h | h
    · exact ⟨p i, ⟨i, rfl⟩, le_rfl, hle h⟩
    · exact ⟨p j, ⟨j, rfl⟩, hle h, le_rfl⟩
  obtain ⟨y, hy⟩ := hqi _ (LinearPMap.sSup _ hdir).toFun
  refine ⟨op y, fun i => ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_eq_comp hqi (α := y - unop (w i)) (β := unop (z i)) (fun x hx => by
    have hsup := LinearPMap.sSup_apply hdir ⟨i, rfl⟩ (⟨x, hx⟩ : (p i).domain)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact (hy ⟨x, (LinearPMap.le_sSup hdir ⟨i, rfl⟩).1 hx⟩).trans hsup)
  exact ⟨op ρ, unop_injective hρ⟩

/-- The endomorphism ring of a nonzero uniserial quasi-injective module is a domain when it is
semiprime. -/
theorem isDomain_end_op [Nontrivial M] (huni : ∀ X Y : Submodule R M, X ≤ Y ∨ Y ≤ X)
    (hqi : ∀ (X : Submodule R M) (g : X →ₗ[R] M), ∃ h : M →ₗ[R] M, ∀ x : X, h x = g x)
    (h11 : P_11 (Module.End R M)ᵐᵒᵖ) : IsDomain (Module.End R M)ᵐᵒᵖ := by
  refine SerialSemiprimeSI.isDomain_of_chain_semiprime_cosets _
    (SerialSemiprimeSI.P_76_right_of_rc fun a b => ?_) h11 (exists_common hqi)
  rcases huni (LinearMap.ker (unop b)) (LinearMap.ker (unop a)) with h | h
  · obtain ⟨ρ, hρ⟩ := exists_eq_comp hqi h
    exact Or.inl ⟨op ρ, unop_injective hρ⟩
  · obtain ⟨ρ, hρ⟩ := exists_eq_comp hqi h
    exact Or.inr ⟨op ρ, unop_injective hρ⟩

end DartLean.QuasiInjUniserial
