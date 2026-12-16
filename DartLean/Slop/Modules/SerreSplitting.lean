module

public import DartLean.Slop.Dimension.KrullDeviationGenerators
public import DartLean.Slop.Modules.SplittingFromIdealGenerators
public import Mathlib.LinearAlgebra.InvariantBasisNumber

@[expose] public section

/-! # Stafford's noncommutative Serre splitting theorem

J. T. Stafford, *Stable structure of noncommutative Noetherian rings*,
J. Algebra 47 (1977), 244–267, Theorem 4.3.
-/

namespace DartLean

universe u

open MulOpposite

section Splitting

variable {R : Type u} [Ring R] [IsSimpleRing R] [IsNoetherianRing R]

variable {M : Type*} [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- Stafford's Serre splitting theorem in functional form. For a right module that embeds in a
finite free module, Stafford's rank is the least size of such an embedding. The two embedding
hypotheses express that this rank is finite and at least `n + 2`. -/
theorem serre_splitting_exists_functional {n : ℕ}
    (h : KrullDev.KLE (n : Ordinal.{u}) (⊥ : Ideal R) ⊤)
    (hEmbed : ∃ (r : ℕ) (e : M →ₗ[Rᵐᵒᵖ] (Fin r → Rᵐᵒᵖ)), Function.Injective e)
    (hNoEmbed : ¬ ∃ e : M →ₗ[Rᵐᵒᵖ] (Fin (n + 1) → Rᵐᵒᵖ), Function.Injective e) :
    ∃ (x : M) (p : M →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ), p x = 1 :=
  exists_linearMap_apply_eq_one_of_ideal_generators
    (KrullDev.exists_ideal_generators_of_KLE h) hEmbed hNoEmbed

/-- A right module of finite Stafford rank at least `n + 2` over a simple left Noetherian
ring of left Gabriel–Rentschler Krull dimension at most `n` has a rank-one free summand.
The inclusion of the summand has a right-linear retraction. -/
theorem serre_splitting {n : ℕ}
    (h : KrullDev.KLE (n : Ordinal.{u}) (⊥ : Ideal R) ⊤)
    (hEmbed : ∃ (r : ℕ) (e : M →ₗ[Rᵐᵒᵖ] (Fin r → Rᵐᵒᵖ)), Function.Injective e)
    (hNoEmbed : ¬ ∃ e : M →ₗ[Rᵐᵒᵖ] (Fin (n + 1) → Rᵐᵒᵖ), Function.Injective e) :
    ∃ (i : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] M) (p : M →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ), p.comp i = LinearMap.id := by
  obtain ⟨x, p, hp⟩ := serre_splitting_exists_functional h hEmbed hNoEmbed
  refine ⟨(LinearMap.id : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ).smulRight x, p, ?_⟩
  ext
  simp [hp]

/-- Stafford's Serre splitting theorem as a decomposition into a submodule and
a rank-one free module. -/
theorem serre_splitting_decomposition {n : ℕ}
    (h : KrullDev.KLE (n : Ordinal.{u}) (⊥ : Ideal R) ⊤)
    (hEmbed : ∃ (r : ℕ) (e : M →ₗ[Rᵐᵒᵖ] (Fin r → Rᵐᵒᵖ)), Function.Injective e)
    (hNoEmbed : ¬ ∃ e : M →ₗ[Rᵐᵒᵖ] (Fin (n + 1) → Rᵐᵒᵖ), Function.Injective e) :
    ∃ K : Submodule Rᵐᵒᵖ M, Nonempty (M ≃ₗ[Rᵐᵒᵖ] K × Rᵐᵒᵖ) := by
  obtain ⟨i, p, hip⟩ := serre_splitting h hEmbed hNoEmbed
  have hp (r : Rᵐᵒᵖ) : p (i r) = r := DFunLike.congr_fun hip r
  let f : p.ker × Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] M := p.ker.subtype.coprod i
  have he (z : p.ker × Rᵐᵒᵖ) : p (f z) = z.2 := by
    change p ((z.1 : M) + i z.2) = z.2
    rw [map_add, LinearMap.mem_ker.mp z.1.property, hp, zero_add]
  refine ⟨p.ker, ⟨(LinearEquiv.ofBijective f ⟨?_, ?_⟩).symm⟩⟩
  · intro x y hxy
    have hr : x.2 = y.2 := (he x).symm.trans ((congrArg p hxy).trans (he y))
    change (x.1 : M) + i x.2 = (y.1 : M) + i y.2 at hxy
    rw [hr] at hxy
    exact Prod.ext (Subtype.ext (add_right_cancel hxy)) hr
  · intro m
    refine ⟨(⟨m - i (p m), ?_⟩, p m), sub_add_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, hp, sub_self]

end Splitting

/-! ## Ideal traces -/

variable {R : Type u} [Ring R] [IsDomain R] [IsSimpleRing Rᵐᵒᵖ]
  [IsNoetherianRing Rᵐᵒᵖ] [StrongRankCondition R]

/-- Every nonzero left ideal of a simple domain of right Gabriel–Rentschler Krull dimension
at most `n` has `n + 2` elements and functionals whose paired values sum to one. -/
theorem exists_uniform_ideal_trace {n : ℕ}
    (h : KrullDev.KLE (n : Ordinal.{u}) (⊥ : Ideal Rᵐᵒᵖ) ⊤)
    (I : Ideal R) (hI : I ≠ ⊥) :
    ∃ (f : Fin (n + 2) → I →ₗ[R] R) (y : Fin (n + 2) → I), ∑ j, f j (y j) = 1 := by
  let N := n + 2
  obtain ⟨a, ha, ha0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hI)
  have han : a ≠ 0 := by simpa using ha0
  let E : (Fin N → I) →ₗ[R] (Fin N → R) :=
    LinearMap.pi fun j => I.subtype.comp (LinearMap.proj j)
  have hE : Function.Injective E := fun x y hxy =>
    funext fun j => Subtype.ext (congrFun hxy j)
  let A : R →ₗ[R] I :=
    (LinearMap.mulRight R a).codRestrict I fun r => I.mul_mem_left r ha
  have hA : Function.Injective A := fun _ _ hxy => mul_right_cancel₀ han (congrArg Subtype.val hxy)
  let F : (Fin N → R) →ₗ[R] (Fin N → I) :=
    LinearMap.pi fun j => A.comp (LinearMap.proj j)
  have hF : Function.Injective F := fun x y hxy => funext fun j => hA (congrFun hxy j)
  let : Module Rᵐᵒᵖᵐᵒᵖ (Fin N → I) := Module.compHom _ (RingEquiv.opOp R).symm.toRingHom
  let e : (Fin N → I) →ₗ[Rᵐᵒᵖᵐᵒᵖ] (Fin N → Rᵐᵒᵖᵐᵒᵖ) :=
    { toFun := fun x j => op (op (E x j))
      map_add' := fun x y => funext fun j => by rw [E.map_add]; rfl
      map_smul' := fun r x => funext fun j => by
        change op (op (E (((RingEquiv.opOp R).symm r) • x) j)) = _
        rw [E.map_smul]
        rfl }
  have hn : ¬ ∃ p : (Fin N → I) →ₗ[Rᵐᵒᵖᵐᵒᵖ] (Fin (n + 1) → Rᵐᵒᵖᵐᵒᵖ),
      Function.Injective p := by
    rintro ⟨p, hp⟩
    let q : (Fin N → I) →ₗ[R] (Fin (n + 1) → R) :=
      { toFun := fun x j => unop (unop (p x j))
        map_add' := fun x y => funext fun j => by rw [p.map_add]; rfl
        map_smul' := fun r x => funext fun j => by
          change unop (unop (p (op (op r) • x) j)) = _
          rw [p.map_smul]
          rfl }
    have hq : Function.Injective q := fun x y hxy =>
      hp (funext fun j => unop_injective (unop_injective (congrFun hxy j)))
    exact Nat.not_succ_le_self (n + 1) (le_of_fin_injective R (q.comp F) (hq.comp hF))
  obtain ⟨y, p, hp⟩ := serre_splitting_exists_functional h
    ⟨N, e, fun x y hxy => hE (funext fun j => op_injective (op_injective (congrFun hxy j)))⟩ hn
  let q : (Fin N → I) →ₗ[R] R :=
    { toFun := fun x => unop (unop (p x))
      map_add' := fun x y => by rw [p.map_add]; rfl
      map_smul' := fun r x => by
        change unop (unop (p (op (op r) • x))) = _
        rw [p.map_smul]
        rfl }
  classical
  refine ⟨fun j => q.comp (LinearMap.single R (fun _ : Fin N => I) j), y, ?_⟩
  change (∑ j, q (LinearMap.single R (fun _ : Fin N => I) j (y j))) = 1
  rw [← map_sum]
  have hsum : (∑ j, LinearMap.single R (fun _ : Fin N => I) j (y j)) = y := by
    ext j
    simp [LinearMap.single_apply]
  rw [hsum]
  exact congrArg (fun r : Rᵐᵒᵖᵐᵒᵖ => unop (unop r)) hp

end DartLean
