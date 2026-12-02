module

public import Mathlib.RingTheory.Length
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-! # Finite length from bounds on finitely generated submodules

A finitely generated submodule of maximum length contains every cyclic
submodule, since adjoining a cyclic submodule preserves finite generation.
-/

namespace DartLean.BezoutLayerLength

theorem isFiniteLength_of_fg_bound {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {b : ℕ∞} (hb : b ≠ ⊤)
    (hlen : ∀ S : Submodule R M, S.FG → Module.length R S ≤ b) :
    IsFiniteLength R M := by
  classical
  let L (S : Submodule R M) := (Order.height S).toNat
  have hfinite (S : Submodule R M) (hS : S.FG) : Order.height S ≠ ⊤ :=
    ne_top_of_le_ne_top hb ((Module.length_submodule (N := S)) ▸ hlen S hS)
  let A : Set ℕ := {k | ∃ S : Submodule R M, S.FG ∧ L S = k}
  have hA : A.Finite := (Set.finite_Iic b.toNat).subset (by
    rintro k ⟨S, hS, rfl⟩
    exact ENat.toNat_le_toNat ((Module.length_submodule (N := S)) ▸ hlen S hS) hb)
  obtain ⟨_, ⟨S, hS, rfl⟩, hmax⟩ :=
    Set.exists_max_image A id hA ⟨L ⊥, ⊥, Submodule.fg_bot, rfl⟩
  have heq : S = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    let T := S ⊔ Submodule.span R {x}
    have hT : T.FG := hS.sup (Submodule.fg_span_singleton x)
    have hST : S ≤ T := le_sup_left
    have hTS : L T ≤ L S := hmax _ ⟨T, hT, rfl⟩
    have hh : Order.height T ≤ Order.height S := by
      have ht := ENat.natCast_toNat (hfinite T hT)
      have hs := ENat.natCast_toNat (hfinite S hS)
      exact ht ▸ hs ▸ (ENat.natCast_le_natCast.mpr hTS)
    have he : S = T :=
      hST.lt_or_eq.resolve_left fun h => (Order.height_strictMono h (hfinite S hS).lt_top).not_ge hh
    rw [he]
    exact (le_sup_right : Submodule.span R {x} ≤ T) (Submodule.subset_span (by simp))
  exact Module.length_ne_top_iff.mp (by simpa only [heq, ← Module.length_eq_height] using hfinite S hS)

/-- Uniformly bounded generating families give finite length when the module is
annihilated by an ideal with left Artinian quotient. -/
theorem isFiniteLength_of_bounded_generators {F M : Type*} [Ring F] [AddCommGroup M]
    [Module F M] {A : Ideal F} [A.IsTwoSided] (hquot : IsArtinianRing (F ⧸ A))
    (hA : ∀ a ∈ A, ∀ x : M, a • x = 0) {n : ℕ}
    (hgen : ∀ S : Submodule F M, S.FG →
      ∃ v : Fin n → M, Submodule.span F (Set.range v) = S) : IsFiniteLength F M := by
  classical
  let e : (F ⧸ A) →ₛₗ[Ideal.Quotient.mk A] (F ⧸ A) :=
    ⟨AddHom.id _, fun _ _ => rfl⟩
  have : IsArtinian F (F ⧸ A) :=
    (e.isArtinian_iff_of_bijective Function.bijective_id).mpr hquot
  have : IsNoetherian F (F ⧸ A) :=
    (e.isNoetherian_iff_of_bijective Function.bijective_id).mpr inferInstance
  apply isFiniteLength_of_fg_bound (b := Module.length F (Fin n → F ⧸ A)) Module.length_ne_top
  intro S hS
  obtain ⟨v, hv⟩ := hgen S hS
  let w (i : Fin n) : S := ⟨v i, hv ▸ Submodule.subset_span (Set.mem_range_self i)⟩
  let g (i : Fin n) : (F ⧸ A) →ₗ[F] S := A.liftQ (LinearMap.toSpanSingleton F S (w i))
    (fun a ha => LinearMap.mem_ker.mpr (Subtype.ext (hA a ha (v i))))
  let p : (Fin n → F ⧸ A) →ₗ[F] S := ∑ i, (g i).comp (LinearMap.proj i)
  apply Module.length_le_of_surjective p
  intro x
  have hx : (x : M) ∈ Submodule.span F (Set.range v) := hv.symm ▸ x.property
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
  refine ⟨fun i => Submodule.Quotient.mk (c i), Subtype.ext ?_⟩
  simpa only [p, g, w, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, Submodule.coe_sum,
    Submodule.coe_smul, Subtype.coe_mk] using hc

end DartLean.BezoutLayerLength
