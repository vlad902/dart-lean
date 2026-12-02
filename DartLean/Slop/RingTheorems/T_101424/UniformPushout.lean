module

public import DartLean.Slop.Socle.VRing
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Tactic.NormNum.GCD

@[expose] public section

namespace DartLean.ZornFPFSimpleInjective

/-! # Cyclic uniform extensions of simple image maps -/

universe u

variable {R : Type u} [Ring R]

/-- Preserve the simple image of a map on a left ideal in a cyclic quotient in which
the simple image lies in every nonzero submodule. -/
theorem exists_cyclic_uniform (T : Ideal R) (f : T →ₗ[R] R)
    [IsSimpleModule R (LinearMap.range f)] :
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module R Q)
      (π : R →ₗ[R] Q) (j : (LinearMap.range f) →ₗ[R] Q),
      Function.Surjective π ∧ Function.Injective j ∧
      (∀ t : T, j (f.rangeRestrict t) = π t.val) ∧
      ∀ S : Submodule R Q, S ≠ ⊥ → j.range ≤ S := by
  classical
  let V := LinearMap.range f
  let B := (LinearMap.ker f).map T.subtype
  let π₀ := B.mkQ
  have hfn : f ≠ 0 := by
    intro hz
    have hbot : V = ⊥ := LinearMap.range_eq_bot.mpr hz
    exact (isSimpleModule_iff_isAtom.mp (inferInstance : IsSimpleModule R V)).ne_bot hbot
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hfn
  have hx' : f x ≠ 0 := by simpa using hx
  have hxB : π₀ x.val ≠ 0 := by
    intro hzero
    obtain ⟨y, hy, hyx⟩ := (Submodule.Quotient.mk_eq_zero B).mp hzero
    exact hx' (LinearMap.mem_ker.mp ((Subtype.ext hyx : y = x) ▸ hy))
  obtain ⟨C, hxC, hC⟩ := exists_maximal_notMem (R := R) hxB
  let Q := (R ⧸ B) ⧸ C
  let π : R →ₗ[R] Q := C.mkQ.comp π₀
  have hπ : Function.Surjective π := C.mkQ_surjective.comp B.mkQ_surjective
  have hxQ : π x.val ≠ 0 := fun h => hxC ((Submodule.Quotient.mk_eq_zero C).mp h)
  let p : T →ₗ[R] Q := π.comp T.subtype
  have hker_le : LinearMap.ker f ≤ p.ker := by
    intro t ht
    change C.mkQ (B.mkQ t.val) = 0
    have h := (Submodule.Quotient.mk_eq_zero B).mpr (show t.val ∈ B from ⟨t, ht, rfl⟩)
    change B.mkQ t.val = 0 at h
    rw [h, map_zero]
  have hker : LinearMap.ker f = p.ker := by
    by_contra hh
    have hlt := lt_of_le_of_ne hker_le hh
    have hcoat := LinearMap.isCoatom_ker_of_surjective f.surjective_rangeRestrict
    rw [LinearMap.ker_rangeRestrict] at hcoat
    have he := hcoat.2 _ hlt
    have he' : x ∈ p.ker := by rw [he]; trivial
    exact hxQ (LinearMap.mem_ker.mp he')
  let j : V →ₗ[R] Q :=
    ((LinearMap.ker f).liftQ p hker_le).comp f.quotKerEquivRange.symm.toLinearMap
  have hj (t : T) : j (f.rangeRestrict t) = p t := by
    have he : f.quotKerEquivRange ((LinearMap.ker f).mkQ t) = f.rangeRestrict t := rfl
    change (LinearMap.ker f).liftQ p hker_le (f.quotKerEquivRange.symm (f.rangeRestrict t)) = p t
    rw [← he, LinearEquiv.symm_apply_apply]
    rfl
  have hji : Function.Injective j := by
    refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun v hv => ?_)
    obtain ⟨t, rfl⟩ := f.surjective_rangeRestrict v
    have hz := LinearMap.mem_ker.mp hv
    rw [hj] at hz
    have ht : t ∈ LinearMap.ker f := hker ▸ LinearMap.mem_ker.mpr hz
    exact (Submodule.mem_bot R).mpr (Subtype.ext (LinearMap.mem_ker.mp ht))
  refine ⟨Q, inferInstance, inferInstance, π, j, hπ, hji, hj, ?_⟩
  intro S hS
  have hC_le : C ≤ S.comap C.mkQ := fun y hy => by
    change C.mkQ y ∈ S
    rw [show C.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero C).mpr hy]
    exact S.zero_mem
  have hC_lt : C < S.comap C.mkQ := by
    refine lt_of_le_of_ne hC_le fun he => hS ?_
    rw [← Submodule.map_comap_eq_of_surjective C.mkQ_surjective S, ← he]
    exact Submodule.mkQ_map_self C
  have hxS : p x ∈ S := hC _ hC_lt
  have hvx : f.rangeRestrict x ≠ 0 := fun h => hx' (congrArg Subtype.val h)
  have hsimple : Submodule.span R {f.rangeRestrict x} = (⊤ : Submodule R V) :=
    IsSimpleModule.span_singleton_eq_top R hvx
  intro y ⟨v, hv⟩
  rw [← hv]
  have hmem : v ∈ Submodule.span R {f.rangeRestrict x} := by rw [hsimple]; trivial
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hmem
  rw [map_smul, hj]
  exact S.smul_mem _ hxS

theorem surjective_of_split_of_unique_simple {M N : Type u} [AddCommGroup M] [Module R M]
    [Nontrivial M] [AddCommGroup N] [Module R N]
    {S : Submodule R N} (hS₀ : S ≠ ⊥)
    (hS : ∀ V : Submodule R N, V ≠ ⊥ → S ≤ V)
    (f : M →ₗ[R] N) (g : N →ₗ[R] M) (hg : Function.LeftInverse g f) :
    Function.Surjective f := by
  have hf₀ : f.range ≠ ⊥ := by
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    intro he
    exact hx (hg.injective ((LinearMap.congr_fun (LinearMap.range_eq_bot.mp he) x).trans
      (map_zero f).symm))
  have hdisj : Disjoint f.range g.ker := Submodule.disjoint_def.mpr fun y ⟨x, hx⟩ hy => by
    have hz := LinearMap.mem_ker.mp hy
    rw [← hx, hg] at hz
    rw [← hx, hz, map_zero]
  have hker : g.ker = ⊥ := by
    by_contra hne
    exact hS₀ (le_bot_iff.mp ((le_inf (hS _ hf₀) (hS _ hne)).trans hdisj.le_bot))
  have hg_inj := LinearMap.ker_eq_bot.mp hker
  exact fun y => ⟨g y, hg_inj (hg (g y))⟩

end DartLean.ZornFPFSimpleInjective
