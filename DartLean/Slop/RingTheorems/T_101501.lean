module

public import DartLean.RingProperties.P_71.Def
public import DartLean.Slop.ChainConditions.GoldieDimension
public import DartLean.Slop.Modules.Schanuel
public import DartLean.Slop.Modules.Superfluous
public import DartLean.Slop.RingProperties.P_30.Def
public import DartLean.Slop.RingTheorems.T_100720
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.Algebra.Module.Torsion.Basic

@[expose] public section

namespace DartLean

/-! # Bézout and finite uniform dimension over a simple Artinian top

Compare the tops of a finitely generated projective ideal and the regular module.
Both are finite sums of the same simple module. If the regular top surjects onto the
ideal top, Nakayama lifts a cyclic generator. Otherwise projectivity lifts the
surjection in the reverse direction to a surjection onto the regular module. It
splits, and finite uniform dimension forces its kernel to vanish.

Conversely, a semilocal Bézout ring has finite uniform dimension on the same side
by `T_100720`.
-/

namespace SimpleTopBezout

variable {R : Type*} [Ring R]

private theorem surjective_of_mkQ_comp {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] {K : Submodule R N}
    (hK : K ≤ Ring.jacobson R • (⊤ : Submodule R N)) (f : M →ₗ[R] N)
    (hf : Function.Surjective (K.mkQ ∘ₗ f)) : Function.Surjective f := by
  apply LinearMap.range_eq_top.mp
  apply (TauCeti.isSuperfluous_iff.mp (isSuperfluous_jacobson_smul_top.mono hK))
  exact (Submodule.map_mkQ_eq_top K (LinearMap.range f)).mp
    (by rw [← LinearMap.range_comp, LinearMap.range_eq_top.mpr hf])

private theorem injective_of_surjective_of_embedding {P : Type*} [AddCommGroup P] [Module R P]
    (hdim : HasFiniteUniformDimension R R) {ι f : P →ₗ[R] R} (hι : Function.Injective ι)
    (hf : Function.Surjective f) : Function.Injective f := by
  obtain ⟨e⟩ := Schanuel.nonempty_equiv_ker_prod f hf
  have hprod : udim R (LinearMap.ker f × R) ≤ udim R R := by
    rw [← udim_congr e]
    exact udim_le_of_injective hι
  let g := ι ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.inl R (LinearMap.ker f) R
  have hg : Function.Injective g := hι.comp (e.symm.injective.comp LinearMap.inl_injective)
  have hdimK : HasFiniteUniformDimension R (LinearMap.ker f) :=
    udim_lt_top_iff.mp ((udim_le_of_injective hg).trans_lt (udim_lt_top_iff.mpr hdim))
  rw [udim_prod hdimK hdim] at hprod
  have hz : udim R (LinearMap.ker f) = 0 := by
    have hle : udim R (LinearMap.ker f) ≤ 0 :=
      (ENat.add_le_add_iff_right (udim_lt_top_iff.mpr hdim).ne).mp
        (by simpa only [zero_add] using hprod)
    exact le_antisymm hle bot_le
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  have h := udim_eq_zero_iff.mp hz
  have hx' : (⟨x, hx⟩ : LinearMap.ker f) ∈ (⊥ : Submodule R (LinearMap.ker f)) :=
    h ▸ Submodule.mem_top
  have he : (⟨x, hx⟩ : LinearMap.ker f) = 0 := by simpa only [Submodule.mem_bot] using hx'
  exact congrArg Subtype.val he

private theorem exists_surjection_to_projective_ideal (h30 : P_30 R)
    (hdim : HasFiniteUniformDimension R R) (P : Ideal R) [Module.Finite R P]
    [Module.Projective R P] : ∃ f : R →ₗ[R] P, Function.Surjective f := by
  classical
  let J := Ring.jacobson R
  let A := R ⧸ J
  let K := J • (⊤ : Submodule R P)
  let V := P ⧸ K
  let : IsSimpleRing A := h30.1
  let : IsArtinianRing A := h30.2
  have htors : Module.IsTorsionBySet R V (J : Set R) := by
    dsimp only [V]
    rw [Module.isTorsionBySet_quotient_iff]
    intro y r hr
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  let := htors.module
  let : Module.Finite A V := Module.Finite.of_restrictScalars_finite R A V
  obtain ⟨n, _, S, hS, ⟨eA⟩⟩ := (IsSimpleRing.isIsotypic A A).linearEquiv_fun
  let : IsSimpleModule A S := hS
  obtain ⟨d, ⟨eV⟩⟩ := ((IsSimpleRing.isIsotypic A A).isIsotypicOfType V S).linearEquiv_fun
  let π : R →ₗ[R] A := J.mkQ
  rcases le_total d n with hdn | hnd
  · let α := eV.symm.toLinearMap ∘ₗ LinearMap.funLeft A S (Fin.castLE hdn) ∘ₗ eA.toLinearMap
    have hα : Function.Surjective α := eV.symm.surjective.comp
      ((LinearMap.funLeft_surjective_of_injective A S _ (Fin.castLE_injective hdn)).comp
        eA.surjective)
    obtain ⟨f, hf⟩ := Module.projective_lifting_property K.mkQ
      ((α.restrictScalars R) ∘ₗ π) K.mkQ_surjective
    exact ⟨f, surjective_of_mkQ_comp le_rfl f
      (hf ▸ hα.comp Ideal.Quotient.mk_surjective)⟩
  · let β := eA.symm.toLinearMap ∘ₗ LinearMap.funLeft A S (Fin.castLE hnd) ∘ₗ eV.toLinearMap
    have hβ : Function.Surjective β := eA.symm.surjective.comp
      ((LinearMap.funLeft_surjective_of_injective A S _ (Fin.castLE_injective hnd)).comp
        eV.surjective)
    obtain ⟨f, hf⟩ := Module.projective_lifting_property π
      ((β.restrictScalars R) ∘ₗ K.mkQ) Ideal.Quotient.mk_surjective
    have hJ : J ≤ Ring.jacobson R • (⊤ : Submodule R R) := fun x hx => by
      simpa only [smul_eq_mul, mul_one] using
        (Submodule.smul_mem_smul hx (Submodule.mem_top : (1 : R) ∈ (⊤ : Submodule R R)))
    have hπf : Function.Surjective (π ∘ₗ f) := hf ▸ hβ.comp K.mkQ_surjective
    have hs : Function.Surjective f := surjective_of_mkQ_comp hJ f hπf
    let e := LinearEquiv.ofBijective f
      ⟨injective_of_surjective_of_embedding hdim P.subtype_injective hs, hs⟩
    exact ⟨e.symm.toLinearMap, e.symm.surjective⟩

theorem bezout_of_finiteUniformDimension (h30 : P_30 R) (h71 : P_71.left R)
    (hdim : P_85.left R) : P_67.left R := by
  refine ⟨?_⟩
  intro P hP
  let : Module.Finite R P := Module.Finite.iff_fg.mpr hP
  let : Module.Projective R P := h71 P hP
  obtain ⟨f, hf⟩ := exists_surjection_to_projective_ideal h30 hdim P
  refine ⟨(f 1 : R), le_antisymm (fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem P).mpr (f 1).property)⟩
  obtain ⟨a, ha⟩ := hf ⟨x, hx⟩
  refine Ideal.mem_span_singleton'.mpr ⟨a, ?_⟩
  change (a • f 1 : P).val = x
  rw [← map_smul, smul_eq_mul, mul_one, ha]

end SimpleTopBezout

variable {R : Type*} [Ring R]

/-- With simple Artinian top, a right semihereditary ring is right Bézout exactly when it has
finite right uniform dimension. -/
@[dart_ring_theorem]
theorem T_101501 :
    P_71.right R ∧ P_30 R ∧ P_85.right R ↔ P_71.right R ∧ P_30 R ∧ P_67.right R :=
  ⟨fun ⟨h71, h30, h85⟩ => ⟨h71, h30,
    SimpleTopBezout.bezout_of_finiteUniformDimension (P_30.symmetric h30) h71 h85⟩,
   fun ⟨h71, h30, h67⟩ => ⟨h71, h30, T_100720_right ⟨h30.2, h67⟩⟩⟩

/-- Left-handed form of the Bézout characterization over a simple Artinian top. -/
theorem T_101501_left :
    P_71.left R ∧ P_30 R ∧ P_85.left R ↔ P_71.left R ∧ P_30 R ∧ P_67.left R :=
  ⟨fun ⟨h71, h30, h85⟩ => ⟨h71, h30, SimpleTopBezout.bezout_of_finiteUniformDimension h30 h71 h85⟩,
   fun ⟨h71, h30, h67⟩ => ⟨h71, h30, T_100720 ⟨h30.2, h67⟩⟩⟩

end DartLean
