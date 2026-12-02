module

public import DartLean.Slop.FPF.FPFSocleChainHelpers
public import DartLean.Slop.FPF.FPFDeltaStar
public import DartLean.Slop.PI.PIRules

@[expose] public section

/-! # Uniform components of finitely pseudo-Frobenius rings -/

namespace DartLean.FPFFiniteComponents

open FPFSocle

universe u

variable {R : Type u} [Ring R]

theorem faithful_pair {L A : Ideal R} (hd : Disjoint (core L) (core A)) :
    FaithfulSMul R ((R ⧸ L) × (R ⧸ A)) := by
  refine ⟨fun {a b} h => sub_eq_zero.mp ?_⟩
  apply hd.le_bot
  constructor
  · intro x
    have hh := congrArg Prod.fst (h (L.mkQ x, 0))
    change a • L.mkQ x = b • L.mkQ x at hh
    rw [← sub_eq_zero, ← sub_smul, ← map_smul] at hh
    exact (Submodule.Quotient.mk_eq_zero L).mp hh
  · intro x
    have hh := congrArg Prod.snd (h (0, A.mkQ x))
    change a • A.mkQ x = b • A.mkQ x at hh
    rw [← sub_eq_zero, ← sub_smul, ← map_smul] at hh
    exact (Submodule.Quotient.mk_eq_zero A).mp hh

/-- Two-sided ideals that are essential among two-sided ideals are left essential. -/
theorem essential_of_bimodule_essential (hf : P_79.left R) {T : Ideal R} (hT : RightClosed T)
    (hess : ∀ K : Ideal R, RightClosed K → K ≠ ⊥ → T ⊓ K ≠ ⊥) : IsEssential T := by
  obtain ⟨D, hD⟩ := exists_maximal_disjoint T
  have hcore : core D = ⊥ := by
    by_contra hn
    exact hess (core D) (rightClosed_core _) hn (disjoint_iff.mp (hD.1.mono_right (core_le _)))
  obtain ⟨n, x, y, hy, hx⟩ := exists_one_eq_sum hf D (fun a ha => by
    have : a ∈ core D := ha
    simpa [hcore] using this)
  have he := isEssential_sup_of_maximal_disjoint hD
  let F : Fin n → Ideal R := fun i =>
    Submodule.comap (LinearMap.toSpanSingleton R R (x i)) (T ⊔ D)
  refine (FPFDeltaStar.isEssential_finset_inf Finset.univ F
    (fun i _ => essential_comap _ he)).mono ?_
  intro z hz
  have hz' : z = ∑ i, (z * x i) * y i := by
    conv_lhs => rw [← mul_one z, ← hx]
    simp only [Finset.mul_sum, mul_assoc]
  rw [hz']
  refine Submodule.sum_mem _ fun i _ => ?_
  have hi : z * x i ∈ T ⊔ D := (Finset.inf_le (f := F) (Finset.mem_univ i)) hz
  obtain ⟨t, ht, d, hd, heq⟩ := Submodule.mem_sup.mp hi
  rw [← heq, add_mul, hy i d hd, add_zero]
  exact hT _ ht _

/-- A two-sided component with a uniform left ideal that meets every nonzero two-sided
subideal has finite left uniform dimension. -/
theorem finite_dim_component (hf : P_79.left R) {A U : Ideal R}
    (hA : RightClosed A) (hU : IsUniformSubmodule U)
    (hmeet : ∀ K : Ideal R, K ≤ A → RightClosed K → K ≠ ⊥ → U ⊓ K ≠ ⊥) :
    HasFiniteUniformDimension R A := by
  obtain ⟨D, hD⟩ := exists_maximal_disjoint U
  have hd : Disjoint (core D) (core A) := by
    apply disjoint_iff.mpr
    by_contra hn
    apply hmeet (core D ⊓ core A) (inf_le_right.trans (core_le A))
      (fun r hr s => ⟨rightClosed_core _ _ hr.1 _, rightClosed_core _ _ hr.2 _⟩) hn
    exact disjoint_iff.mp (hD.1.mono_right (inf_le_left.trans (core_le D)))
  obtain ⟨n, f, hf'⟩ := hf _ inferInstance (faithful_pair hd)
  obtain ⟨v, hv⟩ := hf' 1
  let g : A →ₗ[R] (Fin n → R ⧸ D) :=
    LinearMap.pi fun i => LinearMap.toSpanSingleton R _ (v i).1 ∘ₗ A.subtype
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    apply Subtype.ext
    have hzero : (a : R) • v = 0 := by
      ext i
      · exact congrFun ha i
      · obtain ⟨z, hz⟩ := A.mkQ_surjective (v i).2
        change (a : R) • (v i).2 = 0
        rw [← hz, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hA _ a.property _
    simpa [hv, smul_eq_mul] using congrArg f hzero
  refine PIRules.hasFiniteUniformDimension_of_injective g hinj (hasFiniteUniformDimension_pi_fin ?_ n)
  apply hasFiniteUniformDimension_of_inf_ne_bot
  intro K L hK hL hd'
  have hg (P : Submodule R (R ⧸ D)) (hP : P ≠ ⊥) : U ⊓ Submodule.comap D.mkQ P ≠ ⊥ := by
    intro hi
    have hle : D ≤ Submodule.comap D.mkQ P := fun x hx => by
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero D).mpr hx]
      exact zero_mem _
    have heq := hD.2 (disjoint_iff.mpr hi) hle
    apply hP
    apply le_bot_iff.mp
    intro p hp
    obtain ⟨x, rfl⟩ := D.mkQ_surjective p
    have hx : x ∈ D := heq hp
    exact (Submodule.Quotient.mk_eq_zero D).mpr hx
  have hi := hU.2 _ _ inf_le_left inf_le_left (hg K hK) (hg L hL)
  apply hi
  rw [← disjoint_iff]
  rw [disjoint_iff_inf_le]
  intro z hz
  change z ∈ (U ⊓ Submodule.comap D.mkQ K) ⊓ (U ⊓ Submodule.comap D.mkQ L) at hz
  apply hD.1.le_bot
  refine ⟨hz.1.1, (Submodule.Quotient.mk_eq_zero D).mp ?_⟩
  have : D.mkQ z ∈ K ⊓ L := ⟨hz.1.2, hz.2.2⟩
  rwa [hd'] at this

end DartLean.FPFFiniteComponents
