module

public import DartLean.Slop.RingTheorems.T_101467.FiniteRelations
public import DartLean.Slop.RingTheorems.T_521
public import DartLean.Slop.RingTheorems.T_616
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.RingProperties.P_79.Meta
public import DartLean.Slop.RingProperties.P_84.Meta
public import DartLean.Slop.RingProperties.P_104.Meta
public import DartLean.Slop.RingProperties.P_170.Meta
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.TauCetiBridge.Semiperfect

@[expose] public section

/-! # Right distributive right linearly compact left duo rings are left FPF

Right linear compactness gives semiperfectness, and right distributivity
makes the idempotents central. In each local factor the right ideals form
a chain. A pivot argument (the local finite-presentation step of the
Drozd–Warfield approach, cf. Warfield, *Serial rings and finitely presented
modules*, Corollary 3.4) gives finite solutions with a unit coordinate.
Right linear compactness glues the normalized solutions to a surjection.
The exact rule combines these ingredients; no publication stating it
was found in the sources on serial rings and linear compactness. -/

namespace DartLean

open MulOpposite

universe u

variable {R : Type u} [Ring R]

namespace T101467

private theorem local_fpf [Nontrivial R] (hduo : P_84.left R) (hchain : P_76.right R)
    (hlc : P_170.right R) : P_79.left R := by
  classical
  intro M _ _ hfin hfaith
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R M
  let K := LinearMap.ker π
  let ι := {s : Finset (Fin n → R) // (s : Set (Fin n → R)) ⊆ K}
  have hsol (s : ι) :
      ∃ y : Fin n → R, (∀ v ∈ s.val, ∑ j, v j * y j = 0) ∧ ∃ i, y i = 1 := by
    refine exists_one_solution hduo hchain s.val fun r hr => ?_
    refine FaithfulSMul.eq_of_smul_eq_smul (α := M) fun m => ?_
    obtain ⟨v, rfl⟩ := hπ m
    rw [zero_smul, ← map_smul]
    exact Submodule.span_le.mpr s.property (hr v)
  have hcommon : ∃ i : Fin n, ∀ s : ι,
      ∃ y : Fin n → R, (∀ v ∈ s.val, ∑ j, v j * y j = 0) ∧ y i = 1 := by
    by_contra h
    push Not at h
    choose S hS using h
    let U : ι := ⟨Finset.univ.biUnion (fun i => (S i).val), by
      intro v hv
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hv
      exact (S i).property hi⟩
    obtain ⟨y, hy, i, hi⟩ := hsol U
    exact hS i y (fun v hv => hy v (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩)) hi
  obtain ⟨i, hi⟩ := hcommon
  choose y hy hyi using hi
  let dot (v : Fin n → R) : (Fin n → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
    ∑ j, (LinearMap.proj j).smulRight (op (v j))
  let N (s : ι) : Submodule Rᵐᵒᵖ (Fin n → Rᵐᵒᵖ) :=
    (LinearMap.ker (LinearMap.proj i)) ⊓ ⨅ (v : s.val), LinearMap.ker (dot v)
  let c (s : ι) (j : Fin n) := op (y s j)
  have hdot (v : Fin n → R) (z : Fin n → Rᵐᵒᵖ) :
      (dot v z).unop = ∑ j, v j * (z j).unop := by
    change (opAddEquiv : R ≃+ Rᵐᵒᵖ).symm (dot v z) = _
    simp [dot, map_sum]
  have hmem (s t : ι) (hst : s.val ⊆ t.val) : c t - c s ∈ N s := by
    refine ⟨?_, (Submodule.mem_iInf _).mpr fun v => ?_⟩
    · simp [LinearMap.mem_ker, c, hyi]
    · rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      apply unop_injective
      rw [hdot, hdot, show (∑ j, (v : Fin n → R) j * (c t j).unop) = 0 from
        hy t v (hst v.property), show (∑ j, (v : Fin n → R) j * (c s j).unop) = 0 from
        hy s v v.property]
  obtain ⟨x, hx⟩ := (IsLinearlyCompact.funFin hlc n).system N c (fun F => by
    let U : ι := ⟨F.biUnion (·.val), fun v hv => by
      obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.mp hv
      exact s.property hs⟩
    exact ⟨c U, fun s hs => hmem s U (Finset.subset_biUnion_of_mem (·.val) hs)⟩)
  let z (j : Fin n) := (x j).unop
  let g : (Fin n → R) →ₗ[R] R := ∑ j, (LinearMap.proj j).smulRight (z j)
  have hg (v : Fin n → R) : g v = ∑ j, v j * z j := by simp [g]
  have hKg : K ≤ LinearMap.ker g := by
    intro v hv
    let s : ι := ⟨{v}, by simpa using hv⟩
    have he := (Submodule.mem_iInf _).mp (hx s).2 ⟨v, Finset.mem_singleton_self v⟩
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at he
    have he' := congrArg unop he
    rw [hdot, hdot] at he'
    rw [LinearMap.mem_ker, hg, he']
    exact hy s v (Finset.mem_singleton_self v)
  have hz : z i = 1 := by
    let s : ι := ⟨∅, by simp⟩
    have he := (hx s).1
    change x i - c s i = 0 at he
    simpa [z, c, hyi] using congrArg unop (sub_eq_zero.mp he)
  let e := π.quotKerEquivOfSurjective hπ
  let f : M →ₗ[R] R := (K.liftQ g hKg).comp e.symm.toLinearMap
  have hf (v : Fin n → R) : f (π v) = g v := by
    have he : e.symm (π v) = K.mkQ v := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp [f, he]
  refine ⟨1, f.comp (LinearMap.proj 0), fun r => ⟨fun _ => π (Pi.single i r), ?_⟩⟩
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, hf, hg]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
    (by simp), Pi.single_eq_same, hz, mul_one]

end T101467

@[dart_ring_theorem]
theorem T_101467 : P_104.right R ∧ P_170.right R ∧ P_84.left R → P_79.left R := by
  classical
  rintro ⟨hd, hlc, hduo⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro M _ _ _ _
    exact ⟨0, 0, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  obtain ⟨n, e, he, hlocal⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 (T_521 hlc)
  have hcent (i : Fin n) : IsMulCentral (e i) :=
    Semigroup.mem_center_iff.mpr fun z =>
      (congrArg unop (DistributiveHelpers.idem_comm hd (RingRelationMeta.idemOp (he.idem i))
        (op z)))
  have : Nonempty (Fin n) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have hs := he.complete
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hs
    exact zero_ne_one hs
  refine PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_79
    (fun i => (he.idem i).Corner) (he.ringEquivOfIsMulCentral hcent) fun i => ?_
  let ei := he.idem i
  obtain ⟨_, hloc⟩ := isLocalIdempotent_iff.mp (hlocal i)
  let : IsLocalRing ei.Corner := hloc
  let φ := RingRelationMeta.cornerOp ei
  have hdc : P_104.right ei.Corner :=
    P_104.well_defined φ.symm (MP_7_P_104 (RingRelationMeta.idemOp ei) hd)
  have hlcc : P_170.right ei.Corner :=
    P_170.well_defined φ.symm (MP_7_P_170 (RingRelationMeta.idemOp ei) hlc)
  exact T101467.local_fpf (MP_7_P_84 ei hduo) (T_616 ⟨hloc, hdc⟩) hlcc

end DartLean
