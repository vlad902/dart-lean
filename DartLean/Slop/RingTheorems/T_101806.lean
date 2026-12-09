module

public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.ChainConditions.PFSymmetry
public import DartLean.Slop.Distributive.DistributiveUniformDimHelpers
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_86.Def

@[expose] public section

/-! # Semicommutative left Goldie right co-Hopfian rings are left Kasch

Maximal annihilators of nonzero elements are completely prime, and the left ideals generated
by their witnesses form an independent family. Goldie finiteness thus gives a finite prime
cover of the nonunits. Prime avoidance shows every maximal left ideal annihilates a nonzero
element. The last step is the Kasch criterion of Nicholson–Yousif, *Quasi-Frobenius Rings*,
Proposition 1.44. No published source for the implication was found.
-/

namespace DartLean

open DistributiveUniformDim

variable {R : Type*} [Ring R]

def MaxAnn (P : Ideal R) : Prop :=
  ∃ x : R, x ≠ 0 ∧ P = leftAnnihilator {x} ∧
    ∀ y : R, y ≠ 0 → P ≤ leftAnnihilator {y} → leftAnnihilator {y} ≤ P

theorem exists_maxAnn (hacc : WellFoundedGT {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X})
    {x : R} (hx : x ≠ 0) : ∃ P : Ideal R, MaxAnn P ∧ leftAnnihilator {x} ≤ P := by
  let A : Set {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X} :=
    {I | ∃ y : R, y ≠ 0 ∧ I.val = leftAnnihilator {y} ∧ leftAnnihilator {x} ≤ I.val}
  obtain ⟨P, ⟨y, hy, hPy, hxp⟩, hP⟩ := hacc.exists_maximal A
    ⟨⟨leftAnnihilator {x}, {x}, rfl⟩, x, hx, rfl, le_rfl⟩
  refine ⟨P.val, ⟨y, hy, hPy, ?_⟩, hxp⟩
  intro z hz hle
  let Q : {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X} := ⟨leftAnnihilator {z}, {z}, rfl⟩
  exact hP (y := Q) ⟨z, hz, rfl, hxp.trans hle⟩ hle

theorem maxAnn_mul (hsc : P_32 R) {P : Ideal R} (hP : MaxAnn P)
    {x : R} (hPx : P = leftAnnihilator {x}) {b : R} (hb : b ∉ P) :
    leftAnnihilator {b * x} = P := by
  have hb₀ : b * x ≠ 0 := fun h => hb (hPx ▸ mem_leftAnnihilator_singleton.mpr h)
  have hle : P ≤ leftAnnihilator {b * x} := by
    intro a ha
    exact mem_leftAnnihilator_singleton.mpr (by
      rw [← mul_assoc]
      exact hsc a x (mem_leftAnnihilator_singleton.mp (hPx ▸ ha)) b)
  obtain ⟨y, hy, he, hmax⟩ := hP
  exact le_antisymm (hmax _ hb₀ hle) hle

theorem maxAnn_isCP (hsc : P_32 R) {P : Ideal R} (hP : MaxAnn P) :
    IsCP (P : Set R) := by
  obtain ⟨x, hx, rfl, hmax⟩ := hP
  have hp : MaxAnn (leftAnnihilator ({x} : Set R)) := ⟨x, hx, rfl, hmax⟩
  refine ⟨zero_mem _, add_mem, fun a _ h => Ideal.mul_mem_left _ a h, ?_, ?_, ?_⟩
  · intro a b hb
    exact mem_leftAnnihilator_singleton.mpr (hsc a x (mem_leftAnnihilator_singleton.mp hb) b)
  · intro h
    exact hx (by simpa using mem_leftAnnihilator_singleton.mp h)
  · intro a b hab
    by_cases hb : b ∈ leftAnnihilator ({x} : Set R)
    · exact Or.inr hb
    · left
      have ha := mem_leftAnnihilator_singleton.mp hab
      rw [mul_assoc] at ha
      rw [← maxAnn_mul hsc hp rfl hb]
      exact mem_leftAnnihilator_singleton.mpr ha

theorem maxAnn_antichain {P Q : Ideal R} (hP : MaxAnn P) (hQ : MaxAnn Q)
    (hle : P ≤ Q) : P = Q := by
  obtain ⟨_, _, _, hmax⟩ := hP
  obtain ⟨y, hy, rfl, _⟩ := hQ
  exact le_antisymm hle (hmax y hy hle)

private theorem finite_maxAnn (hsc : P_32 R) (h85 : P_85.left R) :
    Set.Finite {P : Ideal R | MaxAnn P} := by
  classical
  by_contra hn
  let e := Set.Infinite.natEmbedding _ hn
  let P (n : ℕ) : Ideal R := (e n).val
  have hP (n : ℕ) : MaxAnn (P n) := (e n).property
  have hpinj : Function.Injective P := fun i j h => e.injective (Subtype.ext h)
  have hP' := hP
  choose x hx hxP _ using hP'
  let I (n : ℕ) : Ideal R := Ideal.span {x n}
  refine h85 ⟨I, fun n => fun h => hx n (Ideal.span_singleton_eq_bot.mp h), ?_⟩
  intro i
  refine disjoint_iff_inf_le.mpr fun z hz => ?_
  rcases eq_or_ne z 0 with rfl | hz0
  · exact zero_mem _
  have hzsum : z ∈ ⨆ j : {j // j ≠ i}, I j.val := by
    rw [iSup_subtype]
    exact hz.2
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hzsum
  have hex (j : {j // j ≠ i}) : ∃ c ∈ P j.val, c ∉ P i := by
    refine Set.not_subset.mp fun hle => ?_
    exact j.property (hpinj (maxAnn_antichain (hP j.val) (hP i) hle))
  choose c hc hci using hex
  let cs := s.toList.map c
  let d := cs.prod
  have hdi : d ∉ P i := (maxAnn_isCP hsc (hP i)).prod_not_mem cs fun _ h => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
    exact hci j
  have hdj (j : {j // j ≠ i}) (hj : j ∈ s) : d ∈ P j.val :=
    (maxAnn_isCP hsc (hP j.val)).prod_mem cs
      ⟨c j, List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩, hc j⟩
  let K : Ideal R :=
    { carrier := {u | d * u = 0}
      zero_mem' := mul_zero _
      add_mem' := fun {a b} ha hb => by
        change d * (a + b) = 0
        rw [mul_add, ha, hb, add_zero]
      smul_mem' := fun a u hu => by
        change d * (a * u) = 0
        rw [← mul_assoc]
        exact hsc d u hu a }
  have hle : (⨆ j ∈ s, I j.val) ≤ K := by
    refine iSup₂_le fun j hj => (Ideal.span_singleton_le_iff_mem _).mpr ?_
    have hd := hdj j hj
    rw [hxP] at hd
    exact mem_leftAnnihilator_singleton.mp hd
  have hdz : d ∈ leftAnnihilator {z} := mem_leftAnnihilator_singleton.mpr (hle hs)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hz.1
  have hbi : b ∉ P i := fun h => hz0 (hb.symm.trans (mem_leftAnnihilator_singleton.mp (hxP i ▸ h)))
  rw [← hb, maxAnn_mul hsc (hP i) (hxP i) hbi] at hdz
  exact False.elim (hdi hdz)

/-- The final Kasch step: a finite family of completely prime maximal annihilators covering the
nonunits gives left Kasch, using right co-Hopfianity. Shared by `T_101806`–`T_101808`. -/
theorem p81_left_of_finite_maxAnn
    (hfin : Set.Finite {P : Ideal R | MaxAnn P})
    (hsc : P_32 R)
    (hacc : WellFoundedGT {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X})
    (hco : P_83.right R) : P_81.left R := by
  classical
  have hco' (a : R) (ha : ∀ b : R, a * b = 0 → b = 0) : IsUnit a := by
    have hu := hco (MulOpposite.op a)
      (fun b hb => MulOpposite.unop_injective (ha _ (congrArg MulOpposite.unop hb)))
    exact hu.unop
  let F : Finset (Set R) := hfin.toFinset.image fun P : Ideal R => (P : Set R)
  have hF {Q : Set R} (hQ : Q ∈ F) : ∃ P : Ideal R, MaxAnn P ∧ (P : Set R) = Q := by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
    exact ⟨P, (Set.Finite.mem_toFinset _).mp hP, rfl⟩
  refine p81_left_of_forall_isMaximal_ann fun M hM => ?_
  have hsome : ∃ P : Ideal R, MaxAnn P ∧ M ≤ P := by
    by_contra hn
    obtain ⟨a, ha, haf⟩ := exists_forall_not_mem (I := (M : Set R)) (zero_mem _)
      (fun a ha b hb => M.add_mem ha hb) (fun a _ b hb => Ideal.mul_mem_left _ a hb)
      F (fun Q hQ => by
        obtain ⟨P, hP, rfl⟩ := hF hQ
        exact maxAnn_isCP hsc hP) (fun Q hQ hle => by
          obtain ⟨P, hP, rfl⟩ := hF hQ
          exact hn ⟨P, hP, hle⟩)
    have hnu : ¬ IsUnit a := fun hu => hM.ne_top (Ideal.eq_top_of_isUnit_mem _ ha hu)
    obtain ⟨x, hx0, hax⟩ : ∃ x : R, x ≠ 0 ∧ a * x = 0 := by
      by_contra hn
      apply hnu (hco' a fun b hb => by
        by_contra h
        exact hn ⟨b, h, hb⟩)
    obtain ⟨P, hP, hle⟩ := exists_maxAnn hacc hx0
    have hPF : (P : Set R) ∈ F :=
      Finset.mem_image.mpr ⟨P, (Set.Finite.mem_toFinset _).mpr hP, rfl⟩
    exact haf _ hPF (hle (mem_leftAnnihilator_singleton.mpr hax))
  obtain ⟨P, ⟨x, hx, rfl, _⟩, hle⟩ := hsome
  exact ⟨x, hx, fun a ha => mem_leftAnnihilator_singleton.mp (hle ha)⟩

@[dart_ring_theorem]
theorem T_101806 : P_86.left R ∧ P_32 R ∧ P_83.right R → P_81.left R := by
  rintro ⟨⟨h85, hacc⟩, hsc, hco⟩
  exact p81_left_of_finite_maxAnn (finite_maxAnn hsc h85) hsc hacc hco

/-- The opposite-ring form of `T_101806`. -/
theorem T_101806_right : P_86.right R ∧ P_32 R ∧ P_83.left R → P_81.right R :=
  fun ⟨hg, hsc, hco⟩ => T_101806 (R := Rᵐᵒᵖ)
    ⟨hg, P_32.symmetric hsc, (RingProperty.left_iff_right_op R).mp hco⟩

end DartLean
