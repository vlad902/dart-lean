module

public import DartLean.Slop.RingProperties.P_30.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.Socle.TopSimpleSocleHelpers
public import Mathlib.RingTheory.FiniteLength

@[expose] public section

/-! # The left socle under ACC on principal left ideals and simple non-Artinian top -/

namespace DartLean

variable {R : Type*} [Ring R]

private theorem exists_mul_eq_zero_outside_jacobson
    (htop : ¬ IsArtinianRing (R ⧸ Ring.jacobson R)) {x : R} (hx : x ∈ Ring.socle R) :
    ∃ r : R, r * x = 0 ∧ r ∉ Ring.jacobson R := by
  by_contra! h
  let f := LinearMap.toSpanSingleton R (Ring.socle R) ⟨x, hx⟩
  have hle : Ring.jacobson R ≤ LinearMap.ker f := by
    intro r hr
    exact LinearMap.mem_ker.mpr (Subtype.ext (jacobson_mul_socle_eq_zero hr hx))
  have hge : LinearMap.ker f ≤ Ring.jacobson R := by
    intro r hr
    exact h r (congrArg Subtype.val (LinearMap.mem_ker.mp hr))
  let g := (Ring.jacobson R).liftQ f hle
  have hg : Function.Injective g :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ hle hge)
  let : IsSemisimpleModule R (R ⧸ Ring.jacobson R) :=
    IsSemisimpleModule.of_injective g hg
  exact htop (isArtinian_of_tower R (inferInstance : IsArtinian R (R ⧸ Ring.jacobson R)))

private theorem exists_mul_ne_zero_of_notMem_jacobson (hs : P_29 R) {L : Ideal R}
    (hL : L ≠ ⊥) {r : R} (hr : r ∉ Ring.jacobson R) : ∃ y ∈ L, r * y ≠ 0 := by
  by_contra! h
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  obtain ⟨n, a, b, hab⟩ := exists_sum_mul_mul_eq_one_of_P_29 hs hr
  apply hz0
  calc
    z = (∑ i, a i * r * b i) * z := by rw [hab, one_mul]
    _ = 0 := by
      rw [Finset.sum_mul]
      simp only [mul_assoc, h _ (L.mul_mem_left _ hz), mul_zero, Finset.sum_const_zero]

/-- Over a ring with simple non-Artinian top, any principal left ideal properly contained in the
left socle grows by adjoining a simple left ideal. ACC on principal left ideals then makes the
socle itself principal. -/
theorem isPrincipal_socle_of_topSimple_of_accp (hs : P_29 R) (hn : ¬ P_30 R)
    (ha : P_88.left R) : (Ring.socle R).IsPrincipal := by
  classical
  let S : Set {I : Ideal R // I.IsPrincipal} := {I | I.val ≤ Ring.socle R}
  have hS : S.Nonempty := by
    refine ⟨⟨⊥, inferInstance⟩, ?_⟩
    exact show (⊥ : Ideal R) ≤ Ring.socle R from bot_le
  obtain ⟨⟨I, hI⟩, hIS, hmax⟩ := (wellFounded_gt (i := ha)).has_min S hS
  have hIS' : I ≤ Ring.socle R := hIS
  suffices I = Ring.socle R by rwa [← this]
  obtain ⟨x, rfl⟩ := hI.principal
  let C : Ideal R := Ideal.span {x}
  change C = Ring.socle R
  change C ≤ Ring.socle R at hIS'
  by_contra hne
  have hL : ∃ L : Ideal R, IsSimpleModule R L ∧ ¬ L ≤ C := by
    by_contra! h
    apply hne
    refine le_antisymm hIS' ?_
    rw [Ring.socle_def]
    exact sSup_le fun L hL => h L hL
  obtain ⟨L, hL, hLC⟩ := hL
  have hx : x ∈ Ring.socle R := hIS' (Ideal.mem_span_singleton_self x)
  obtain ⟨r, hrx, hr⟩ := exists_mul_eq_zero_outside_jacobson (fun h => hn ⟨hs, h⟩) hx
  obtain ⟨y, hy, hry⟩ := exists_mul_ne_zero_of_notMem_jacobson hs (L := L)
    (fun h => hLC (h ▸ bot_le)) hr
  let D : Ideal R := Ideal.span {x + y}
  have hrxy : r * y ∈ D := by
    simpa only [mul_add, hrx, zero_add] using
      D.mul_mem_left r (Ideal.mem_span_singleton_self (x + y))
  have hLD : L ≤ D := by
    intro z hz
    obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective R
      (m := (⟨r * y, L.mul_mem_left r hy⟩ : L)) (fun h => hry (congrArg Subtype.val h)) ⟨z, hz⟩
    have hza : a * (r * y) = z := congrArg Subtype.val ha
    rw [← hza]
    exact D.mul_mem_left a hrxy
  have hCD : C ≤ D := by
    refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    change x ∈ D
    simpa only [add_sub_cancel_right] using
      D.sub_mem (Ideal.mem_span_singleton_self (x + y)) (hLD hy)
  have hSD : D ≤ Ring.socle R :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      ((Ring.socle R).add_mem hx (le_socle_of_isSemisimpleModule L hy)))
  have hlt : C < D := lt_of_le_of_ne hCD (fun h => hLC (h ▸ hLD))
  exact hmax ⟨D, ⟨⟨x + y, rfl⟩⟩⟩ hSD hlt

/-- A simple non-Artinian top and ACC on principal left ideals force a finitely generated
left socle. The proof obtains a single generator by successive enlargement of principal
left ideals in the socle. A search found no exact published statement. -/
@[dart_ring_theorem]
theorem T_101588 : P_29 R ∧ ¬ P_30 R ∧ P_88.left R → P_99.left R := by
  rintro ⟨hs, hn, ha⟩
  obtain ⟨x, hx⟩ := (isPrincipal_socle_of_topSimple_of_accp hs hn ha).principal
  change (Ring.socle R).FG
  exact ⟨{x}, by simpa using hx.symm⟩

/-- The opposite-ring form. -/
theorem T_101588_right : P_29 R ∧ ¬ P_30 R ∧ P_88.right R → P_99.right R := by
  rintro ⟨hs, hn, ha⟩
  exact T_101588 (R := Rᵐᵒᵖ)
    ⟨(P_29.symmetric_iff R).mp hs, fun h => hn ((P_30.symmetric_iff R).mpr h), ha⟩

end DartLean
