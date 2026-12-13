module

public import DartLean.Slop.RingTheorems.T_102061.Local
public import DartLean.Slop.RingTheorems.T_100118
import DartLean.Slop.TauCetiBridge.Semiperfect
import DartLean.Slop.Products.PiInjective
import TauCeti.RingTheory.Idempotents.Semiperfect

@[expose] public section

/-! # Almost maximal principally injective rings are self-injective

A principally injective commutative domain is a field. Otherwise almost maximality
implies linear compactness. Decompose the resulting semiperfect ring into its
local factors. In each factor, maps from ideals extend by solving the multiplier
congruences in linearly compact subdirectly irreducible quotients and applying
linear compactness again to the full system. Self-injectivity of the intermediate
quotients is Ánh's Theorem 7 (*Morita duality for commutative rings*, Comm. Algebra
18 (1990), 1781–1788). No published statement of the almost maximal implication was found.
-/

namespace DartLean
namespace AlmostMaximalSelfInjective

universe u

variable {R : Type u} [CommRing R]

private noncomputable def cornerProjection {e : R} (he : IsIdempotentElem e) :
    R →+* he.Corner where
  toFun x := ⟨e * x, (Subsemigroup.mem_corner_iff he).mpr
    ⟨by rw [← mul_assoc, he.eq], by rw [mul_right_comm, he.eq]⟩⟩
  map_zero' := Subtype.ext (mul_zero _)
  map_one' := Subtype.ext (mul_one _)
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_mul' x y := Subtype.ext (by
    change e * (x * y) = (e * x) * (e * y)
    rw [← mul_assoc (e * x), mul_right_comm e x e, he.eq, mul_assoc])

private theorem cornerProjection_apply {e : R} (he : IsIdempotentElem e) (x : R) :
    (cornerProjection he x).val = e * x := rfl

private theorem cornerProjection_surjective {e : R} (he : IsIdempotentElem e) :
    Function.Surjective (cornerProjection he) :=
  fun x => ⟨x.val, Subtype.ext ((Subsemigroup.mem_corner_iff he).mp x.property).1⟩

private theorem corner_principallyInjective {e : R} (he : IsIdempotentElem e)
    (hp : P_95.left R) : P_95.left he.Corner := by
  apply (P_95_iff he.Corner).mpr
  intro a b hab
  have ha := ((Subsemigroup.mem_corner_iff he).mp a.property).1
  have hb := ((Subsemigroup.mem_corner_iff he).mp b.property).1
  obtain ⟨s, hs⟩ := (P_95_iff R).mp hp a.val b.val fun t ht => by
    have hta : cornerProjection he t * a = 0 := Subtype.ext (by
      change e * t * a.val = 0
      rw [mul_assoc, ht, mul_zero])
    have htb := congrArg Subtype.val (hab _ hta)
    change e * t * b.val = 0 at htb
    rwa [mul_comm e t, mul_assoc t e, hb] at htb
  exact ⟨cornerProjection he s, Subtype.ext (by
    change b.val = a.val * (e * s)
    rw [← mul_assoc, mul_comm a.val e, ha, hs])⟩

private theorem injective (hlc : IsLinearlyCompact R R) (hp : P_95.left R) : P_80.left R := by
  classical
  have : TauCeti.IsSemiperfectRing R := P_25_iff_tc.mp (p25_of_isLinearlyCompact hlc)
  obtain ⟨n, e, he, hloc⟩ :=
    TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := R)
  let A (i : Fin n) := (he.idem i).Corner
  let f : R →+* ∀ i, A i := RingHom.pi fun i => cornerProjection (he.idem i)
  have f_apply (x : R) (i : Fin n) : (f x i).val = e i * x := rfl
  have hi : Function.Injective f := by
    intro x y heq
    have h (z : R) : (∑ i, (f z i).val) = z := by
      simp only [f_apply]
      rw [← Finset.sum_mul, he.complete, one_mul]
    rw [← h x, ← h y, heq]
  have hs : Function.Surjective f := by
    intro y
    refine ⟨∑ j, (y j).val, funext fun i => Subtype.ext ?_⟩
    rw [f_apply, Finset.mul_sum, Finset.sum_eq_single i]
    · exact ((Subsemigroup.mem_corner_iff (he.idem i)).mp (y i).property).1
    · intro j _ hji
      have hy := ((Subsemigroup.mem_corner_iff (he.idem j)).mp (y j).property).1
      rw [← hy, ← mul_assoc, he.ortho hji.symm, zero_mul]
    · simp
  have hinj (i : Fin n) : P_80.left (A i) := by
    let : IsMulCommutative (A i) := ⟨⟨fun x y => Subtype.ext (mul_comm x.val y.val)⟩⟩
    let : CommRing (A i) := IsMulCommutative.instCommRing
    let : IsLocalRing (A i) := hloc i
    let g := cornerProjection (he.idem i)
    have hglc : P_170.left (A i) := P_170.well_defined
      (g.quotientKerEquivOfSurjective (cornerProjection_surjective (he.idem i)))
      (hlc.quotient (RingHom.ker g))
    exact local_injective hglc (corner_principallyInjective (he.idem i) hp)
  let A' (i : ULift.{u} (Fin n)) := A i.down
  let E : (∀ i, A i) ≃+* (∀ i, A' i) := RingEquiv.piCongrLeft' A Equiv.ulift.symm
  have hpi : P_80.left (∀ i, A' i) :=
    injective_pi A' (fun i => (hinj i.down : Module.Injective (A' i) (A' i)))
  exact P_80.well_defined ((RingEquiv.ofBijective f ⟨hi, hs⟩).trans E).symm hpi

private theorem injective_domain [IsDomain R] (hp : P_95.left R) : P_80.left R := by
  have hfield : IsField R := by
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
    intro a ha
    obtain ⟨b, hb⟩ := (P_95_iff R).mp hp a 1 fun t ht => by
      rw [(mul_eq_zero.mp ht).resolve_right ha, zero_mul]
    exact ⟨b, hb.symm⟩
  let : Field R := hfield.toField
  exact Module.injective_of_isSemisimpleRing R R

end AlmostMaximalSelfInjective

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_102061 : P_174 R ∧ P_95.left R → P_80.left R := by
  rintro ⟨hAM, hp⟩
  let : IsMulCommutative R := hAM.1
  let : CommRing R := IsMulCommutative.instCommRing
  by_cases hd : IsDomain R
  · exact AlmostMaximalSelfInjective.injective_domain hp
  · exact AlmostMaximalSelfInjective.injective (T_100118 ⟨hAM, hd⟩).2 hp

/-- The right-handed implication follows by commutativity. -/
theorem T_102061_right : P_174 R ∧ P_95.right R → P_80.right R := by
  rintro ⟨hAM, hp⟩
  exact T_102061 (R := Rᵐᵒᵖ) ⟨P_174.symmetric hAM, hp⟩

end DartLean
