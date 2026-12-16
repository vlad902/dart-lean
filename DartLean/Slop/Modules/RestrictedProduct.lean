module

public import DartLean.Slop.Modules.Semihereditary
public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.RingProperties.P_84.Def
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import Mathlib.Order.Filter.Finite

@[expose] public section

/-! # Properties descending from a restricted product to its coefficient ring -/

namespace DartLean

open Filter

variable {ι D : Type*} [Ring D] {S : Subring D} {F : Filter ι} [F.NeBot]

local notation "A" => RestrictedProduct (fun _ : ι => D) (fun _ => (S : Set D)) F

/-- The diagonal embedding of the coefficient ring into the restricted product. -/
def restrictedProductConst : S →+* A where
  toFun s := RestrictedProduct.mk (fun _ => s) (.of_forall fun _ => s.property)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Herbera–Menal, Proposition 1.5(i), on the left. If all finite matrix rings over
the restricted product are left Rickart, the same holds over the coefficient ring:
evaluate a matrix annihilator idempotent where every entry lies in the coefficient ring. -/
theorem isLeftSemihereditaryRing_of_restrictedProduct
    (h : IsLeftSemihereditaryRing A) : IsLeftSemihereditaryRing S := by
  apply isLeftSemihereditaryRing_of_isLeftRickartRing_matrix
  intro n B
  let c : S →+* A := restrictedProductConst
  obtain ⟨E, hE, hfix⟩ := isLeftRickartRing_matrix h n (B.map c)
  have he : ∀ᶠ i in F, ∀ j k, E j k i ∈ S :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => (E j k).property
  obtain ⟨i, hi⟩ := he.exists
  let ev : A →+* D := RestrictedProduct.evalRingHom (fun _ : ι => D) i
  let e : Matrix (Fin n) (Fin n) S := Matrix.of fun j k => ⟨E j k i, hi j k⟩
  have heval : e.map S.subtype = E.map ev := rfl
  have heval_const (X : Matrix (Fin n) (Fin n) S) :
      (X.map c).map ev = X.map S.subtype := rfl
  have hmap_inj : Function.Injective
      (fun X : Matrix (Fin n) (Fin n) S => X.map S.subtype) :=
    Matrix.map_injective Subtype.val_injective
  have he0 : e * B = 0 := by
    apply hmap_inj
    change (e * B).map S.subtype = (0 : Matrix (Fin n) (Fin n) S).map S.subtype
    rw [Matrix.map_mul, heval, ← heval_const B, ← Matrix.map_mul]
    rw [(hfix E).mpr hE.eq]
    simp [Matrix.map_zero, map_zero]
  refine ⟨e, ?_, fun X => ⟨?_, ?_⟩⟩
  · apply hmap_inj
    change (e * e).map S.subtype = e.map S.subtype
    rw [Matrix.map_mul, heval, ← Matrix.map_mul, hE.eq]
  · intro hXB
    have hc : X.map c * B.map c = 0 := by
      rw [← Matrix.map_mul, hXB]
      exact Matrix.map_zero c (map_zero c)
    apply hmap_inj
    change (X * e).map S.subtype = X.map S.subtype
    rw [Matrix.map_mul, heval, ← heval_const X, ← Matrix.map_mul, (hfix _).mp hc]
  · intro hXe
    rw [← hXe, mul_assoc, he0, mul_zero]

/-- Stable range one descends by evaluating the coefficient and the inverse of the
resulting unit at a coordinate where both belong to the coefficient ring. -/
theorem P_27_of_restrictedProduct (h : P_27 A) : P_27 S := by
  intro a b x hxab
  let c : S →+* A := restrictedProductConst
  have hc : c x * c a + c b = 1 := by rw [← map_mul, ← map_add, hxab, map_one]
  obtain ⟨y, u, hu⟩ := h (c a) (c b) (c x) hc
  obtain ⟨i, hy, hv⟩ := (y.property.and (↑(u⁻¹) : A).property).exists
  let z : S := ⟨y i, hy⟩
  let w : S := ⟨(↑(u⁻¹) : A) i, hv⟩
  have hleft := congrArg (fun r : A => r i) u.mul_inv
  have hright := congrArg (fun r : A => r i) u.inv_mul
  rw [hu] at hleft hright
  exact ⟨z, ⟨a + z * b, w, Subtype.ext hleft, Subtype.ext hright⟩, rfl⟩

/-- Left duo descends because a multiplier witnessing membership in a principal
left ideal can be evaluated where it belongs to the coefficient ring. -/
theorem P_84_left_of_restrictedProduct (h : P_84.left A) : P_84.left S := by
  refine fun I => ⟨fun {a} b ha => ?_⟩
  let c : S →+* A := restrictedProductConst
  have hmem : c a * c b ∈ Ideal.span ({c a} : Set A) :=
    (h _).mul_mem_of_left (c b) (Ideal.mem_span_singleton_self (c a))
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨i, hi⟩ := r.property.exists
  have hmul : (⟨r i, hi⟩ : S) * a = a * b :=
    Subtype.ext (congrArg (fun t : A => t i) hr)
  exact hmul ▸ I.mul_mem_left _ ha

end DartLean
