module

public import DartLean.Slop.Duo.DuoINQF
public import DartLean.Slop.RingTheorems.T_106
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.TauCetiBridge.Semiperfect
public import DartLean.Slop.FPF.StronglyRegularFPF
public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.RingProperties.P_19.Meta
public import DartLean.Slop.RingProperties.P_82.Meta
public import DartLean.Slop.RingProperties.P_84.Meta

@[expose] public section

/-! # Left perfect, left duo, right IN rings are QF

* `DuoIN.P_106_left_corner` / `DuoIN.P_106_right_corner`: IN passes to the corner `eRe` of a
  central idempotent.
* `DuoIN.isMulCentral_of_duo`: idempotents of a left duo ring are central.
* `DuoIN.P_19_of_perfect`: a left perfect ring is semiperfect, so (left duo ⟹
  abelian) a finite product of local corners, each left perfect, left duo and right IN, hence QF by
  `DuoIN.P_19_of_tnil`; and QF is closed under finite products.
-/

universe u

namespace DartLean

namespace DuoIN

open MulOpposite

variable {R : Type u} [Ring R]

/-- Left IN passes to the corner of a central idempotent. -/
theorem P_106_left_corner {e : R} (he : IsIdempotentElem e) (hc : ∀ r : R, e * r = r * e)
    (h : P_106.left R) : P_106.left he.Corner := by
  let lift : Ideal he.Corner → Ideal R := fun B =>
    { carrier := {z | ∃ y ∈ B, z = y.val}
      add_mem' := by
        rintro _ _ ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
        exact ⟨y + y', B.add_mem hy hy', rfl⟩
      zero_mem' := ⟨0, B.zero_mem, rfl⟩
      smul_mem' := by
        rintro s _ ⟨y, hy, rfl⟩
        refine ⟨⟨e * s * e, ⟨s, rfl⟩⟩ * y, B.mul_mem_left _ hy, ?_⟩
        change s * y.val = e * s * e * y.val
        rw [mul_assoc (e * s) e, Corner.mul_val he y, hc s, mul_assoc, Corner.mul_val he y] }
  intro B B' a
  constructor
  · intro ha
    obtain ⟨b, c, hb, hc', habc⟩ := (h (lift B) (lift B') a.val).mp fun z hz => by
      obtain ⟨⟨y, hy, rfl⟩, ⟨y', hy', hyy'⟩⟩ := Submodule.mem_inf.mp hz
      have : y = y' := Subtype.ext hyy'
      subst this
      exact congrArg Subtype.val (ha y (Submodule.mem_inf.mpr ⟨hy, hy'⟩))
    refine ⟨⟨e * b * e, ⟨b, rfl⟩⟩, ⟨e * c * e, ⟨c, rfl⟩⟩, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · apply Subtype.ext
      change x.val * (e * b * e) = 0
      rw [← mul_assoc, ← mul_assoc, Corner.val_mul he x, hb x.val ⟨x, hx, rfl⟩, zero_mul]
    · apply Subtype.ext
      change x.val * (e * c * e) = 0
      rw [← mul_assoc, ← mul_assoc, Corner.val_mul he x, hc' x.val ⟨x, hx, rfl⟩, zero_mul]
    · apply Subtype.ext
      change a.val = e * b * e + e * c * e
      rw [← add_mul, ← mul_add, ← habc, Corner.mul_val he a, Corner.val_mul he a]
  · rintro ⟨b, c, hb, hc', rfl⟩ x hx
    rw [mul_add, hb x (Submodule.mem_inf.mp hx).1, hc' x (Submodule.mem_inf.mp hx).2, add_zero]

/-- Right IN passes to the corner of a central idempotent. -/
theorem P_106_right_corner {e : R} (he : IsIdempotentElem e) (hc : ∀ r : R, e * r = r * e)
    (h : P_106.right R) : P_106.right he.Corner := by
  have he' : IsIdempotentElem (op e) := by rw [IsIdempotentElem, ← op_mul, he.eq]
  have hc' : ∀ r : Rᵐᵒᵖ, op e * r = r * op e := fun r => by
    apply unop_injective
    simp [hc]
  exact P_106.well_defined (opCornerEquiv' he he').symm (P_106_left_corner he' hc' h)

/-- In a left duo ring every idempotent is central: `e r = e r e = r e`. -/
theorem comm_of_duo (h84 : P_84.left R) {e : R} (he : IsIdempotentElem e) (r : R) :
    e * r = r * e := by
  obtain ⟨r', hr'⟩ := duoL h84 e r
  obtain ⟨r'', hr''⟩ := duoL h84 (1 - e) r
  have h1 : e * r * e = e * r := by rw [hr', mul_assoc, he.eq]
  have h2 : (1 - e) * r * e = 0 := by
    rw [hr'', mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
  rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h2
  rw [← h1, h2]

/-- A left perfect, left duo, right IN ring is quasi-Frobenius. -/
theorem P_19_of_perfect (h84 : P_84.left R) (h106 : P_106.right R) (h82 : P_82.left R) :
    P_19 R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Finite R := Finite.of_subsingleton
    exact ⟨(inferInstance : IsNoetherianRing R), Module.Baer.injective fun I g => ⟨0, fun x hx => Subsingleton.elim _ _⟩⟩
  obtain ⟨n, ε, hco, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25
    (T_106 (Or.inl h82))
  have hcen : ∀ i, IsMulCentral (ε i) := fun i =>
    Semigroup.mem_center_iff.mpr fun z => (comm_of_duo h84 (hco.idem i) z).symm
  have hne : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hco.complete
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  refine PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_19 (fun i => (hco.idem i).Corner)
    (hco.ringEquivOfIsMulCentral hcen) fun i => ?_
  obtain ⟨_, hlocal⟩ := isLocalIdempotent_iff.mp (hloc i)
  have h82c : P_82.left (hco.idem i).Corner := MP_7_P_82 (hco.idem i) h82
  refine P_19_of_tnil (MP_7_P_84 (hco.idem i) h84)
    (P_106_right_corner (hco.idem i) (comm_of_duo h84 (hco.idem i)) h106) fun f hf => ?_
  exact h82c.2 f fun j => TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr (hf j)

/-- Mirror of `P_19_of_perfect`: a right perfect, right duo, left IN ring is
quasi-Frobenius. -/
theorem P_19_of_perfect_mirror (h84 : P_84.right R) (h106 : P_106.left R)
    (h82 : P_82.right R) : P_19 R :=
  (SymmetricRingProperty.symmetric_iff R P_19).mpr
    (P_19_of_perfect (R := Rᵐᵒᵖ) h84
      ((RingProperty.left_iff_right_op (P := P_106) R).mp h106) h82)

end DuoIN

end DartLean
