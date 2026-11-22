module

public import DartLean.Slop.Rings.R_80.P_163
public import DartLean.Slop.Rings.R_80.DimensionAux

@[expose] public section

namespace DartLean

universe u

/-! # The two Peirce corners of `RING_000080` at the projection onto `X`

`eX : (x, y) ↦ (x, 0)` is an idempotent of `B`, with

* `(1 − eX) B (1 − eX) ≅ End_F(Y)` (`R_80.cornerYEquiv`, through `liftV`), and
* `eX B eX ≅ ((1 − eX) B (1 − eX))ᵐᵒᵖ` (`R_80.cornerXEquiv`), because the involution of
  `P_163.lean` sends `eX` to `1 − eX` (`R_80.star_eX`).
-/

/-- In a star ring, if `star e = f` then the corner at `e` is anti-isomorphic to the corner at
`f`. -/
def cornerStarEquiv {R : Type*} [Ring R] [StarRing R] {e f : R} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hef : star e = f) : he.Corner ≃+* (hf.Corner)ᵐᵒᵖ where
  toFun x := MulOpposite.op ⟨star x.val, (Subsemigroup.mem_corner_iff hf).mpr (by
    obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff he).mp x.property
    refine ⟨?_, ?_⟩
    · rw [← hef, ← star_mul, h2]
    · rw [← hef, ← star_mul, h1])⟩
  invFun y := ⟨star (MulOpposite.unop y).val, (Subsemigroup.mem_corner_iff he).mpr (by
    have hfe : star f = e := by rw [← hef, star_star]
    obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff hf).mp (MulOpposite.unop y).property
    refine ⟨?_, ?_⟩
    · rw [← hfe, ← star_mul, h2]
    · rw [← hfe, ← star_mul, h1])⟩
  left_inv x := Subtype.ext (star_star x.val)
  right_inv y := by
    apply MulOpposite.unop_injective
    exact Subtype.ext (star_star _)
  map_mul' x y := by
    apply MulOpposite.unop_injective
    exact Subtype.ext (star_mul x.val y.val)
  map_add' x y := by
    apply MulOpposite.unop_injective
    exact Subtype.ext (star_add x.val y.val)

namespace R_80

variable (prm : R_80.Param.{u})

/-- The projection onto `X`. -/
noncomputable def eXE : E_80 prm :=
  (LinearMap.inl (F_80 prm) (X_80 prm) (Y_80 prm)).comp
    (LinearMap.fst (F_80 prm) (X_80 prm) (Y_80 prm))

theorem eXE_apply (x : X_80 prm) (y : Y_80 prm) : eXE prm (x, y) = (x, 0) := rfl

theorem eXE_mem : eXE prm ∈ sub prm := by
  classical
  exact ⟨fun i => ⟨{i}, fun u hu => hu i (Finset.mem_singleton_self i)⟩,
    ∅, ∅, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `eX` as an element of `R_80`. -/
noncomputable def eX : R_80 prm := ⟨eXE prm, eXE_mem prm⟩

theorem eX_idem : IsIdempotentElem (eX prm) :=
  Subtype.ext (LinearMap.ext fun ⟨_, _⟩ => rfl)

theorem one_sub_eX_val_apply (x : X_80 prm) (y : Y_80 prm) :
    (1 - eX prm : R_80 prm).val (x, y) = (0, y) := by
  change (x, y) - (x, 0) = _
  simp

theorem isAdj_eX : IsAdj (eX prm).val (1 - eX prm : R_80 prm).val := by
  rintro ⟨x, y⟩ ⟨x', y'⟩
  rw [one_sub_eX_val_apply]
  change pair (x, 0) (x', y') = pair (x, y) (0, y')
  simp [pair, dot_zero_left, dot_zero_right]

theorem star_eX : (letI := starRing prm; star (eX prm)) = 1 - eX prm :=
  starElt_eq_of_isAdj prm (isAdj_eX prm)

/-! ### `(1 − eX) B (1 − eX) ≅ End_F(Y)` -/

theorem liftV_mem_corner (v : Module.End (F_80 prm) (Y_80 prm)) :
    (⟨liftV prm v, liftV_mem_sub prm v⟩ : R_80 prm) ∈ Subsemigroup.corner (1 - eX prm) := by
  refine (Subsemigroup.mem_corner_iff (eX_idem prm).one_sub).mpr ⟨?_, ?_⟩
  · refine Subtype.ext (LinearMap.ext fun ⟨x, y⟩ => ?_)
    change (1 - eX prm : R_80 prm).val (liftV prm v (x, y)) = liftV prm v (x, y)
    rw [liftV_apply, one_sub_eX_val_apply]
  · refine Subtype.ext (LinearMap.ext fun ⟨x, y⟩ => ?_)
    change liftV prm v ((1 - eX prm : R_80 prm).val (x, y)) = liftV prm v (x, y)
    rw [one_sub_eX_val_apply, liftV_apply, liftV_apply]

/-- Read off the `V`-block. -/
noncomputable def vBlock (f : E_80 prm) : Module.End (F_80 prm) (Y_80 prm) :=
  (LinearMap.snd (F_80 prm) (X_80 prm) (Y_80 prm)).comp
    (f.comp (LinearMap.inr (F_80 prm) (X_80 prm) (Y_80 prm)))

/-- **`(1 − eX) B (1 − eX) ≅ End_F(Y)`.** -/
noncomputable def cornerYEquiv :
    Module.End (F_80 prm) (Y_80 prm) ≃+* ((eX_idem prm).one_sub).Corner where
  toFun v := ⟨⟨liftV prm v, liftV_mem_sub prm v⟩, liftV_mem_corner prm v⟩
  invFun x := vBlock prm x.val.val
  left_inv v := LinearMap.ext fun y => by simp [vBlock, liftV_apply]
  right_inv x := by
    obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff (eX_idem prm).one_sub).mp x.property
    refine Subtype.ext (Subtype.ext (LinearMap.ext fun ⟨a, b⟩ => ?_))
    have h1' : ∀ z, (1 - eX prm : R_80 prm).val (x.val.val z) = x.val.val z := fun z =>
      congrArg (fun g : R_80 prm => g.val z) h1
    have h2' : ∀ z, x.val.val ((1 - eX prm : R_80 prm).val z) = x.val.val z := fun z =>
      congrArg (fun g : R_80 prm => g.val z) h2
    change liftV prm (vBlock prm x.val.val) (a, b) = x.val.val (a, b)
    rw [liftV_apply, ← h2' (a, b), one_sub_eX_val_apply, ← h1' (0, b), one_sub_eX_val_apply]
    rfl
  map_mul' v w := Subtype.ext (Subtype.ext (liftV_mul prm v w))
  map_add' v w := Subtype.ext (Subtype.ext (LinearMap.ext fun ⟨x, y⟩ => by
    change liftV prm (v + w) (x, y) = liftV prm v (x, y) + liftV prm w (x, y)
    simp [liftV_apply]))

/-- **`eX B eX ≅ ((1 − eX) B (1 − eX))ᵐᵒᵖ`.** -/
noncomputable def cornerXEquiv : (eX_idem prm).Corner ≃+* (((eX_idem prm).one_sub).Corner)ᵐᵒᵖ :=
  letI := starRing prm
  cornerStarEquiv (eX_idem prm) (eX_idem prm).one_sub (star_eX prm)

end R_80

end DartLean
