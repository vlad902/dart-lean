module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_172.Def

@[expose] public section

namespace DartLean

universe u

/-! # `R_171` is a full corner of `R_172 = End(M_S ⊕ S_S)`

With `S = R_171`, `M = eS` and `E = R_172 = End_{S}(M ⊕ S)` (right `S`-modules), let
`g ∈ E` be the projection onto the `S` summand.  Then
* `gEg ≅ End_S(S_S) ≅ S`, via `s ↦ L_s := (m, t) ↦ (0, s t)`;
* `g` is full: the projection onto `M` is `α g β` with `β (m, t) = (0, m)`,
  `α (m, t) = (e t, 0)` (using `e m = m` on `M`), so `1 = α g β + g ∈ EgE`.

Morita II (`FullCornerOf.moritaEqTo`, built on `Corner.corner_isMoritaEquivalent`) then gives
the Morita equivalence. -/

namespace RR_24

variable (prm : R_171.Param.{u})

/-- `R_172 prm`, unfolded (so that its elements coerce to functions). -/
abbrev E : Type u := Module.End (R_171 prm)ᵐᵒᵖ (R_172.M prm × R_171 prm)

/-- Left multiplication by `s`, a right-`S`-linear endomorphism of `S_S`. -/
noncomputable def lmul (s : R_171 prm) : R_171 prm →ₗ[(R_171 prm)ᵐᵒᵖ] R_171 prm where
  toFun t := s * t
  map_add' := mul_add s
  map_smul' r t := by
    simp only [MulOpposite.smul_eq_mul_unop, RingHom.id_apply]
    exact (mul_assoc _ _ _).symm

/-- `S → M`, `t ↦ e t`. -/
noncomputable def toM : R_171 prm →ₗ[(R_171 prm)ᵐᵒᵖ] R_172.M prm :=
  LinearMap.codRestrict (R_172.M prm) (lmul prm (R_171.e prm))
    fun t => (R_172.mem_M prm).2 ⟨t, rfl⟩

/-- The projection onto the `S` summand of `M ⊕ S`. -/
noncomputable def g : E prm :=
  LinearMap.inr _ (R_172.M prm) (R_171 prm) ∘ₗ LinearMap.snd _ (R_172.M prm) (R_171 prm)

@[simp] theorem g_apply (x : R_172.M prm × R_171 prm) : g prm x = (0, x.2) := rfl

theorem g_idem : IsIdempotentElem (g prm) := by
  apply LinearMap.ext; intro x; rfl

/-- `L_s : (m, t) ↦ (0, s t)`. -/
noncomputable def L (s : R_171 prm) : E prm :=
  LinearMap.inr _ (R_172.M prm) (R_171 prm) ∘ₗ lmul prm s ∘ₗ LinearMap.snd _ (R_172.M prm) (R_171 prm)

@[simp] theorem L_apply (s : R_171 prm) (x : R_172.M prm × R_171 prm) : L prm s x = (0, s * x.2) :=
  rfl

theorem L_mem (s : R_171 prm) : L prm s ∈ Subsemigroup.corner (g prm) :=
  (Subsemigroup.mem_corner_iff (g_idem prm)).2
    ⟨LinearMap.ext fun x => by simp [mul_apply_eq_comp],
     LinearMap.ext fun x => by simp [mul_apply_eq_comp]⟩

/-- `S →+* gEg`, `s ↦ L_s`. -/
noncomputable def toCorner : R_171 prm →+* (g_idem prm).Corner where
  toFun s := ⟨L prm s, L_mem prm s⟩
  map_one' := Subtype.ext (LinearMap.ext fun x => by change L prm 1 x = g prm x; simp)
  map_mul' s t := Subtype.ext (LinearMap.ext fun x => by
    change L prm (s * t) x = L prm s (L prm t x)
    simp [mul_assoc])
  map_zero' := Subtype.ext (LinearMap.ext fun x => by change L prm 0 x = 0; simp)
  map_add' s t := Subtype.ext (LinearMap.ext fun x => by
    change L prm (s + t) x = L prm s x + L prm t x
    simp [add_mul])

theorem toCorner_bijective : Function.Bijective (toCorner prm) := by
  constructor
  · intro s t h
    have : (L prm s (0, 1)).2 = (L prm t (0, 1)).2 :=
      congrArg (fun y : (g_idem prm).Corner => (y.val (0, 1)).2) h
    simpa using this
  · rintro ⟨x, hx⟩
    obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff (g_idem prm)).1 hx
    refine ⟨(x (0, 1)).2, Subtype.ext (LinearMap.ext fun y => ?_)⟩
    change L prm (x (0, 1)).2 y = x y
    have hy : x y = x (MulOpposite.op y.2 • ((0, 1) : R_172.M prm × R_171 prm)) := by
      conv_lhs => rw [← h2]
      change x (g prm y) = _
      congr 1
      ext <;> simp
    have h01 : x (0, 1) = (0, (x (0, 1)).2) := by
      conv_lhs => rw [← h1]
      rfl
    rw [hy, map_smul, h01]
    ext <;> simp

theorem g_full : TwoSidedIdeal.span {g prm} = ⊤ := by
  set I := TwoSidedIdeal.span ({g prm} : Set (E prm))
  have hg : g prm ∈ I := TwoSidedIdeal.subset_span rfl
  let α : E prm := LinearMap.inl _ (R_172.M prm) (R_171 prm) ∘ₗ toM prm ∘ₗ
    LinearMap.snd _ (R_172.M prm) (R_171 prm)
  let β : E prm := LinearMap.inr _ (R_172.M prm) (R_171 prm) ∘ₗ (R_172.M prm).subtype ∘ₗ
    LinearMap.fst _ (R_172.M prm) (R_171 prm)
  have hpM : α * g prm * β + g prm = 1 := by
    apply LinearMap.ext
    rintro ⟨m, t⟩
    obtain ⟨s, hs⟩ := (R_172.mem_M prm).1 m.property
    have hem : R_171.e prm * (m : R_171 prm) = m := by
      rw [hs, ← mul_assoc, R_171.e_mul_e]
    ext
    · change R_171.e prm * (m : R_171 prm) + 0 = m
      rw [hem, add_zero]
    · change (0 : R_171 prm) + t = t
      rw [zero_add]
  apply TwoSidedIdeal.eq_top
  rw [← hpM]
  exact I.add_mem (I.mul_mem_right _ _ (I.mul_mem_left _ _ hg)) hg

/-- `R_171` is a full corner of `R_172`. -/
theorem fullCornerOf : FullCornerOf (R_171 prm) (R_172 prm) :=
  show FullCornerOf (R_171 prm) (E prm) from
  ⟨g prm, g_idem prm, g_full prm, ⟨RingEquiv.ofBijective (toCorner prm) (toCorner_bijective prm)⟩⟩

end RR_24

/-- `RINGRELATION_000024`: `RING_000171` (Bergman's ring without IBN) `MORITA_EQ_TO`
`RING_000172` (Bergman's ring with IBN), for every base field `k`.
`R_171 = S` is the full corner `gR_172g` for `g` the projection of `M ⊕ S` onto `S`
(`RR_24.fullCornerOf`), whence Morita II. -/
@[dart_ring_rel]
theorem RR_24 : ∀ prm : R_171.Param.{u}, MoritaEqTo (R_171 prm) (R_172 prm) := fun prm =>
  (RR_24.fullCornerOf prm).moritaEqTo

end DartLean
