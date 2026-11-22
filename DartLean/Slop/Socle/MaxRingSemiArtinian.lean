module

public import DartLean.Slop.Socle.AbelianSemiArtinianMax
public import DartLean.Slop.Duo.YuQuasiDuo
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingTheorems.T_100165

@[expose] public section

universe u

namespace DartLean

/-! # Semi-Artinian max rings (`T_100367`, `T_100368`)

Two routes from **left semi-Artinian** to **right max ring** (`P_177.left R → P_148.right R`),
both through the second max theorem (Koifman/Markov Thm 1.4,
`MarkovMaxPI.P_148_left_of_quotient_jacobson`: `R` max ⟸ `R ⧸ J` max ∧ `J` T-nilpotent) and
`T_555` (semi-Artinian on one side ⟹ `J` T-nilpotent on the other side).

* **`R ⧸ J` Abelian** (`P_148_right_of_P_177_left_of_abelian_quotient`): `R ⧸ J` is again left
  semi-Artinian and Abelian, hence right max by `T_100194`'s core
  (`AbelianSAMax.P_148_left_of_abelian_of_P_177_right`).  Instances: `R` NI (then `J = Nil R` since
  `J` is nil, so `R ⧸ J` is reduced), `R` quasi-duo on either side (Yu, Cor. 2.4: `R ⧸ J` reduced).
* **PI** (`P_148_left_of_P_51_of_P_177_left`): every prime image of a left semi-Artinian ring has
  a minimal left ideal, which is a faithful simple module, so it is left primitive, hence (PI,
  Kaplansky) simple Artinian.  So Markov's condition (3) holds, hence (4) holds, and Markov's core
  (`MarkovMaxPICore.coreMax`) makes the semiprime PI ring `R ⧸ J` left max; `J` is right
  T-nilpotent (`T_555_mirror`), hence left T-nilpotent (PI, `P_97_right_iff_left_of_P_51`). -/

namespace MaxRingSA

open MulOpposite

variable {R : Type u} [Ring R]

/-! ## Transport lemmas -/

/-- Left semi-Artinian passes to surjective images. -/
theorem P_177_left_of_surjective {S : Type u} [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (h : P_177.left R) : P_177.left S :=
  P_177.well_defined (RingHom.quotientKerEquivOfSurjective hf) (p177_quotient _ h)

/-- Right semi-Artinian passes to surjective images. -/
theorem P_177_right_of_surjective {S : Type u} [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (h : P_177.right R) : P_177.right S :=
  P_177_left_of_surjective (S := Sᵐᵒᵖ) (RingHom.op f)
    (fun s => ⟨op (hf s.unop).choose, by simp [(hf s.unop).choose_spec]⟩) h

/-! ## `R ⧸ J` reduced / Abelian, elementwise -/

/-- `R ⧸ J(R)` is Abelian, stated inside `R`: idempotents modulo `J` commute with everything
modulo `J`. -/
def AbelianModJ (R : Type u) [Ring R] : Prop :=
  ∀ e : R, e * e - e ∈ Ring.jacobson R → ∀ r : R, e * r - r * e ∈ Ring.jacobson R

/-- `R ⧸ J(R)` is reduced, stated inside `R`. -/
def ReducedModJ (R : Type u) [Ring R] : Prop :=
  ∀ x : R, x * x ∈ Ring.jacobson R → x ∈ Ring.jacobson R

theorem P_40_quotient_jacobson_iff : P_40 (R ⧸ Ring.jacobson R) ↔ AbelianModJ R := by
  constructor
  · intro h e he r
    have hid : IsIdempotentElem (Ideal.Quotient.mk (Ring.jacobson R) e) := by
      rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact he
    have := h _ hid (Ideal.Quotient.mk _ r)
    rwa [← map_mul, ← map_mul, Ideal.Quotient.eq] at this
  · intro h e he x
    obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective e
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have he' : e * e - e ∈ Ring.jacobson R := by
      rw [← Ideal.Quotient.eq, map_mul]; exact he
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
    exact h e he' x

theorem isReduced_quotient_jacobson_iff : IsReduced (R ⧸ Ring.jacobson R) ↔ ReducedModJ R := by
  constructor
  · intro h x hx
    have hn : IsNilpotent (Ideal.Quotient.mk (Ring.jacobson R) x) :=
      ⟨2, by rw [pow_two, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hx⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact h.eq_zero _ hn
  · intro h
    refine DartLean.DuoDistributive.isReduced_of_sq fun x hx => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact h x hx

theorem abelianModJ_op_iff : AbelianModJ Rᵐᵒᵖ ↔ AbelianModJ R := by
  constructor
  · intro h e he r
    have he' : op e * op e - op e ∈ Ring.jacobson Rᵐᵒᵖ := by
      rw [TauCeti.Ring.mem_jacobson_mulOpposite_iff, unop_sub, unop_mul, unop_op]; exact he
    have := h (op e) he' (op r)
    rw [TauCeti.Ring.mem_jacobson_mulOpposite_iff, unop_sub, unop_mul, unop_mul, unop_op,
      unop_op] at this
    rw [← neg_sub]; exact neg_mem this
  · intro h e he r
    rw [TauCeti.Ring.mem_jacobson_mulOpposite_iff, unop_sub, unop_mul] at he
    have := h e.unop he r.unop
    rw [TauCeti.Ring.mem_jacobson_mulOpposite_iff, unop_sub, unop_mul, unop_mul, ← neg_sub]
    exact neg_mem this

theorem reducedModJ_op_iff : ReducedModJ Rᵐᵒᵖ ↔ ReducedModJ R := by
  constructor
  · intro h x hx
    have hx' : op x * op x ∈ Ring.jacobson Rᵐᵒᵖ := by
      rw [TauCeti.Ring.mem_jacobson_mulOpposite_iff, unop_mul, unop_op]; exact hx
    have := h (op x) hx'
    rwa [TauCeti.Ring.mem_jacobson_mulOpposite_iff, unop_op] at this
  · intro h x hx
    rw [TauCeti.Ring.mem_jacobson_mulOpposite_iff, unop_mul] at hx
    rw [TauCeti.Ring.mem_jacobson_mulOpposite_iff]
    exact h x.unop hx

theorem abelianModJ_of_reducedModJ (h : ReducedModJ R) : AbelianModJ R := by
  rw [← P_40_quotient_jacobson_iff]
  have := isReduced_quotient_jacobson_iff.mpr h
  exact fun e he x => IsIdempotentElem.mul_comm_of_isReduced he x

/-! ## Abelian `R ⧸ J` -/

/-- **Right semi-Artinian ∧ `R ⧸ J` Abelian ⟹ left max** (left-handed core). -/
theorem P_148_left_of_P_177_right_of_abelian_quotient (hsa : P_177.right R)
    (hab : P_40 (R ⧸ Ring.jacobson R)) : P_148.left R :=
  MarkovMaxPI.P_148_left_of_quotient_jacobson
    (AbelianSAMax.P_148_left_of_abelian_of_P_177_right hab
      (P_177_right_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective hsa))
    (T_555 hsa)

/-- **Left semi-Artinian ∧ `R ⧸ J` Abelian ⟹ right max.**  Generalizes `T_100194` (idempotents
lift modulo the nil ideal `J`, so `R` Abelian ⟹ `R ⧸ J` Abelian). -/
theorem P_148_right_of_P_177_left_of_abelian_quotient (hsa : P_177.left R)
    (hab : P_40 (R ⧸ Ring.jacobson R)) : P_148.right R :=
  P_148_left_of_P_177_right_of_abelian_quotient (R := Rᵐᵒᵖ)
    (P_177.well_defined (RingEquiv.opOp R) hsa)
    (P_40_quotient_jacobson_iff.mpr
      (abelianModJ_op_iff.mpr (P_40_quotient_jacobson_iff.mp hab)))

/-- Left semi-Artinian ∧ `R ⧸ J` reduced ⟹ right max. -/
theorem P_148_right_of_P_177_left_of_reducedModJ (hsa : P_177.left R) (hred : ReducedModJ R) :
    P_148.right R :=
  P_148_right_of_P_177_left_of_abelian_quotient hsa
    (P_40_quotient_jacobson_iff.mpr (abelianModJ_of_reducedModJ hred))

/-- NI + left semi-Artinian: `J` is nil, so `x * x ∈ J` makes `x` nilpotent, and in an NI ring
every nilpotent lies in `J` (the left ideal `R x` is nil). -/
theorem reducedModJ_of_P_33_of_P_177_left (hni : P_33 R) (hsa : P_177.left R) :
    ReducedModJ R := by
  intro x hx
  obtain ⟨n, hn⟩ := isNilpotent_of_mem_jacobson_of_semiArtinian hsa hx
  have hxn : IsNilpotent x := ⟨2 * n, by rw [pow_mul, sq, hn]⟩
  refine DartLean.CenterTopRegular.le_jacobson_of_forall_isNilpotent (I := Ideal.span {x}) ?_ (Ideal.subset_span rfl)
  intro y hy
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  exact hni.2.1 x b hxn

/-- Quasi-duo on the left: `R ⧸ J` is reduced (Yu, Cor. 2.4). -/
theorem reducedModJ_of_P_96_left (hqd : P_96.left R) : ReducedModJ R :=
  isReduced_quotient_jacobson_iff.mp (YuQD.isReduced_quotient_jacobson_of_P_96_left hqd)

/-- Quasi-duo on the right: `R ⧸ J` is reduced (Yu, Cor. 2.4, mirrored). -/
theorem reducedModJ_of_P_96_right (hqd : P_96.right R) : ReducedModJ R :=
  reducedModJ_op_iff.mp (reducedModJ_of_P_96_left (R := Rᵐᵒᵖ) hqd)

/-! ## PI -/

/-- A prime left semi-Artinian ring is left primitive: a minimal left ideal is a faithful simple
module. -/
theorem P_74_left_of_P_9_of_P_177_left {A : Type u} [Ring A] [Nontrivial A] (h9 : P_9 A)
    (hsa : P_177.left A) : P_74.left A := by
  obtain ⟨L, -, hL0, hmin⟩ := hsa ⊥ bot_ne_top
  have hatom : IsAtom L :=
    ⟨hL0, fun M hM => (hmin M bot_le hM.le).resolve_right hM.ne⟩
  have : IsSimpleModule A L := isSimpleModule_iff_isAtom.mpr hatom
  obtain ⟨l, hlL, hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
  refine ⟨L, inferInstance, inferInstance, inferInstance, ⟨fun {a b} hab => ?_⟩⟩
  rw [← sub_eq_zero]
  have hr : ∀ r, (a - b) * r * l = 0 := fun r => by
    have := congrArg Subtype.val (hab ⟨r * l, L.smul_mem r hlL⟩)
    simp only [SetLike.val_smul, smul_eq_mul] at this
    rw [sub_mul, sub_mul, mul_assoc, mul_assoc, this, sub_self]
  exact (h9 _ _ hr).resolve_right hl0

/-- Markov's condition (3) for a left semi-Artinian PI ring: every nontrivial prime image is
simple (Artinian), by `P_74_left_of_P_9_of_P_177_left` and Kaplansky's theorem. -/
theorem primesSimple_of_P_51_of_P_177_left (h51 : P_51 R) (hsa : P_177.left R) :
    MarkovMaxPI.PrimesSimple R := fun _ _ f hf _ h9 =>
  (Kaplansky.P_4_of_P_74_of_P_51
    (P_74_left_of_P_9_of_P_177_left h9 (P_177_left_of_surjective f hf hsa))
    (P_51_of_surjective f hf h51)).1

/-- **PI + left semi-Artinian ⟹ left max.** -/
theorem P_148_left_of_P_51_of_P_177_left (h51 : P_51 R) (hsa : P_177.left R) : P_148.left R := by
  have h4 : MarkovMaxPI.CenterRegularQuot R :=
    MarkovMaxPI.centerRegularQuot_of_primesSimple (primesSimple_of_P_51_of_P_177_left h51 hsa)
  have hq : P_148.left (R ⧸ Ring.jacobson R) :=
    MarkovMaxPICore.coreMax _ MarkovMaxPI.P_11_quotient_jacobson
      (P_51_of_surjective _ Ideal.Quotient.mk_surjective h51)
      (MarkovMaxPICore.CenterRegularQuot.comp h4 _ Ideal.Quotient.mk_surjective)
  exact MarkovMaxPI.P_148_left_of_quotient_jacobson hq
    ((P_97_right_iff_left_of_P_51 h51).mp (T_555_mirror hsa))

/-- **PI + left semi-Artinian ⟹ right max** (via `T_100165`). -/
theorem P_148_right_of_P_51_of_P_177_left (h51 : P_51 R) (hsa : P_177.left R) :
    P_148.right R :=
  ((and_congr_right_iff.mp T_100165 h51)).mpr (P_148_left_of_P_51_of_P_177_left h51 hsa)

end MaxRingSA

end DartLean
