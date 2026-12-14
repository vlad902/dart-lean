module

public import DartLean.Slop.RingTheorems.T_102199.CommutatorIdeals
public import DartLean.Slop.RingTheorems.T_102199.FiniteTruncations
public import DartLean.Slop.RingTheorems.T_102199.ResidualStructure
public import DartLean.Slop.Socle.DuoSocleMirror
public import TauCeti.RingTheory.Jacobson.MulOpposite
public import TauCeti.RingTheory.LocalRing.Residue

@[expose] public section

/-! # Closed cosets and ideal algebra in the opposite residual quotient -/

/-! ## Closed cosets in the opposite residual quotient -/

namespace DartLean.T102199

open MulOpposite

universe u

namespace ResidualClosure

variable {R : Type u} [Ring R]
variable (hl : P_84.left R) (hr : P_84.right R) (U : Ideal R) [U.IsTwoSided]

local notation "Q" => R ⧸ U
local notation "q" => Ideal.Quotient.mk U
local notation "opI" => DuoSocle.opIdealOrderIso hl hr

/-- An ideal of the opposite quotient, read as an ideal in the ambient duo ring. -/
def pull (I : Ideal Qᵐᵒᵖ) : Ideal R := (opI).symm (I.comap (q).op)

theorem mem_pull {I : Ideal Qᵐᵒᵖ} {x : R} :
    x ∈ pull hl hr U I ↔ op (q x) ∈ I := Iff.rfl

private theorem op_quotient_surjective : Function.Surjective (q).op := by
  intro x
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x.unop
  exact ⟨op r, congrArg op hr⟩

private theorem comap_sup_of_surjective {A B : Type u} [Ring A] [Ring B]
    (f : A →+* B) (hf : Function.Surjective f) (I J : Ideal B) :
    (I ⊔ J).comap f = I.comap f ⊔ J.comap f := by
  refine le_antisymm ?_ (Ideal.le_comap_sup f)
  intro a ha
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (show f a ∈ I ⊔ J from ha)
  obtain ⟨u, rfl⟩ := hf x
  obtain ⟨v, rfl⟩ := hf y
  have he : f (a - v) = f u := by rw [map_sub, ← hxy, add_sub_cancel_right]
  refine Submodule.mem_sup.mpr ⟨a - v, ?_, v, hy, sub_add_cancel _ _⟩
  change f (a - v) ∈ I
  rwa [he]

theorem pull_sup (I J : Ideal Qᵐᵒᵖ) :
    pull hl hr U (I ⊔ J) = pull hl hr U I ⊔ pull hl hr U J := by
  change (opI).symm ((I ⊔ J).comap (q).op) = _
  rw [comap_sup_of_surjective _ (op_quotient_surjective U), OrderIso.map_sup]
  rfl

theorem pull_iInf {ι : Type u} (I : ι → Ideal Qᵐᵒᵖ) :
    pull hl hr U (⨅ i, I i) = ⨅ i, pull hl hr U (I i) := by
  ext a
  simp only [mem_pull, Submodule.mem_iInf]

private theorem opSpan (t : R) : opI (Ideal.span {t}) = Ideal.span {op t} := by
  refine le_antisymm ?_ ?_
  · apply (opI).le_symm_apply.mp ?_
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _))
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _))

theorem pull_span (t : R) :
    pull hl hr U (Ideal.span {op (q t)}) = Ideal.span {t} ⊔ U := by
  apply (opI).injective
  change opI ((opI).symm ((Ideal.span {op (q t)}).comap (q).op)) = _
  rw [OrderIso.apply_symm_apply, (opI).map_sup, opSpan]
  have hmap : (Ideal.span {op t}).map (q).op = Ideal.span {op (q t)} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have hker : (⊥ : Ideal Qᵐᵒᵖ).comap (q).op = opI U := by
    ext x
    change (q).op x = 0 ↔ x.unop ∈ U
    change op (q x.unop) = 0 ↔ x.unop ∈ U
    rw [← op_zero, op_inj, Ideal.Quotient.eq_zero_iff_mem]
  rw [← hmap, Ideal.comap_map_of_surjective _ (op_quotient_surjective U), hker]

/-- Pullback of annihilator-closed ideals supplies all the closure inputs for
the right-multiplication proof over the opposite quotient. -/
noncomputable def ofOppositeQuotient (hi : P_80.left R) (hU : IsClosedIdeal U) :
    ResidualClosure Qᵐᵒᵖ where
  closed I := IsClosedIdeal (pull hl hr U I)
  closed_span x := by
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective x.unop
    have he : op (q t) = x := congrArg op ht
    rw [← he, pull_span]
    exact IsClosedIdeal.sup hi (by simpa using isClosedIdeal_span_finset hl hr hi {t}) hU
  closed_sup := fun hI hJ => by rw [pull_sup]; exact IsClosedIdeal.sup hi hI hJ
  closed_iInf := fun I hI => by rw [pull_iInf]; exact IsClosedIdeal.iInf hI
  closed_colon x hI := by
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective x.unop
    refine IsClosedIdeal.of_mul_mem hI t fun a => ?_
    rw [mem_pull, Submodule.mem_colon_singleton, smul_eq_mul, mem_pull, map_mul, op_mul, ht]
    rfl
  solve I a hI hfin := by
    choose b hb using fun i => Ideal.Quotient.mk_surjective (a i).unop
    have he (i) : op (q (b i)) = a i := congrArg op (hb i)
    obtain ⟨x, hx⟩ := exists_mem_cosets_of_isClosedIdeal hi (pull hl hr U ∘ I) b hI (by
      intro T
      obtain ⟨x, hx⟩ := hfin T
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x.unop
      refine ⟨r, fun i hi' => ?_⟩
      change op (q (r - b i)) ∈ I i
      rw [map_sub, op_sub, he, hr]
      exact hx i hi')
    refine ⟨op (q x), fun i => ?_⟩
    have hh := hx i
    change op (q (x - b i)) ∈ I i at hh
    rwa [map_sub, op_sub, he] at hh

theorem isLinearlyCompact_of_unop {A : Type u} [Ring A]
    (hl : P_84.left A) (hr : P_84.right A)
    (h : IsLinearlyCompact Aᵐᵒᵖ Aᵐᵒᵖ) : IsLinearlyCompact A A := by
  intro ι I c hfin
  let J (i : ι) := DuoSocle.opIdealOrderIso hl hr (I i)
  obtain ⟨x, hx⟩ := h ι J (fun i => op (c i)) (by
    intro F
    obtain ⟨x, hx⟩ := hfin F
    exact ⟨op x, fun i hi => hx i hi⟩)
  exact ⟨x.unop, fun i => hx i⟩

private theorem isLinearlyCompact_of_surjective_semilinear {A B M N : Type u}
    [Ring A] [Ring B] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    {f : A →+* B} (h : IsLinearlyCompact A M) (g : M →ₛₗ[f] N) (hg : Function.Surjective g) :
    IsLinearlyCompact B N := by
  intro ι I a hfin
  choose b hb using fun i => hg (a i)
  let J (i : ι) := (I i).comap g
  obtain ⟨x, hx⟩ := h ι J b (by
    intro F
    obtain ⟨z, hz⟩ := hfin F
    obtain ⟨y, rfl⟩ := hg z
    refine ⟨y, fun i hi => ?_⟩
    change g (y - b i) ∈ I i
    rw [map_sub, hb]
    exact hz i hi)
  refine ⟨g x, fun i => ?_⟩
  have hh := hx i
  change g (x - b i) ∈ I i at hh
  rwa [map_sub, hb] at hh

/-- Linear compactness of the ambient quotient transfers to the corresponding
quotient of the opposite ring, using the duo ideal correspondence. -/
theorem isLinearlyCompact_opposite_quotient {J : Ideal Qᵐᵒᵖ} [J.IsTwoSided]
    {T : Ideal R} (hTJ : T ≤ pull hl hr U J)
    (hT : IsLinearlyCompact R (R ⧸ T)) : IsLinearlyCompact Qᵐᵒᵖ (Qᵐᵒᵖ ⧸ J) := by
  let f := (Ideal.Quotient.mk J).op.comp ((RingEquiv.opOp Q).toRingHom.comp q)
  let p := T.liftQ f.toSemilinearMap fun x hx => LinearMap.mem_ker.mpr (by
    change op (Ideal.Quotient.mk J (op (q x))) = 0
    rw [← op_zero, op_inj]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr ((mem_pull hl hr U).mp (hTJ hx)))
  have hp : Function.Surjective p := by
    intro a
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective a.unop
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x.unop
    refine ⟨T.mkQ r, ?_⟩
    change op (Ideal.Quotient.mk J (op (q r))) = a
    rw [hr]
    exact congrArg op hx
  have hQ : P_84.left Qᵐᵒᵖ ∧ P_84.right Qᵐᵒᵖ :=
    ⟨duo_right_of_surjective q Ideal.Quotient.mk_surjective hr,
      (RingProperty.left_iff_right_op Q).mp (duo_of_surjective q Ideal.Quotient.mk_surjective hl)⟩
  have hY₀ := isLinearlyCompact_of_surjective_semilinear hT p hp
  have hY := isLinearlyCompact_of_unop
    (duo_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective hQ.1)
    (duo_right_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective hQ.2) hY₀
  exact isLinearlyCompact_quotient_restrictScalars J hY

end ResidualClosure

end DartLean.T102199

/-! ## Ideal algebra in the opposite residual quotient -/

namespace DartLean.T102199.ResidualClosure

open MulOpposite

universe u

variable {R : Type u} [Ring R]
variable (hl : P_84.left R) (hr : P_84.right R) (U : Ideal R) [U.IsTwoSided]

local notation "Q" => R ⧸ U
local notation "Y" => Qᵐᵒᵖ
local notation "q" => Ideal.Quotient.mk U
local notation "opI" => DuoSocle.opIdealOrderIso hl hr
local notation "p" => pull hl hr U

theorem oppositeQuotient_surjective : Function.Surjective (q).op := by
  intro x
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x.unop
  exact ⟨op r, congrArg op hr⟩

/-- The image of an ideal in the opposite quotient. -/
def image (A : Ideal R) : Ideal Y := (opI A).map (q).op

local notation "im" => image hl hr U

theorem image_mono : Monotone im :=
  fun _ _ h => Ideal.map_mono ((opI).monotone h)

theorem pull_mono : Monotone p :=
  fun _ _ h => ((opI).symm).monotone (Ideal.comap_mono h)

theorem pull_injective : Function.Injective p := by
  intro A B he
  apply Ideal.comap_injective_of_surjective (q).op (oppositeQuotient_surjective U)
  exact ((opI).symm).injective he

theorem pull_bot : p (⊥ : Ideal Y) = U := by
  ext x
  rw [mem_pull]
  change op (q x) = 0 ↔ x ∈ U
  rw [← op_zero, op_inj, Ideal.Quotient.eq_zero_iff_mem]

theorem pull_image (A : Ideal R) : p (im A) = A ⊔ U := by
  have hker : (⊥ : Ideal Y).comap (q).op = opI U := by
    have := pull_bot hl hr U
    rwa [pull, (opI).symm_apply_eq] at this
  unfold pull image
  rw [Ideal.comap_map_of_surjective _ (oppositeQuotient_surjective U), hker, ((opI).symm).map_sup,
    (opI).symm_apply_apply, (opI).symm_apply_apply]

theorem image_pull (A : Ideal Y) : im (p A) = A := by
  unfold image pull
  rw [(opI).apply_symm_apply, Ideal.map_comap_of_surjective _ (oppositeQuotient_surjective U)]

theorem image_self : im U = ⊥ :=
  pull_injective hl hr U ((pull_image hl hr U U).trans
    ((sup_idem U).trans (pull_bot hl hr U).symm))

theorem image_sup (A B : Ideal R) : im (A ⊔ B) = im A ⊔ im B := by
  unfold image
  rw [(opI).map_sup, Ideal.map_sup]

private def orderIdealPreimage {A B : Type u} [SemilatticeSup A] [OrderBot A]
    [SemilatticeSup B] (f : A → B) (hf : Monotone f)
    (hs : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    (J : Order.Ideal B) (hb : f ⊥ ∈ J) : Order.Ideal A where
  carrier := f ⁻¹' J
  lower' := fun _ _ hab hb => J.lower (hf hab) hb
  nonempty' := ⟨⊥, hb⟩
  directed' := fun a ha b hb => ⟨a ⊔ b, by
    change f (a ⊔ b) ∈ J
    rw [hs]
    exact J.sup_mem ha hb, le_sup_left, le_sup_right⟩

/-- Finiteness of the maximal families avoiding the residual descends through
the opposite quotient. -/
theorem finite_avoiding_image {D : Ideal R} (hUD : U ≤ D)
    (hfin : Finite (AvoidingIdealFamily U D)) :
    Finite (AvoidingIdealFamily (⊥ : Ideal Y) (im D)) := by
  let f : AvoidingIdealFamily (⊥ : Ideal Y) (im D) → AvoidingIdealFamily U D := fun F => by
    have hUmem : im U ∈ F.val := by rw [image_self]; exact F.property.1
    have hb : im (⊥ : Ideal R) ∈ F.val := F.val.lower
      (image_mono hl hr U bot_le) hUmem
    let G := orderIdealPreimage im (image_mono hl hr U) (image_sup hl hr U) F.val hb
    refine ⟨G, ?_, F.property.2.1, ?_⟩
    · change im U ∈ F.val
      rw [image_self]
      exact F.property.1
    · intro L hL hGL
      have hU : p (⊥ : Ideal Y) ∈ L := by
        rw [pull_bot]
        exact hGL (show im U ∈ F.val by rw [image_self]; exact F.property.1)
      let L' := orderIdealPreimage p (pull_mono hl hr U) (pull_sup hl hr U) L hU
      have hLF : im D ∉ L' := by
        change p (im D) ∉ L
        rwa [pull_image, sup_eq_left.mpr hUD]
      have hFL : F.val ≤ L' := fun J hJ => by
        apply hGL
        change im (p J) ∈ F.val
        rwa [image_pull]
      have hLe := F.property.2.2 hLF hFL
      intro A hA
      change im A ∈ F.val
      apply hLe
      change p (im A) ∈ L
      rw [pull_image]
      exact L.sup_mem hA (by rwa [pull_bot] at hU)
  apply Finite.of_injective f
  intro F G he
  apply Subtype.ext
  ext J
  have hh := SetLike.ext_iff.mp (congrArg Subtype.val he) (p J)
  change im (p J) ∈ F.val ↔ im (p J) ∈ G.val at hh
  rwa [image_pull] at hh

private theorem opIdeal_mul (A B : Ideal R) : opI (A * B) = opI B * opI A := by
  ext x
  constructor
  · intro hx
    have h : x.unop ∈ A * B := hx
    refine Submodule.mul_induction_on (C := fun z => op z ∈ opI B * opI A) h ?_ ?_
    · intro a ha b hb
      exact Ideal.mul_mem_mul (show op b ∈ opI B from hb) (show op a ∈ opI A from ha)
    · intro a b ha hb
      rw [op_add]
      exact add_mem ha hb
  · intro h
    change x.unop ∈ A * B
    refine Submodule.mul_induction_on h ?_ ?_
    · intro b hb a ha
      exact Ideal.mul_mem_mul (show a.unop ∈ A from ha) (show b.unop ∈ B from hb)
    · intro a b ha hb
      rw [unop_add]
      exact add_mem ha hb

theorem image_mul (A B : Ideal R) : im (A * B) = im B * im A := by
  let _ := hr (opI B)
  unfold image
  rw [opIdeal_mul, map_ideal_mul_of_surjective _ (oppositeQuotient_surjective U)]

theorem image_idempotent {D : Ideal R} (hD : D = D * D ⊔ U) : im D * im D = im D := by
  have he := congrArg im hD
  rw [image_sup, image_mul, image_self, sup_bot_eq] at he
  exact he.symm

theorem image_normal {D : Ideal R}
    (hD : ∀ x : R, (Ideal.span {x} : Ideal R) * D = D * Ideal.span {x}) (A : Ideal Y) :
    im D * A = A * im D := by
  have h (B : Ideal R) : B * D = D * B := by
    refine le_antisymm (Ideal.mul_le.mpr ?_) (Ideal.mul_le.mpr ?_)
    · intro b hb d hd
      have he : b * d ∈ (Ideal.span {b} : Ideal R) * D :=
        Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hd
      rw [hD b] at he
      exact Ideal.mul_mono le_rfl ((Ideal.span_singleton_le_iff_mem _).mpr hb) he
    · intro d hd b hb
      have he : d * b ∈ D * (Ideal.span {b} : Ideal R) :=
        Ideal.mul_mem_mul hd (Ideal.mem_span_singleton_self _)
      rw [← hD b] at he
      exact Ideal.mul_mono ((Ideal.span_singleton_le_iff_mem _).mpr hb) le_rfl he
  have he := congrArg im (h (p A))
  simpa only [image_mul, image_pull] using he

theorem image_ann_symmetric {D : Ideal R}
    (hNormal : ∀ A : Ideal Y, im D * A = A * im D) (x : Y)
    (hx : ∀ y ∈ im D, x * y = 0) : ∀ y ∈ im D, y * x = 0 := by
  have hh : (Ideal.span {x} : Ideal Y) * im D ≤ ⊥ := by
    apply Ideal.mul_le.mpr
    intro z hz y hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [mul_assoc, hx y hy, mul_zero]
    exact zero_mem _
  intro y hy
  have he := Ideal.mul_mem_mul hy (Ideal.mem_span_singleton_self x)
  rw [hNormal] at he
  exact (Submodule.mem_bot Y).mp (hh he)

theorem pull_cl_image (hi : P_80.left R) (hU : IsClosedIdeal U) {D T : Ideal R}
    (hUD : U ≤ D) (hDT : D ≤ T) (hTcl : IsClosedIdeal T)
    (hmin : ∀ I : Ideal R, IsClosedIdeal I → D ≤ I → T ≤ I) :
    p ((ofOppositeQuotient hl hr U hi hU).cl (im D)) = T := by
  let C := ofOppositeQuotient hl hr U hi hU
  have hpD : p (im D) = D := (pull_image hl hr U D).trans (sup_eq_left.mpr hUD)
  have hpT : p (im T) = T := (pull_image hl hr U T).trans (sup_eq_left.mpr (hUD.trans hDT))
  have hTc : C.closed (im T) := by change IsClosedIdeal (p (im T)); rwa [hpT]
  refine le_antisymm ?_ (hmin _ (C.closed_cl _) ?_)
  · rw [← hpT]
    exact pull_mono hl hr U (C.cl_le (image_mono hl hr U hDT) hTc)
  · exact hpD.symm.le.trans (pull_mono hl hr U (C.le_cl (im D)))


theorem image_span (x : R) : im (Ideal.span {x}) = Ideal.span {op (q x)} :=
  pull_injective hl hr U ((pull_image hl hr U _).trans (pull_span hl hr U x).symm)

theorem opIdeal_commutator : opI (commutatorIdeal R) = commutatorIdeal Rᵐᵒᵖ := by
  refine le_antisymm ?_ ?_
  · apply (opI).le_symm_apply.mp
    apply Ideal.span_le.mpr
    rintro _ ⟨a, b, rfl⟩
    change op (a * b - b * a) ∈ commutatorIdeal Rᵐᵒᵖ
    rw [op_sub, op_mul, op_mul]
    exact sub_mul_comm_mem_commutatorIdeal _ _
  · apply Ideal.span_le.mpr
    rintro _ ⟨a, b, rfl⟩
    change (a * b - b * a).unop ∈ commutatorIdeal R
    rw [unop_sub, unop_mul, unop_mul]
    exact sub_mul_comm_mem_commutatorIdeal _ _

theorem image_commutator : im (commutatorIdeal R) = commutatorIdeal Y := by
  unfold image
  rw [opIdeal_commutator, map_commutatorIdeal_of_surjective _ (oppositeQuotient_surjective U)]

theorem image_le_commutator {D : Ideal R} (hD : D ≤ commutatorIdeal R) :
    im D ≤ commutatorIdeal Y :=
  (image_mono hl hr U hD).trans_eq (image_commutator hl hr U)

theorem oppositeQuotient_isLocalRing [IsLocalRing R] (hU : U ≠ ⊤) : IsLocalRing Y := by
  let _ := Ideal.Quotient.nontrivial_iff.mpr hU
  let _ := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  infer_instance

theorem pull_jacobson [IsLocalRing R] (hU : U ≠ ⊤) :
    p (Ring.jacobson Y) = Ring.jacobson R := by
  let _ := oppositeQuotient_isLocalRing U hU
  ext x
  rw [mem_pull, TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit, isUnit_op]
  exact ⟨fun h => TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr
    (fun hx => h (hx.map q)), fun hx => (Ideal.not_isUnit_quotient_mk_iff_of_mem_jacobson U hx).mpr hU⟩

theorem image_jacobson [IsLocalRing R] (hU : U ≠ ⊤) :
    im (Ring.jacobson R) = Ring.jacobson Y := by
  rw [← pull_jacobson hl hr U hU, image_pull]

theorem image_le_jacobson [IsLocalRing R] (hU : U ≠ ⊤)
    {D : Ideal R} (hD : D ≤ Ring.jacobson R) : im D ≤ Ring.jacobson Y :=
  (image_mono hl hr U hD).trans_eq (image_jacobson hl hr U hU)

include hl hr in
/-- In a local duo ring with nonzero socle, the radical is the right
annihilator of the socle. -/
theorem isClosedIdeal_jacobson [IsLocalRing R] (hSoc : Ring.socle R ≠ ⊥) :
    IsClosedIdeal (Ring.jacobson R) := by
  refine ⟨Ring.socle R, fun x => ⟨?_, ?_⟩⟩
  · intro hx s hs
    have hs' := (DuoSocle.op_mem_socle_iff hl hr s).mpr hs
    have hx' := TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hx
    exact congrArg unop (jacobson_mul_socle_eq_zero hx' hs')
  · intro hx
    apply TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr
    intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSoc
    exact hs0 (by rw [← mul_one s, ← hv, ← mul_assoc, hx s hs, zero_mul])

theorem closed_jacobson_oppositeQuotient [IsLocalRing R]
    (hi : P_80.left R) (hUc : IsClosedIdeal U) (hU : U ≠ ⊤)
    (hSoc : Ring.socle R ≠ ⊥) :
    (ofOppositeQuotient hl hr U hi hUc).closed (Ring.jacobson Y) := by
  change IsClosedIdeal (p (Ring.jacobson Y))
  rw [pull_jacobson hl hr U hU]
  exact isClosedIdeal_jacobson hl hr hSoc

include hl hr in
private theorem principal_mul_jacobson_le [IsLocalRing R] (x : R) :
    (Ideal.span {x} : Ideal R) * Ring.jacobson R ≤ Ring.jacobson R * Ideal.span {x} := by
  apply Ideal.mul_le.mpr
  intro a ha j hj
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  by_cases hx : x = 0
  · rw [hx, mul_zero, zero_mul]
    exact zero_mem _
  obtain ⟨b, hb⟩ := DuoDistributive.exists_mul_eq_of_duo hl x j
  have hbJ : b ∈ Ring.jacobson R := TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr (by
    intro hu
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    obtain ⟨t, ht⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hr v x
    have hz : x * (1 - t * j) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, ← ht, mul_assoc, ← hb, ← mul_assoc, hv, one_mul, sub_self]
    obtain ⟨w, hw⟩ := (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson
      ((Ring.jacobson R).mul_mem_left t hj)).exists_right_inv
    exact hx (by rw [← mul_one x, ← hw, ← mul_assoc, hz, zero_mul]))
  rw [mul_assoc, ← hb, ← mul_assoc]
  exact Ideal.mul_mem_mul ((Ring.jacobson R).mul_mem_left c hbJ) (Ideal.mem_span_singleton_self _)

include hl hr in
theorem principal_mul_jacobson [IsLocalRing R] (x : R) :
    (Ideal.span {x} : Ideal R) * Ring.jacobson R = Ring.jacobson R * Ideal.span {x} := by
  refine le_antisymm (principal_mul_jacobson_le hl hr x) ?_
  have hJ : opI (Ring.jacobson R) = Ring.jacobson Rᵐᵒᵖ := by
    ext a
    exact (TauCeti.Ring.mem_jacobson_mulOpposite_iff).symm
  have hs : opI (Ideal.span {x}) = Ideal.span {op x} := by
    refine le_antisymm ((opI).le_symm_apply.mp (Ideal.span_le.mpr ?_)) (Ideal.span_le.mpr ?_)
    · exact Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self (op x))
    · exact Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self x)
  apply (opI).le_iff_le.mp
  rw [opIdeal_mul, opIdeal_mul, hJ, hs]
  exact principal_mul_jacobson_le hr (RingProperty.right_op_of_left R hl) (op x)

theorem closed_span_mul_jacobson_oppositeQuotient [IsLocalRing R]
    (hi : P_80.left R) (hUc : IsClosedIdeal U) (hU : U ≠ ⊤)
    (hSoc : Ring.socle R ≠ ⊥) (y : Y) :
    (ofOppositeQuotient hl hr U hi hUc).closed (Ideal.span {y} * Ring.jacobson Y) := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y.unop
  have hy : op (q x) = y := congrArg op hx
  change IsClosedIdeal (p (Ideal.span {y} * Ring.jacobson Y))
  rw [← hy, ← image_span hl hr U x, ← image_jacobson hl hr U hU, ← image_mul,
    pull_image, ← principal_mul_jacobson hl hr]
  exact IsClosedIdeal.sup hi ((isClosedIdeal_jacobson hl hr hSoc).span_singleton_mul hr hi x) hUc


include hr in
theorem oppositeQuotient_leftDuo : P_84.left Y :=
  duo_of_surjective (q).op (oppositeQuotient_surjective U) hr

include hl in
theorem oppositeQuotient_rightDuo : P_84.right Y :=
  duo_right_of_surjective (q).op (oppositeQuotient_surjective U)
    (RingProperty.right_op_of_left R hl)

end DartLean.T102199.ResidualClosure
