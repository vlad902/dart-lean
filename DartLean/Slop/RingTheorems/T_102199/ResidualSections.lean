module

public import DartLean.Slop.Duo.IdealSectionRanks
public import DartLean.Slop.RingTheorems.T_102199.ResidualStructure
public import DartLean.Slop.Socle.DuoSocleMirror
public import TauCeti.RingTheory.LocalRing.Residue

@[expose] public section

/-! # Intermediate sections and rank capture in the hollow residual -/

/-! ## Intermediate sections of a hollow ideal

For a fixed hollow idempotent summand, each nonzero proper principal cut
determines a right ideal section. Comparable intermediate cuts give
isomorphic sections by left multiplication.
-/

namespace DartLean.T102199

open MulOpposite

universe u

variable {R : Type u} [Ring R]

namespace ResidualCut

variable {E : Ideal R}

private theorem cut_mul (hr : P_84.right R) (t x : R) :
    principalCut E (t * x) = principalCut (principalCut E x) t := by
  ext a
  rw [mem_principalCut hr, mem_principalCut hr]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨x * z, (mem_principalCut hr).mpr ⟨z, hz, rfl⟩, (mul_assoc _ _ _).symm⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (mem_principalCut hr).mp hb
    exact ⟨z, hz, mul_assoc _ _ _⟩

private theorem cut_eq_of_sub_mem_ann (hr : P_84.right R) {x y : R}
    (h : x - y ∈ leftAnnihilator (E : Set R)) :
    principalCut E x = principalCut E y := by
  ext a
  rw [mem_principalCut hr, mem_principalCut hr]
  have he (z : R) (hz : z ∈ E) : x * z = y * z := by
    have hh := h z hz
    rwa [sub_mul, sub_eq_zero] at hh
  exact ⟨fun ⟨z, hz, e⟩ => ⟨z, hz, (he z hz).symm.trans e⟩,
    fun ⟨z, hz, e⟩ => ⟨z, hz, (he z hz).trans e⟩⟩

private theorem cut_zero : principalCut E (0 : R) = ⊥ := by
  simp [principalCut]

private theorem cut_one : principalCut E (1 : R) = E := by
  simp [principalCut]

private theorem eq_zero_of_mem_own_cut (hr : P_84.right R) {a : R}
    (hEJ : E ≤ Ring.jacobson R) (ha : a ∈ principalCut E a) : a = 0 := by
  obtain ⟨z, hz, he⟩ := (mem_principalCut hr).mp ha
  have hh : a * (1 - z) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  exact (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson (hEJ hz)).mul_left_eq_zero.mp hh

/-- The numerators of intermediate sections consist of representatives whose cuts
are below the specified cut. -/
def upper (E : Ideal R) (A : Ideal R) : Ideal R where
  carrier := {x | ∀ z ∈ E, x * z ∈ A}
  zero_mem' := fun z _ => by rw [zero_mul]; exact A.zero_mem
  add_mem' hx hy z hz := by rw [add_mul]; exact A.add_mem (hx z hz) (hy z hz)
  smul_mem' r x hx z hz := by
    change (r * x) * z ∈ A
    rw [mul_assoc]
    exact A.mul_mem_left r (hx z hz)

theorem mem_upper_iff (hr : P_84.right R) {A : Ideal R} {x : R} :
    x ∈ upper E A ↔ principalCut E x ≤ A := by
  constructor
  · intro hx a ha
    obtain ⟨z, hz, rfl⟩ := (mem_principalCut hr).mp ha
    exact hx z hz
  · intro hx z hz
    exact hx ((mem_principalCut hr).mpr ⟨z, hz, rfl⟩)

private theorem cut_ne_of_mem_lower (hr : P_84.right R)
    (hEJ : E ≤ Ring.jacobson R) {x a : R} (hx : principalCut E x ≠ ⊥)
    (ha : a ∈ principalCut E x ⊔ leftAnnihilator (E : Set R)) :
    principalCut E a ≠ principalCut E x := by
  intro he
  obtain ⟨b, hb, w, hw, rfl⟩ := Submodule.mem_sup.mp ha
  have hh : principalCut E (b + w) = principalCut E b :=
    cut_eq_of_sub_mem_ann hr (by simpa only [add_sub_cancel_left] using hw)
  have hbx : principalCut E b = principalCut E x := hh.symm.trans he
  have hb₀ := eq_zero_of_mem_own_cut hr hEJ (hbx.symm ▸ hb)
  exact hx (hbx.symm.trans (hb₀ ▸ cut_zero))

variable (hl : P_84.left R) (hr : P_84.right R)

local notation "opI" => DuoSocle.opIdealOrderIso hl hr

/-- The right ideal section associated to an intermediate cut. -/
abbrev IntermediateSection (E : Ideal R) (A : Ideal R) :=
  IdealSection (opI (upper E A)) (opI (A ⊔ leftAnnihilator (E : Set R)))

variable (C : ResidualClosure R) (hEH : E ≤ commutatorIdeal R)
  (hEE : E * E = E) (hHollow : ∀ A B, A ⊔ B = E → A = E ∨ B = E)

include hl hr C hEH hEE hHollow in
theorem mem_lower_of_lt {x y : R} (h : principalCut E x < principalCut E y) :
    x ∈ principalCut E y ⊔ leftAnnihilator (E : Set R) :=
  mem_principalCut_sup_leftAnnihilator_of_lt C hl hr hEH hEE hHollow h

include hl hr C hEH hEE hHollow in
theorem cut_eq_of_not_mem_lower {x a : R} (ha : a ∈ upper E (principalCut E x))
    (h : a ∉ principalCut E x ⊔ leftAnnihilator (E : Set R)) :
    principalCut E a = principalCut E x := by
  exact eq_of_le_of_not_lt ((mem_upper_iff hr).mp ha)
    (fun hlt => h (mem_lower_of_lt hl hr C hEH hEE hHollow hlt))

variable (hEJ : E ≤ Ring.jacobson R)

include hl hr C hEH hEE hHollow hEJ in
private theorem factor_of_lt {x y : R} (hxy : principalCut E y < principalCut E x)
    (hx : principalCut E x < E) (hy : principalCut E y ≠ ⊥) :
    ∃ t : R, principalCut E (t * x) = principalCut E y ∧
      principalCut E y < principalCut E t := by
  obtain ⟨b, hb, w, hw, hbwy⟩ := Submodule.mem_sup.mp (mem_lower_of_lt hl hr C hEH hEE hHollow hxy)
  obtain ⟨z, hz, hxb⟩ := (mem_principalCut hr).mp hb
  obtain ⟨t, htx⟩ := (P_84_iff R).mp hl x z
  have he : principalCut E (t * x) = principalCut E y := by
    apply cut_eq_of_sub_mem_ann hr
    rw [← htx, hxb, ← hbwy, sub_add_cancel_left, neg_mem_iff]
    exact hw
  refine ⟨t, he, lt_of_le_of_ne ?_ ?_⟩
  · rw [← he, cut_mul hr]
    exact Ideal.mul_mono le_rfl (principalCut_le E x)
  · intro ht
    obtain ⟨a, ha, q, hq, haq⟩ := Submodule.mem_sup.mp
      (mem_lower_of_lt hl hr C hEH hEE hHollow (show principalCut E x < principalCut E (1 : R) by
        rw [cut_one]; exact hx))
    have htq : t * q ∈ leftAnnihilator (E : Set R) :=
      (leftAnnihilator (E : Set R)).mul_mem_left _ hq
    have het : principalCut E (t * a) = principalCut E (t * x) := cut_eq_of_sub_mem_ann hr (by
      rw [← haq, mul_add, sub_add_cancel_left, neg_mem_iff]
      exact htq)
    have haE : a ∈ E := by rwa [cut_one] at ha
    have hta : t * a ∈ principalCut E t := (mem_principalCut hr).mpr ⟨a, haE, rfl⟩
    have hzero := eq_zero_of_mem_own_cut hr hEJ ((het.trans (he.trans ht)).symm ▸ hta)
    exact hy (he.symm.trans (het.symm.trans (hzero ▸ cut_zero)))

include hr in
private theorem mul_mem_cut {t a x : R} (ha : a ∈ principalCut E x) :
    t * a ∈ principalCut E (t * x) := by
  rw [cut_mul hr]
  exact (mem_principalCut hr).mpr ⟨a, ha, rfl⟩

include hr in
private theorem mul_mem_lower {t a x : R}
    (ha : a ∈ principalCut E x ⊔ leftAnnihilator (E : Set R)) :
    t * a ∈ principalCut E (t * x) ⊔ leftAnnihilator (E : Set R) := by
  obtain ⟨b, hb, w, hw, rfl⟩ := Submodule.mem_sup.mp ha
  rw [mul_add]
  exact Submodule.add_mem_sup (mul_mem_cut hr hb)
    ((leftAnnihilator (E : Set R)).mul_mem_left _ hw)

include hl hr C hEH hEE hHollow hEJ in
private theorem section_equiv_of_lt {x y : R}
    (hxy : principalCut E y < principalCut E x)
    (hx : principalCut E x < E) (hy : principalCut E y ≠ ⊥) :
    Nonempty (IntermediateSection hl hr E (principalCut E x) ≃ₗ[Rᵐᵒᵖ]
      IntermediateSection hl hr E (principalCut E y)) := by
  obtain ⟨t, hty, hlt⟩ := factor_of_lt hl hr C hEH hEE hHollow hEJ hxy hx hy
  let A (z : R) := opI (upper E (principalCut E z))
  let B (z : R) := opI (principalCut E z ⊔ leftAnnihilator (E : Set R))
  let B' (z : R) : Submodule Rᵐᵒᵖ (A z) := Submodule.comap (A z).subtype (B z)
  let g : A x →ₗ[Rᵐᵒᵖ] A y :=
    LinearMap.codRestrict _ ((LinearMap.mulRight Rᵐᵒᵖ (op t)).comp (A x).subtype) (by
      intro a
      change ∀ z ∈ E, (t * a.val.unop) * z ∈ principalCut E y
      intro z hz
      rw [mul_assoc, ← hty]
      exact mul_mem_cut hr (a.property z hz))
  have hg : B' x ≤ Submodule.comap g (B' y) := by
    intro a ha
    change t * a.val.unop ∈ principalCut E y ⊔ leftAnnihilator (E : Set R)
    rw [← hty]
    exact mul_mem_lower hr ha
  let f := (B' x).mapQ (B' y) g hg
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := (B' x).mkQ_surjective q
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    by_contra ha
    have hc := cut_eq_of_not_mem_lower hl hr C hEH hEE hHollow a.property ha
    have ha' := (Submodule.Quotient.mk_eq_zero (B' y)).mp hq
    change t * a.val.unop ∈ principalCut E y ⊔ leftAnnihilator (E : Set R) at ha'
    apply cut_ne_of_mem_lower hr hEJ hy ha'
    rw [cut_mul hr, hc, ← cut_mul hr, hty]
  · intro q
    obtain ⟨a, rfl⟩ := (B' y).mkQ_surjective q
    by_cases ha : a ∈ B' y
    · exact ⟨0, (map_zero f).trans ((Submodule.Quotient.mk_eq_zero _).mpr ha).symm⟩
    have hc := cut_eq_of_not_mem_lower hl hr C hEH hEE hHollow a.property ha
    obtain ⟨b, hb, w, hw, hbw⟩ := Submodule.mem_sup.mp
      (mem_lower_of_lt hl hr C hEH hEE hHollow (show principalCut E a.val.unop < principalCut E t by
        rw [hc]; exact hlt))
    obtain ⟨c, hcE, htc⟩ := (mem_principalCut hr).mp hb
    have htca : principalCut E (t * c) = principalCut E a.val.unop :=
      cut_eq_of_sub_mem_ann hr (by rw [htc, ← hbw, sub_add_cancel_left, neg_mem_iff]; exact hw)
    have hcx : principalCut E c ≤ principalCut E x := by
      by_contra h
      have hxc := lt_of_le_of_ne ((principalCut_le_or hl hr hEH hEE hHollow x c).resolve_right h)
        (fun h' => h h'.ge)
      have hh := mul_mem_lower hr (t := t) (mem_lower_of_lt hl hr C hEH hEE hHollow hxc)
      rw [htca, hc] at hh
      exact cut_ne_of_mem_lower hr hEJ hy hh hty
    let a' : A x := ⟨op c, (mem_upper_iff hr).mpr hcx⟩
    refine ⟨(B' x).mkQ a', ?_⟩
    change Submodule.Quotient.mk (g a') = Submodule.Quotient.mk a
    apply (Submodule.Quotient.eq _).mpr
    change t * c - a.val.unop ∈ principalCut E y ⊔ leftAnnihilator (E : Set R)
    rw [htc, ← hbw, sub_add_cancel_left]
    exact Submodule.mem_sup_right (neg_mem hw)

include hl hr C hEH hEE hHollow hEJ in
/-- All nonzero proper cuts of one hollow summand have the same right ideal section. -/
theorem section_equiv {x y : R}
    (hx : principalCut E x < E) (hx₀ : principalCut E x ≠ ⊥)
    (hy : principalCut E y < E) (hy₀ : principalCut E y ≠ ⊥) :
    Nonempty (IntermediateSection hl hr E (principalCut E x) ≃ₗ[Rᵐᵒᵖ]
      IntermediateSection hl hr E (principalCut E y)) := by
  have ht := principalCut_le_or hl hr hEH hEE hHollow x y
  rcases ht with h | h
  · rcases eq_or_lt_of_le h with he | hlt
    · rw [he]
      exact ⟨LinearEquiv.refl _ _⟩
    · exact (section_equiv_of_lt hl hr C hEH hEE hHollow hEJ hlt hy hx₀).map LinearEquiv.symm
  · rcases eq_or_lt_of_le h with he | hlt
    · rw [he]
      exact ⟨LinearEquiv.refl _ _⟩
    · exact section_equiv_of_lt hl hr C hEH hEE hHollow hEJ hlt hx hy₀

/-- Irredundance bounds the full residual by a direction and its annihilator. -/
theorem le_summand_sup_ann {D : Ideal R} (G : HollowDecomposition D)
    (hl : P_84.left R) (hr : P_84.right R) (C : ResidualClosure R)
    (hDH : D ≤ commutatorIdeal R) (i : G.ι) :
    D ≤ G.ideal i ⊔ leftAnnihilator (G.ideal i : Set R) := by
  classical
  refine G.sup_eq.ge.trans (iSup_le fun j x hx => ?_)
  by_cases h : j = i
  · subst j
    exact Submodule.mem_sup_left hx
  · let E := G.ideal i
    have hc : principalCut E x < E := by
      refine lt_of_le_of_ne (principalCut_le E x) fun hxE => G.irredundant i ?_
      let _ := hl (G.ideal j)
      have hX : Ideal.span {x} ≤ G.ideal j := (Ideal.span_singleton_le_iff_mem _).mpr hx
      change E ≤ _
      rw [← hxE]
      exact (Ideal.mul_mono hX le_rfl).trans
        (Ideal.mul_le_left.trans (le_iSup (fun k : {k // k ≠ i} => G.ideal k.val) ⟨j, h⟩))
    have hh := mem_lower_of_lt hl hr C ((le_iSup G.ideal i).trans (G.sup_eq.le.trans hDH))
      (G.idem i) (G.hollow i) (show principalCut E x < principalCut E (1 : R) by
        rw [cut_one]; exact hc)
    rwa [cut_one] at hh

/-- The residual ideal kills the right section associated to an intermediate cut. -/
theorem intermediate_torsion {D : Ideal R} (G : HollowDecomposition D)
    (hl : P_84.left R) (hr : P_84.right R) (C : ResidualClosure R)
    (hDH : D ≤ commutatorIdeal R) (i : G.ι) (A : Ideal R) :
    Module.IsTorsionBySet Rᵐᵒᵖ (IntermediateSection hl hr (G.ideal i) A)
      (DuoSocle.opIdealOrderIso hl hr D : Set Rᵐᵒᵖ) := by
  intro q d
  let W := leftAnnihilator (G.ideal i : Set R)
  let N := DuoSocle.opIdealOrderIso hl hr (upper (G.ideal i) A)
  let K := Submodule.comap N.subtype (DuoSocle.opIdealOrderIso hl hr (A ⊔ W))
  obtain ⟨a, rfl⟩ := K.mkQ_surjective q
  change Submodule.Quotient.mk (d.val • a) = 0
  apply (Submodule.Quotient.mk_eq_zero K).mpr
  change a.val.unop * d.val.unop ∈ A ⊔ W
  obtain ⟨b, hb, w, hw, hbw⟩ := Submodule.mem_sup.mp
    (le_summand_sup_ann G hl hr C hDH i d.property)
  rw [← hbw, mul_add]
  exact Submodule.add_mem_sup (a.property b hb) (W.mul_mem_left _ hw)

end ResidualCut

end DartLean.T102199

/-! ## Capturing residual rank in finitely many intermediate sections -/

namespace DartLean.T102199

open MulOpposite _root_.Cardinal

universe u

/-- If the joint kernel and each of finitely many quotients have a common
infinite bound on section ranks, the whole module has that bound. -/
theorem sectionRank_le_of_finite_quotients {S M : Type u} [Ring S] [AddCommGroup M] [Module S M]
    [IsDivisionRing (S ⧸ Ring.jacobson S)] {ι : Type u}
    (F : Finset ι) (V : ι → Submodule S M) {β : Cardinal.{u}} (hβ : ℵ₀ ≤ β)
    (hquot : ∀ i ∈ F, ∀ κ, SectionRank S (M ⧸ V i) κ → κ ≤ β)
    (hker : ∀ κ, SectionRank S (↥(F.inf V)) κ → κ ≤ β)
    {κ : Cardinal.{u}} (hκ : SectionRank S M κ) : κ ≤ β := by
  classical
  have aux (P : Submodule S M)
      (hP : ∀ κ, SectionRank S (P ⊓ F.inf V : Submodule S M) κ → κ ≤ β)
      {κ : Cardinal.{u}} (hκ : SectionRank S P κ) : κ ≤ β := by
    clear hker
    induction F using Finset.induction_on generalizing P κ with
    | empty =>
      apply hP κ
      have e : P ⊓ (∅ : Finset ι).inf V = P := by rw [Finset.inf_empty, inf_top_eq]
      exact (congrArg (fun Q : Submodule S M => SectionRank S Q κ) e).mpr hκ
    | insert i F hi ih =>
      let U := (V i).comap P.subtype
      let W := P ⊓ V i
      let g : U →ₗ[S] W := LinearMap.codRestrict W (P.subtype.domRestrict U)
        fun x => ⟨x.val.property, x.property⟩
      have hg : Function.Injective g := fun x y hxy =>
        Subtype.ext (Subtype.ext (congrArg (fun z : W => (z : M)) hxy))
      let f := (V i).mkQ.comp P.subtype
      let f' := U.liftQ f (fun p hp => LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr hp))
      have hf' : Function.Injective f' := by
        rw [injective_iff_map_eq_zero]
        intro q hq
        obtain ⟨p, rfl⟩ := U.mkQ_surjective q
        exact (Submodule.Quotient.mk_eq_zero U).mpr ((Submodule.Quotient.mk_eq_zero (V i)).mp hq)
      obtain ⟨l, r, hl, hr, hsum⟩ := hκ.cut U
      have hl' : l ≤ β := by
        apply ih (fun j hj => hquot j (Finset.mem_insert_of_mem hj)) W ?_ (hl.of_injective g hg)
        intro κ h
        apply hP κ
        have e : P ⊓ (insert i F).inf V = W ⊓ F.inf V := by
          rw [Finset.inf_insert]; exact (inf_assoc _ _ _).symm
        exact (congrArg (fun Q : Submodule S M => SectionRank S Q κ) e).mpr h
      have hr' : r ≤ β := hquot i (Finset.mem_insert_self _ _) r (hr.of_injective f' hf')
      exact hsum ▸ add_le_of_le hβ hl' hr'
  apply aux ⊤ ?_ (hκ.of_injective Submodule.topEquiv.symm.toLinearMap Submodule.topEquiv.symm.injective)
  intro κ h
  exact hker κ ((congrArg (fun Q : Submodule S M => SectionRank S Q κ) (top_inf_eq _)).mp h)

namespace ResidualCut

variable {R : Type u} [Ring R]
variable {D : Ideal R} (G : HollowDecomposition D)
variable (hl : P_84.left R) (hr : P_84.right R) (C : ResidualClosure R)
variable (hDH : D ≤ commutatorIdeal R)

local notation "opI" => DuoSocle.opIdealOrderIso hl hr

include C hDH in
/-- After projecting away one directional annihilator, a nonzero semisimple
ideal section in the residual is a section of an intermediate cut. -/
theorem eq_or_section_of_intermediate (i : G.ι) {A B : Ideal R}
    (hAD : A ≤ D ⊔ leftAnnihilator (G.ideal i : Set R))
    (hWB : leftAnnihilator (G.ideal i : Set R) ≤ B) (hBA : B ≤ A)
    (hAB : A * G.ideal i ≤ B) :
    A = B ∨ ∃ x, principalCut (G.ideal i) x < G.ideal i ∧
      principalCut (G.ideal i) x ≠ ⊥ ∧
      IsModuleSection Rᵐᵒᵖ (IdealSection (opI A) (opI B))
        (IntermediateSection hl hr (G.ideal i) (principalCut (G.ideal i) x)) := by
  classical
  let E := G.ideal i
  let W := leftAnnihilator (E : Set R)
  have hEH : E ≤ commutatorIdeal R := (le_iSup G.ideal i).trans (G.sup_eq.le.trans hDH)
  have hcut (a : R) (ha : a ∈ A) : principalCut E a ≤ A * E :=
    Ideal.mul_mono ((Ideal.span_singleton_le_iff_mem A).mpr ha) le_rfl
  by_cases h0 : A * E = ⊥
  · left
    refine le_antisymm (fun a ha => hWB ?_) hBA
    intro e he
    exact Ideal.mem_bot.mp (h0 ▸ Ideal.mul_mem_mul ha he)
  by_cases htop : A * E = E
  · left
    have hh : D ⊔ W ≤ E ⊔ W := sup_le (le_summand_sup_ann G hl hr C hDH i) le_sup_right
    exact le_antisymm (hAD.trans (hh.trans (sup_le (htop ▸ hAB) hWB))) hBA
  by_cases hmax : ∃ a ∈ A, principalCut E a = A * E
  · obtain ⟨x, _, hx⟩ := hmax
    refine Or.inr ⟨x, ?_, hx ▸ h0, ?_⟩
    · rw [hx]
      exact lt_of_le_of_ne Ideal.mul_le_right htop
    · apply idealSection_isModuleSection
      · exact (opI).monotone (sup_le (hx.symm ▸ hAB) hWB)
      · exact (opI).monotone fun a ha =>
          (mem_upper_iff hr).mpr ((hcut a ha).trans hx.ge)
  · left
    refine le_antisymm (fun a ha => ?_) hBA
    have hlt : ∃ b ∈ A, principalCut E a < principalCut E b := by
      by_contra! h
      apply hmax
      refine ⟨a, ha, le_antisymm (hcut a ha) (Ideal.mul_le.mpr fun b hb c hc => ?_)⟩
      have hba : principalCut E b ≤ principalCut E a := by
        rcases principalCut_le_or hl hr hEH (G.idem i) (G.hollow i) b a with hba | hab
        · exact hba
        · exact (eq_of_le_of_not_lt hab (h b hb)).ge
      exact hba ((mem_principalCut hr).mpr ⟨c, hc, rfl⟩)
    obtain ⟨b, hb, hab⟩ := hlt
    exact (sup_le ((hcut b hb).trans hAB) hWB)
      (mem_lower_of_lt hl hr C hEH (G.idem i) (G.hollow i) hab)

private theorem eq_of_torsion_product_lt_jacobson [IsLocalRing R] (i : G.ι)
    (hDJ : D ≤ Ring.jacobson R) {A B : Ideal R}
    (hJ : Module.IsTorsionBySet Rᵐᵒᵖ (IdealSection (opI A) (opI B))
      (Ring.jacobson Rᵐᵒᵖ : Set Rᵐᵒᵖ)) :
    A * G.ideal i ≤ B := by
  refine Ideal.mul_le.mpr fun a ha b hb => ?_
  have hbJ : op b ∈ Ring.jacobson Rᵐᵒᵖ :=
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (hDJ ((le_iSup G.ideal i).trans G.sup_eq.le hb))
  let a' : opI A := ⟨op a, ha⟩
  let b' : Ring.jacobson Rᵐᵒᵖ := ⟨op b, hbJ⟩
  have he := hJ (x := Submodule.Quotient.mk a') (a := b')
  exact (Submodule.Quotient.mk_eq_zero (Submodule.comap (opI A).subtype (opI B))).mp he

include C hDH in
/-- The ranks projected onto a direction are zero or occur in an
intermediate section. -/
theorem rank_zero_or_occurs_in_intermediate [IsLocalRing R] (i : G.ι)
    (hDJ : D ≤ Ring.jacobson R) {κ : Cardinal.{u}}
    (hκ : SectionRank Rᵐᵒᵖ (IdealSection
      (opI (D ⊔ leftAnnihilator (G.ideal i : Set R))) (opI (leftAnnihilator (G.ideal i : Set R)))) κ) :
    κ = 0 ∨ ∃ x, principalCut (G.ideal i) x < G.ideal i ∧
      principalCut (G.ideal i) x ≠ ⊥ ∧
      SectionRank Rᵐᵒᵖ (IntermediateSection hl hr (G.ideal i) (principalCut (G.ideal i) x)) κ := by
  let W := leftAnnihilator (G.ideal i : Set R)
  obtain ⟨A₀, B₀, hJ, hκ'⟩ := hκ
  let _ := hJ.module
  let _ : IsScalarTower Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) (A₀ ⧸ B₀) := hJ.isScalarTower
  obtain ⟨A', B', hWB', hBA', hAD', ⟨e⟩⟩ :=
    exists_idealSection_equiv ((opI).monotone (le_sup_right : W ≤ D ⊔ W))
    (show IsModuleSection Rᵐᵒᵖ (A₀ ⧸ B₀) (IdealSection (opI (D ⊔ W)) (opI W)) from
      ⟨A₀, B₀, ⟨LinearEquiv.refl _ _⟩⟩)
  obtain ⟨A, rfl⟩ := (opI).surjective A'
  obtain ⟨B, rfl⟩ := (opI).surjective B'
  have hWB : W ≤ B := (opI).le_iff_le.mp hWB'
  have hBA : B ≤ A := (opI).le_iff_le.mp hBA'
  have hAD : A ≤ D ⊔ W := (opI).le_iff_le.mp hAD'
  let e' := e
  have hJ' : Module.IsTorsionBySet Rᵐᵒᵖ (IdealSection (opI A) (opI B))
      (Ring.jacobson Rᵐᵒᵖ : Set Rᵐᵒᵖ) := by
    intro x r
    apply e'.injective
    rw [map_smul, map_zero]
    exact hJ (x := e' x) (a := r)
  rcases eq_or_section_of_intermediate G hl hr C hDH i hAD hWB hBA
      (eq_of_torsion_product_lt_jacobson G hl hr i hDJ hJ') with he | ⟨x, hx, hx₀, hsec⟩
  · let _ : Subsingleton (IdealSection (opI A) (opI B)) := by
      have htop : Submodule.comap (opI A).subtype (opI B) = ⊤ := by
        rw [← he]
        exact le_antisymm le_top fun a _ => a.property
      rw [show IdealSection (opI A) (opI B) =
        ((opI A) ⧸ Submodule.comap (opI A).subtype (opI B)) from rfl, htop]
      infer_instance
    let _ := TauCeti.IsLocalRing.instDivisionRingQuotientJacobson Rᵐᵒᵖ
    let _ := e'.symm.injective.subsingleton
    exact Or.inl (hκ'.symm.trans (Module.rank_zero_iff_of_free.mpr inferInstance))
  · refine Or.inr ⟨x, hx, hx₀, ?_⟩
    obtain ⟨A₂, B₂, ⟨e₂⟩⟩ := hsec
    rw [← hκ']
    exact sectionRank_of_isModuleSection ⟨A₂, B₂, ⟨e'.symm.trans e₂⟩⟩

include C hDH in
/-- A common infinite bound on the residue ranks of the directional sections,
the annihilator, and the quotient bounds all ranks in the residual ring. -/
theorem rank_bound_of_intermediate [IsLocalRing R] (hDJ : D ≤ Ring.jacobson R)
    {β : Cardinal.{u}} (hβ : ℵ₀ ≤ β)
    (hquot : ∀ κ, SectionRank Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ opI D) κ → κ ≤ β)
    (hann : ∀ κ, SectionRank Rᵐᵒᵖ (opI (leftAnnihilator (D : Set R))) κ → κ ≤ β)
    (hcuts : ∀ i x, principalCut (G.ideal i) x < G.ideal i →
      principalCut (G.ideal i) x ≠ ⊥ → ∀ κ,
      SectionRank Rᵐᵒᵖ (IntermediateSection hl hr (G.ideal i) (principalCut (G.ideal i) x)) κ →
      κ ≤ β)
    {κ : Cardinal.{u}} (hκ : SectionRank Rᵐᵒᵖ Rᵐᵒᵖ κ) : κ ≤ β := by
  classical
  let _ := G.finite
  let _ := Fintype.ofFinite G.ι
  let _ := TauCeti.IsLocalRing.instDivisionRingQuotientJacobson Rᵐᵒᵖ
  let _ : IsDivisionRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    ⟨inferInstance, fun _ => isUnit_iff_ne_zero.mpr⟩
  let P := opI D
  let W (i : G.ι) := opI (leftAnnihilator (G.ideal i : Set R))
  let V (i : G.ι) : Submodule Rᵐᵒᵖ P := Submodule.comap P.subtype (W i)
  have hF (i : G.ι) (κ : Cardinal.{u}) (h : SectionRank Rᵐᵒᵖ (P ⧸ V i) κ) : κ ≤ β := by
    have hden : Submodule.comap P.subtype P ⊓ Submodule.comap P.subtype (W i) = V i := by
      rw [Submodule.comap_subtype_self, top_inf_eq]
    let e := (Submodule.quotEquivOfEq _ _ hden.symm).trans
      (LinearMap.quotientInfEquivSupQuotient P (W i))
    have h' := h.of_injective e.toLinearMap e.injective
    change SectionRank Rᵐᵒᵖ (IdealSection (P ⊔ W i) (W i)) κ at h'
    have hsup : P ⊔ W i = opI (D ⊔ leftAnnihilator (G.ideal i : Set R)) :=
      ((opI).map_sup _ _).symm
    rw [hsup] at h'
    rcases rank_zero_or_occurs_in_intermediate G hl hr C hDH i hDJ h' with hz | ⟨x, hx, hx₀, hrank⟩
    · exact hz ▸ zero_le
    · exact hcuts i x hx hx₀ κ hrank
  have hK (κ : Cardinal.{u}) (h : SectionRank Rᵐᵒᵖ (↥((Finset.univ : Finset G.ι).inf V)) κ) :
      κ ≤ β := by
    let j : ↥((Finset.univ : Finset G.ι).inf V) →ₗ[Rᵐᵒᵖ] opI (leftAnnihilator (D : Set R)) :=
      LinearMap.codRestrict _ (P.subtype.domRestrict _) (by
        intro x
        change x.val.val.unop ∈ leftAnnihilator (D : Set R)
        have hI (i : G.ι) : x.val.val.unop ∈ leftAnnihilator (G.ideal i : Set R) :=
          (Finset.inf_le (Finset.mem_univ i) : (Finset.univ : Finset G.ι).inf V ≤ V i) x.property
        have hle : D ≤ leftMulPreimage hl (⊥ : Ideal R) x.val.val.unop := G.sup_eq.ge.trans
          (iSup_le fun i a ha => (Ideal.mem_bot).mpr (hI i a ha))
        exact fun a ha => Ideal.mem_bot.mp (hle ha))
    exact hann κ (h.of_injective j (fun x y hxy =>
      Subtype.ext (Subtype.ext (congrArg (fun z : opI (leftAnnihilator (D : Set R)) => z.val) hxy))))
  obtain ⟨l, r, hl', hr', hsum⟩ := hκ.cut P
  exact hsum ▸ add_le_of_le hβ
    (sectionRank_le_of_finite_quotients Finset.univ V hβ (fun i _ => hF i) hK hl')
    (hquot r hr')

end ResidualCut

end DartLean.T102199
