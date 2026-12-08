module

public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_26.Def
public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.RingProperties.P_7.Def
public import Mathlib.CategoryTheory.Category.Init
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
public import TauCeti.RingTheory.Jacobson.MulOpposite

@[expose] public section

namespace DartLean

/-! # Semipotent extending rings lift idempotents

Choose a maximal left ideal whose image annihilates the complementary residue
idempotent and whose elements have internal idempotent right identities. Its
essential summand still has image in the annihilator, by semipotence. Any
remaining portion of the annihilator supplies a new orthogonal summand,
contradicting maximality. A square-zero conjugation gives the exact lift.
No published source for this argument was identified.
-/

universe u

variable {R : Type u} [Ring R]

private abbrev J : Ideal R := Ring.jacobson R

private def HasIdemIdentities (E : Ideal R) : Prop :=
  ∀ z ∈ E, ∃ d ∈ E, IsIdempotentElem d ∧ z * d = z

private theorem exists_left_idem (h : P_48 R) {x : R} (hx : x ∉ J) :
    ∃ r : R, IsIdempotentElem (r * x) ∧ r * x ≠ 0 := by
  obtain ⟨f, hf, hff, hf0⟩ := h (Ideal.span {x})
    (fun hle => hx (hle (Ideal.mem_span_singleton_self x)))
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hf
  exact ⟨r, hff, hf0⟩

private theorem exists_right_idem (h : P_48 R) {x : R} (hx : x ∉ J) :
    ∃ r : R, IsIdempotentElem (x * r) ∧ x * r ≠ 0 := by
  open MulOpposite in
  obtain ⟨r, hr, hr0⟩ := exists_left_idem (P_48.symmetric h)
    (x := op x) (fun h => hx (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp h))
  exact ⟨unop r, congrArg unop hr.eq, fun hz => hr0 (by simpa using congrArg op hz)⟩

private theorem exists_envelope (h : P_110.left R) (E : Ideal R) :
    ∃ e : R, IsIdempotentElem e ∧ IsEssentialIn E (Ideal.span {e}) := by
  by_cases hE : E = ⊥
  · subst E
    refine ⟨0, IsIdempotentElem.zero, ?_⟩
    rw [Ideal.span_singleton_zero]
    exact ⟨le_rfl, fun I hI hI0 => (hI0 (le_bot_iff.mp hI)).elim⟩
  obtain ⟨D, hD, hess⟩ := h E hE
  obtain ⟨e, he, rfl⟩ := (P7.isCompl_iff_eq_span D).mp hD
  exact ⟨e, he, hess⟩

private theorem envelope_mul_mem (h48 : P_48 R) {E : Ideal R}
    (hE : HasIdemIdentities E) {e t : R} (he : IsIdempotentElem e)
    (hess : IsEssentialIn E (Ideal.span {e})) (ht : ∀ z ∈ E, z * t ∈ J) :
    e * t ∈ J := by
  by_contra hn
  obtain ⟨r, hq, hq0⟩ := exists_right_idem h48 hn
  set q := e * t * r with hqr
  have heq : e * q = q := by rw [hqr, ← mul_assoc e (e * t) r, ← mul_assoc e e t, he.eq]
  let g := q * e
  have hg : IsIdempotentElem g := by
    change q * e * (q * e) = q * e
    rw [mul_assoc q e (q * e), ← mul_assoc e q e, heq, ← mul_assoc, hq.eq]
  have hg0 : g ≠ 0 := by
    intro hz
    have hh : g * q = q := by rw [show g = q * e from rfl, mul_assoc, heq, hq.eq]
    exact hq0 (by simpa [hz] using hh.symm)
  have hgE : Ideal.span {g} ≤ Ideal.span {e} := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr (by
      change q * e * e = q * e
      rw [mul_assoc, he.eq])
  have hgspan : Ideal.span {g} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hg0
  apply hess.2 _ hgE hgspan
  rw [eq_bot_iff]
  rintro z ⟨hzE, hzg⟩
  obtain ⟨d, hdE, _, hzd⟩ := hE z hzE
  have hde := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hess.le hdE)
  have hzg' := (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mp hzg
  have hdg : d * g ∈ J := by
    change d * ((e * t * r) * e) ∈ J
    have hh : d * ((e * t * r) * e) = ((d * e) * t) * r * e := by noncomm_ring
    rw [hh, hde]
    exact (Ring.jacobson R).mul_mem_right _ ((Ring.jacobson R).mul_mem_right _ (ht d hdE))
  have hzunit : z * (1 - d * g) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, hzd, hzg', sub_self]
  exact Ideal.mem_bot.mpr ((TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hdg).mul_left_eq_zero.mp hzunit)

private theorem sup_span_hasIdemIdentities {E : Ideal R} (hE : HasIdemIdentities E)
    {e g : R} (he : IsIdempotentElem e) (hg : IsIdempotentElem g)
    (hEg : E ≤ Ideal.span {e}) (heg : e * g = 0) (hge : g * e = 0) :
    HasIdemIdentities (E ⊔ Ideal.span {g}) := by
  intro z hz
  obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨d, hd, hdd, hyd⟩ := hE y hy
  have hde := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hEg hd)
  have hye := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hEg hy)
  have hwg := (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mp hw
  have hdg : d * g = 0 := by calc
    d * g = d * e * g := by rw [hde]
    _ = 0 := by rw [mul_assoc, heg, mul_zero]
  have hwd : w * (e * d) = 0 := by calc
    w * (e * d) = w * (g * e) * d := by rw [← mul_assoc w g e, hwg, mul_assoc]
    _ = 0 := by rw [hge, mul_zero, zero_mul]
  have hyg : y * g = 0 := calc
    y * g = y * e * g := by rw [hye]
    _ = 0 := by rw [mul_assoc, heg, mul_zero]
  have hed : IsIdempotentElem (e * d) := by
    change e * d * (e * d) = e * d
    rw [mul_assoc, ← mul_assoc d e d, hde, hdd.eq]
  have heg' : (e * d) * g = 0 := by rw [mul_assoc, hdg, mul_zero]
  have hge' : g * (e * d) = 0 := by rw [← mul_assoc, hge, zero_mul]
  refine ⟨e * d + g, Submodule.add_mem_sup (E.mul_mem_left e hd)
    (Ideal.mem_span_singleton_self g), ?_, ?_⟩
  · change (e * d + g) * (e * d + g) = e * d + g
    simp only [add_mul, mul_add, hed.eq, hg.eq, heg', hge', add_zero, zero_add]
  · simp only [add_mul, mul_add, ← mul_assoc y e d, hye, hyd, hyg, hwd, hwg, add_zero, zero_add]

/-- Every left annihilator in the Jacobson quotient is the image of an idempotent-generated
left ideal. -/
private theorem exists_lifted_annihilator (h48 : P_48 R) (h110 : P_110.left R)
    (B : Set (R ⧸ J)) :
    ∃ e : R, IsIdempotentElem e ∧
      leftAnnihilator B = Ideal.span {Ideal.Quotient.mk J e} := by
  let π := Ideal.Quotient.mk (J : Ideal R)
  let L := leftAnnihilator B
  let A := L.comap π
  let good : Set (Ideal R) := {E | E ≤ A ∧ HasIdemIdentities E}
  obtain ⟨E, hEbot, hEmax⟩ := zorn_le_nonempty₀ good (by
    intro ch hch hchain I hI
    have hmem : ∀ z ∈ sSup ch, ∃ K ∈ ch, z ∈ K :=
      fun z => (Submodule.mem_sSup_of_directed ⟨I, hI⟩ hchain.directedOn).mp
    refine ⟨sSup ch, ⟨sSup_le fun K hK => (hch hK).1, ?_⟩, fun K hK => le_sSup hK⟩
    intro z hz
    obtain ⟨K, hK, hzK⟩ := hmem z hz
    obtain ⟨d, hd, hdd, hzd⟩ := (hch hK).2 z hzK
    exact ⟨d, le_sSup hK hd, hdd, hzd⟩) ⊥ (by
      refine ⟨bot_le, fun z hz => ?_⟩
      rw [Ideal.mem_bot.mp hz]
      exact ⟨0, Ideal.zero_mem _, IsIdempotentElem.zero, by simp⟩)
  obtain ⟨hEA, hE⟩ := hEmax.prop
  obtain ⟨e, he, hess⟩ := exists_envelope h110 E
  have heL : π e ∈ L := by
    intro b hb
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    apply envelope_mul_mem h48 hE he hess
    intro z hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul]; exact hEA hz _ hb)
  refine ⟨e, he, le_antisymm ?_ (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact heL)⟩
  intro a ha
  by_contra han
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  change π a ∈ L at ha
  have hx : a * (1 - e) ∉ J := by
    intro hj
    have hh : π a * π e = π a := by
      have hh := Ideal.Quotient.eq_zero_iff_mem.mpr hj
      change π (a * (1 - e)) = 0 at hh
      rw [map_mul, map_sub, map_one, mul_sub, mul_one, sub_eq_zero] at hh
      exact hh.symm
    exact han ((TauCeti.mem_span_singleton_iff_mul_eq_self (he.map π)).mpr hh)
  obtain ⟨r, hf, hf0⟩ := exists_left_idem h48 hx
  set f := r * (a * (1 - e))
  have hfe : f * e = 0 := calc
    f * e = r * a * (e - e * e) := by dsimp [f]; noncomm_ring
    _ = 0 := by rw [he.eq, sub_self, mul_zero]
  have hfL : π f ∈ L := by
    have : π f = π r * (π a - π a * π e) := by
      dsimp [f]; rw [map_mul, mul_sub, mul_one, map_sub, map_mul]
    rw [this]
    exact L.mul_mem_left _ (L.sub_mem ha (L.mul_mem_left _ heL))
  let g := (1 - e) * f
  have hfg : f * g = f := by
    change f * ((1 - e) * f) = f
    rw [← mul_assoc, mul_sub, mul_one, hfe, sub_zero, hf.eq]
  have hg : IsIdempotentElem g := by
    change (1 - e) * f * g = (1 - e) * f
    rw [mul_assoc, hfg]
  have heg : e * g = 0 := by
    change e * ((1 - e) * f) = 0
    rw [← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul]
  have hge : g * e = 0 := by
    change (1 - e) * f * e = 0
    rw [mul_assoc, hfe, mul_zero]
  have hgA : g ∈ A := by
    change π ((1 - e) * f) ∈ L
    rw [map_mul]
    exact L.mul_mem_left _ hfL
  have hsup : E ⊔ Ideal.span {g} ∈ good :=
    ⟨sup_le hEA (by simpa [Ideal.span_le] using hgA),
      sup_span_hasIdemIdentities hE he hg hess.le heg hge⟩
  have hmax := hEmax.eq_of_le hsup le_sup_left
  have hgE : g ∈ E := hmax ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)
  have hge' := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hess.le hgE)
  exact hf0 (by rw [← hfg, ← hge', hge, mul_zero])

/-- Semipotence and left CS imply lifting of idempotents modulo the Jacobson radical. -/
@[dart_ring_theorem]
theorem T_101620 : P_48 R ∧ P_110.left R → P_26 R := by
  rintro ⟨h48, h110⟩ p hp
  let π := Ideal.Quotient.mk (J : Ideal R)
  obtain ⟨e, he, hspan⟩ := exists_lifted_annihilator h48 h110 {1 - p}
  have heb : (π e) * p = π e := by
    have hm : π e ∈ leftAnnihilator {1 - p} := hspan ▸ Ideal.mem_span_singleton_self _
    have hz := hm _ (Set.mem_singleton _)
    rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at hz
  have hbe : p * π e = p := by
    have hm : p ∈ leftAnnihilator {1 - p} := by
      intro b hb
      obtain rfl := Set.mem_singleton_iff.mp hb
      rw [mul_sub, mul_one, hp.eq, sub_self]
    rw [hspan] at hm
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self (he.map π)).mp hm
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective p
  let v := (1 - e) * a * e
  have hev : e * v = 0 := by
    change e * ((1 - e) * a * e) = 0
    calc
      _ = (e - e * e) * a * e := by noncomm_ring
      _ = _ := by rw [he.eq, sub_self, zero_mul, zero_mul]
  have hve : v * e = v := by
    change (1 - e) * a * e * e = (1 - e) * a * e
    rw [mul_assoc ((1 - e) * a) e e, he.eq]
  have hvv : v * v = 0 := calc
    v * v = (v * e) * v := by rw [hve]
    _ = 0 := by rw [mul_assoc, hev, mul_zero]
  have hunit : (1 - v) * (1 + v) = 1 := by
    calc
      _ = 1 - v * v := by noncomm_ring
      _ = 1 := by rw [hvv, sub_zero]
  have hv : π v = p - π e := by
    change π ((1 - e) * a * e) = _
    rw [map_mul, map_mul, map_sub, map_one, show π a = p from ha, sub_mul, one_mul, sub_mul, hbe, heb, (he.map π).eq]
  refine ⟨(1 + v) * e * (1 - v), ?_, ?_⟩
  · change (1 + v) * e * (1 - v) * ((1 + v) * e * (1 - v)) = _
    calc
      _ = (1 + v) * (e * ((1 - v) * (1 + v)) * e) * (1 - v) := by noncomm_ring
      _ = _ := by rw [hunit, mul_one, he.eq]
  · change π ((1 + v) * e * (1 - v)) = _
    have hconj : (1 + v) * e * (1 - v) = e + v := by
      rw [add_mul, one_mul, hve, add_mul, mul_sub e, mul_sub v, mul_one, mul_one,
        hev, hvv, sub_zero, sub_zero]
    rw [hconj, map_add, hv, add_sub_cancel]

/-- The right-handed form follows by passage to the opposite ring. -/
theorem T_101620_mirror : P_48 R ∧ P_110.right R → P_26 R := fun ⟨h48, h110⟩ =>
  (P_26.symmetric_iff R).mpr (T_101620 (R := Rᵐᵒᵖ) ⟨P_48.symmetric h48, h110⟩)

end DartLean
