module

public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingProperties.P_32.Meta
public import DartLean.Slop.RingProperties.P_77.Meta
public import DartLean.Slop.RingProperties.P_170.Meta
public import DartLean.Slop.RingTheorems.T_71
public import DartLean.Slop.RingTheorems.T_75
public import DartLean.Slop.RingTheorems.T_180
public import DartLean.Slop.RingTheorems.T_100430
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.TauCetiBridge.Semiperfect
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-! # Opposite seriality and the Ikeda–Nakayama property

On a left serial, left linearly compact, semicommutative ring, right seriality is
equivalent to the right Ikeda–Nakayama property. In the opposite ring the serial
summands are central factors. Within each factor the Ikeda–Nakayama identity makes
a colon left ideal have zero right annihilator. Its elements give comparisons of
principal left ideals modulo nonzero right annihilators. Linear compactness turns
compatible approximations into an exact comparison.

The converse uses `T_100430`. No published source for the
forward implication is known.
-/

namespace DartLean

open MulOpposite

universe u

namespace SerialOppositeIN

variable {R : Type u} [Ring R]

/-- The right annihilator of an element, viewed as an ideal of the opposite ring. -/
private abbrev ann (a : R) : Ideal Rᵐᵒᵖ := leftAnnihilator {op a}

private theorem mem_ann {a x : R} : op x ∈ ann a ↔ a * x = 0 :=
  mem_leftAnnihilator_singleton.trans (by
    constructor
    · exact fun h => congrArg unop h
    · exact fun h => unop_injective h)

private theorem chain_of_principal
    (h : ∀ a b : R, (∃ t, a = t * b) ∨ (∃ t, b = t * a)) : P_76.left R := by
  intro I J
  by_cases hIJ : I ≤ J
  · exact Or.inl hIJ
  · obtain ⟨a, haI, haJ⟩ := IsConcreteLE.not_le_iff_exists.mp hIJ
    right
    intro b hbJ
    rcases h a b with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact (haJ (ht ▸ J.mul_mem_left t hbJ)).elim
    · exact ht ▸ I.mul_mem_left t haI

/-- A colon ideal obtained from a pair of principal left ideals detects each nonzero element. -/
private theorem exists_colon_mul_ne_zero
    (hchain : P_76.right R) (hIN : P_106.left R) {a b : R}
    (hb : b ≠ 0) (hab : ann a ≤ ann b) (x : R) (hx : x ≠ 0) :
    ∃ c d : R, c * b = d * a ∧ c * x ≠ 0 := by
  classical
  let A := Ideal.span ({a} : Set R)
  let B := Ideal.span ({b} : Set R)
  let C : Ideal R := Submodule.comap (LinearMap.mulRight R b) A
  by_contra! h
  have hCx : ∀ c ∈ C, c * x = 0 := by
    intro c hc
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (show c * b ∈ A from hc)
    exact h c d hd.symm
  have hdisjoint : Disjoint (leftAnnihilator (MulOpposite.op '' (C : Set R))) (Ideal.span {op b}) := by
    apply disjoint_iff_inf_le.mpr
    rintro y ⟨hy, hyb⟩
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hyb
    have hys : b * s.unop = y.unop := congrArg unop hs
    have hyC : ∀ c ∈ C, c * y.unop = 0 := by
      intro c hc
      exact congrArg unop (hy (op c) ⟨c, hc, rfl⟩)
    have hann : ∀ z ∈ A ⊓ B, z * s.unop = 0 := by
      intro z hz
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hz.2
      have hcC : c ∈ C := show c * b ∈ A from hc ▸ hz.1
      rw [← hc, mul_assoc, hys, hyC c hcC]
    obtain ⟨v, w, hv, hw, hsw⟩ := (hIN A B s.unop).mp hann
    have hva : a * v = 0 := hv a (Ideal.mem_span_singleton_self a)
    have hwb : b * w = 0 := hw b (Ideal.mem_span_singleton_self b)
    have hvb : b * v = 0 := mem_ann.mp (hab (mem_ann.mpr hva))
    apply (Submodule.mem_bot _).mpr
    apply unop_injective
    rw [← hys, hsw, mul_add, hvb, hwb, add_zero]
    rfl
  have hbot : leftAnnihilator (MulOpposite.op '' (C : Set R)) = ⊥ := by
    rcases hchain (leftAnnihilator (MulOpposite.op '' (C : Set R))) (Ideal.span {op b}) with h₁ | h₂
    · exact le_bot_iff.mp ((disjoint_iff_inf_le.mp hdisjoint).trans' (le_inf le_rfl h₁))
    · have : op b ∈ (⊥ : Ideal Rᵐᵒᵖ) :=
        (disjoint_iff_inf_le.mp hdisjoint) ⟨h₂ (Ideal.mem_span_singleton_self _),
          Ideal.mem_span_singleton_self _⟩
      exact (hb (congrArg unop ((Submodule.mem_bot _).mp this))).elim
  have hmem : op x ∈ leftAnnihilator (MulOpposite.op '' (C : Set R)) := by
    rintro _ ⟨c, hc, rfl⟩
    exact unop_injective (hCx c hc)
  rw [hbot] at hmem
  exact hx (congrArg unop ((Submodule.mem_bot _).mp hmem))

/-- One can solve a multiplier equation from approximations modulo annihilator cuts
when those cuts have zero intersection. -/
private theorem exact_of_approx
    (hchain : P_76.right R) (hLC : P_170.right R) (hsemi : P_32 R)
    (hsep : ∀ x : R, x ≠ 0 → ∃ c : R, ann c ≠ ⊥ ∧ c * x ≠ 0)
    {a b : R}
    (happrox : ∀ c : R, ann c ≠ ⊥ → ∃ t : R, c * (b - t * a) = 0) :
    ∃ t : R, b = t * a := by
  classical
  let ι := {c : R // ann c ≠ ⊥}
  let J : ι → Ideal Rᵐᵒᵖ := fun c =>
    { carrier := {z | c.val * (z.unop * a) = 0}
      zero_mem' := by simp
      add_mem' := fun {z w} hz hw => by
        change c.val * (z.unop * a) = 0 at hz
        change c.val * (w.unop * a) = 0 at hw
        change c.val * ((z.unop + w.unop) * a) = 0
        rw [add_mul, mul_add, hz, hw, add_zero]
      smul_mem' := fun z w hw => by
        change c.val * (w.unop * a) = 0 at hw
        change c.val * (w.unop * z.unop * a) = 0
        rw [← mul_assoc c.val, ← mul_assoc c.val]
        exact hsemi (c.val * w.unop) a (by rwa [mul_assoc]) z.unop }
  choose t ht using fun c : ι => happrox c.val c.property
  have hmem (x : Rᵐᵒᵖ) (c : ι) :
      x - op (t c) ∈ J c ↔ c.val * (b - x.unop * a) = 0 := by
    have hc : c.val * b = c.val * (t c * a) := by
      simpa only [mul_sub, sub_eq_zero] using ht c
    change c.val * ((x.unop - t c) * a) = 0 ↔ _
    rw [sub_mul, mul_sub, mul_sub, hc, sub_eq_zero, sub_eq_zero, eq_comm]
  have hfin : ∀ s : Finset ι, ∃ x : Rᵐᵒᵖ, ∀ c ∈ s, x - op (t c) ∈ J c := by
    intro s
    by_cases hs : s.Nonempty
    · obtain ⟨c, _, hc⟩ := s.exists_minimalFor (fun c : ι => ann c.val) hs
      refine ⟨op (t c), fun j hj => ?_⟩
      have hle : ann c.val ≤ ann j.val :=
        (hchain (ann c.val) (ann j.val)).elim id (hc hj)
      exact (hmem _ _).mpr (mem_ann.mp (hle (mem_ann.mpr (ht c))))
    · exact ⟨0, fun j hj => (hs ⟨j, hj⟩).elim⟩
  obtain ⟨x, hx⟩ := hLC ι J (fun c => op (t c)) hfin
  refine ⟨x.unop, sub_eq_zero.mp ?_⟩
  by_contra hn
  obtain ⟨c, hc, hne⟩ := hsep _ hn
  exact hne ((hmem x ⟨c, hc⟩).mp (hx ⟨c, hc⟩))

/-- The local comparison in the orientation with linearly ordered right ideals. -/
theorem leftChain_of_rightChain
    (hchain : P_76.right R) (hIN : P_106.left R) (hLC : P_170.right R) (hsemi : P_32 R) :
    P_76.left R := by
  classical
  apply chain_of_principal
  suffices compare : ∀ a b : R, b ≠ 0 → ann a ≤ ann b →
      (∃ t, a = t * b) ∨ (∃ t, b = t * a) by
    intro a b
    by_cases ha : a = 0
    · exact Or.inl ⟨0, by simp [ha]⟩
    by_cases hb : b = 0
    · exact Or.inr ⟨0, by simp [hb]⟩
    rcases hchain (ann a) (ann b) with hab | hba
    · exact compare a b hb hab
    · exact (compare b a ha hba).symm
  intro a b hb hab
  have hcompare (x : R) (hx : x ≠ 0) :
      (∃ c t, c * x ≠ 0 ∧ c * (a - t * b) = 0) ∨
        (∃ c t, c * x ≠ 0 ∧ c * (b - t * a) = 0) := by
    obtain ⟨c, d, hcd, hcx⟩ := exists_colon_mul_ne_zero hchain hIN hb hab x hx
    rcases hchain (Ideal.span {op c}) (Ideal.span {op d}) with h | h
    · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
      have hdt : d * t.unop = c := congrArg unop ht
      refine Or.inl ⟨d, t.unop, fun hz => hcx (hdt ▸ hsemi _ _ hz _), ?_⟩
      rw [mul_sub, ← mul_assoc, hdt, hcd, sub_self]
    · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
      have hct : c * t.unop = d := congrArg unop ht
      exact Or.inr ⟨c, t.unop, hcx, by rw [mul_sub, ← mul_assoc, hct, hcd, sub_self]⟩
  by_cases hsep : ∀ x : R, x ≠ 0 → ∃ c : R, ann c ≠ ⊥ ∧ c * x ≠ 0
  · by_contra! h
    obtain ⟨p, hp, hap⟩ : ∃ p : R, ann p ≠ ⊥ ∧ ∀ t : R, p * (a - t * b) ≠ 0 := by
      by_contra! hn
      obtain ⟨t, ht⟩ := exact_of_approx hchain hLC hsemi hsep hn
      exact h.1 t ht
    obtain ⟨q, hq, hbq⟩ : ∃ q : R, ann q ≠ ⊥ ∧ ∀ t : R, q * (b - t * a) ≠ 0 := by
      by_contra! hn
      obtain ⟨t, ht⟩ := exact_of_approx hchain hLC hsemi hsep hn
      exact h.2 t ht
    have hne : ann p ⊓ ann q ≠ ⊥ := by
      rcases hchain (ann p) (ann q) with h | h
      · rwa [inf_eq_left.mpr h]
      · rwa [inf_eq_right.mpr h]
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
    have hx' : x.unop ≠ 0 := fun hz => hx0 (unop_injective hz)
    rcases hcompare x.unop hx' with ⟨c, t, hcx, heq⟩ | ⟨c, t, hcx, heq⟩
    · have hle := (hchain (ann c) (ann p)).resolve_right
        (fun hle => hcx (mem_ann.mp (hle hx.1)))
      exact hap t (mem_ann.mp (hle (mem_ann.mpr heq)))
    · have hle := (hchain (ann c) (ann q)).resolve_right
        (fun hle => hcx (mem_ann.mp (hle hx.2)))
      exact hbq t (mem_ann.mp (hle (mem_ann.mpr heq)))
  · push Not at hsep
    obtain ⟨x, hx, hxann⟩ := hsep
    have hcancel (c y : R) (hcx : c * x ≠ 0) (hcy : c * y = 0) : y = 0 := by
      have hc : ann c = ⊥ := by by_contra hn; exact hcx (hxann c hn)
      have hmem := mem_ann.mpr hcy
      rw [hc] at hmem
      exact op_injective ((Submodule.mem_bot _).mp hmem)
    rcases hcompare x hx with ⟨c, t, hcx, heq⟩ | ⟨c, t, hcx, heq⟩
    · exact Or.inl ⟨t, sub_eq_zero.mp (hcancel c _ hcx heq)⟩
    · exact Or.inr ⟨t, sub_eq_zero.mp (hcancel c _ hcx heq)⟩

/-- Each factor of a product inherits the left Ikeda–Nakayama property. -/
private theorem IN_factor {ι : Type*} {S : ι → Type u} [∀ i, Ring (S i)]
    (h : P_106.left (∀ i, S i)) (i : ι) : P_106.left (S i) := by
  classical
  intro B C a
  let B' := Ideal.comap (Pi.evalRingHom S i) B
  let C' := Ideal.comap (Pi.evalRingHom S i) C
  constructor
  · intro ha
    have ha' : ∀ x ∈ B' ⊓ C', x * Pi.single i a = 0 := by
      intro x hx
      funext j
      by_cases hji : j = i
      · subst j
        simpa using ha (x i) (show x i ∈ B ⊓ C from hx)
      · simp [hji]
    obtain ⟨b, c, hb, hc, heq⟩ := (h B' C' (Pi.single i a)).mp ha'
    refine ⟨b i, c i, ?_, ?_, ?_⟩
    · intro x hx
      have hmem : Pi.single i x ∈ B' := by simpa [B', Ideal.mem_comap] using hx
      simpa using congrFun (hb _ hmem) i
    · intro x hx
      have hmem : Pi.single i x ∈ C' := by simpa [C', Ideal.mem_comap] using hx
      simpa using congrFun (hc _ hmem) i
    · simpa using congrFun heq i
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [mul_add, hb _ hx.1, hc _ hx.2, add_zero]

/-- In the opposite orientation, apply the local result to the central serial factors. -/
theorem leftSerial_of_rightSerial (hserial : P_77.right R) (hIN : P_106.left R)
    (hLC : P_170.right R) (hsemi : P_32 R) : P_77.left R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have hle : ∀ I J : Ideal R, I ≤ J :=
      fun _ J x _ => (Subsingleton.elim x 0).symm ▸ J.zero_mem
    exact ⟨ULift.{u} Unit, fun _ => ⊤, fun _ => disjoint_iff_inf_le.mpr (hle _ _),
      le_antisymm le_top (hle _ _), fun _ I J _ _ => Or.inl (hle I J)⟩
  obtain ⟨n, e, he, hlocal⟩ :=
    DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 (T_75 (Or.inr hserial))
  have hcent : ∀ i, IsMulCentral (e i) := fun i =>
    Semigroup.mem_center_iff.mpr fun z => (T_180 hsemi (e i) (he.idem i) z).symm
  have : Nonempty (Fin n) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have hs := he.complete
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hs
    exact zero_ne_one hs
  let equiv := he.ringEquivOfIsMulCentral hcent
  refine PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_77
    (fun i => (he.idem i).Corner) equiv fun i => ?_
  let ei := he.idem i
  obtain ⟨_, hl⟩ := isLocalIdempotent_iff.mp (hlocal i)
  let : IsLocalRing ei.Corner := hl
  have hlocop : P_23 ei.Cornerᵐᵒᵖ := inferInstanceAs (IsLocalRing ei.Cornerᵐᵒᵖ)
  have hserialop : P_77.left ei.Cornerᵐᵒᵖ :=
    P_77.well_defined (RingRelationMeta.cornerOp ei).symm
      (MP_7_P_77 (RingRelationMeta.idemOp ei) hserial)
  have hchainop : P_76.right ei.Corner := (T_71 (R := ei.Cornerᵐᵒᵖ)).mpr ⟨hlocop, hserialop⟩
  have hLCcorner : P_170.right ei.Corner :=
    P_170.well_defined (RingRelationMeta.cornerOp ei).symm
      (MP_7_P_170 (RingRelationMeta.idemOp ei) hLC)
  have hINcorner : P_106.left ei.Corner := IN_factor (P_106.well_defined equiv hIN) i
  exact ((T_71 (R := ei.Corner)).mp
    (leftChain_of_rightChain hchainop hINcorner hLCcorner (MP_7_P_32 ei hsemi))).2

end SerialOppositeIN

variable {R : Type u} [Ring R]

/-- Right seriality is equivalent to right Ikeda–Nakayama under the three fixed hypotheses. -/
@[dart_ring_theorem]
theorem T_101442 :
    (P_77.left R ∧ P_170.left R ∧ P_32 R) ∧ P_106.right R ↔
    (P_77.left R ∧ P_170.left R ∧ P_32 R) ∧ P_77.right R := by
  refine and_congr_right_iff.mpr fun ⟨hS, hLC, hsemi⟩ => ⟨?_, ?_⟩
  · intro hIN
    exact SerialOppositeIN.leftSerial_of_rightSerial
      ((RingProperty.left_iff_right_op R).mp hS) hIN
      ((RingProperty.left_iff_right_op R).mp hLC) (P_32.symmetric hsemi)
  · exact fun h => T_100430 ⟨h, T_180 hsemi⟩

/-- The mirror equivalence for left seriality and left Ikeda–Nakayama. -/
theorem T_101442_right :
    (P_77.right R ∧ P_170.right R ∧ P_32 R) ∧ P_106.left R ↔
    (P_77.right R ∧ P_170.right R ∧ P_32 R) ∧ P_77.left R := by
  refine and_congr_right_iff.mpr fun ⟨hS, hLC, hsemi⟩ => ⟨?_, ?_⟩
  · exact fun hIN => SerialOppositeIN.leftSerial_of_rightSerial hS hIN hLC hsemi
  · intro h
    exact (RingProperty.left_iff_right_op R).mpr
      (T_100430 (R := Rᵐᵒᵖ) ⟨(RingProperty.left_iff_right_op R).mp h, T_180 (P_32.symmetric hsemi)⟩)

end DartLean
