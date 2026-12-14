module

public import DartLean.Slop.Distributive.DistributiveUniformDimHelpers
public import DartLean.Slop.RingTheorems.T_102199.SeparatedQuotient

@[expose] public section

/-! # Annihilator transport to the actual commutator powers -/

/-! ## Annihilator transport for the commutator filtration -/

namespace DartLean.T102199

universe u

variable {R : Type u} [Ring R]

namespace AnnihilatorTransport

variable (hl : P_84.left R)

local notation:max "r(" I ")" => @rightAnnihilatorIdeal R _ I (hl I)
local notation:max "Φ(" I ")" => doubleRightAnnihilator hl I
local notation "H" => commutatorIdeal R

theorem mem_leftAnn_span {x z : R} (hr : P_84.right R) :
    z ∈ leftAnnihilator (Ideal.span {x} : Set R) ↔ z * x = 0 := by
  constructor
  · intro h
    exact h _ (Ideal.mem_span_singleton_self _)
  · intro h y hy
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    obtain ⟨b, hb⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hr a x
    rw [hb, ← mul_assoc, h, zero_mul]

theorem mem_rightAnn_span {x z : R} :
    z ∈ r(Ideal.span {x}) ↔ x * z = 0 := by
  constructor
  · intro h
    exact h _ (Ideal.mem_span_singleton_self _)
  · intro h y hy
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    rw [mul_assoc, h, mul_zero]

theorem mono : Monotone (doubleRightAnnihilator hl) := by
  intro I J hIJ x hx y hy
  exact hx y fun z hz => hy z (hIJ hz)

theorem reflects (hd : P_91.left R) {I J : Ideal R} (h : Φ(I) ≤ Φ(J)) : I ≤ J := by
  have inv (I : Ideal R) : leftAnnihilator (Φ(I) : Set R) = r(I) := by
    ext x
    constructor
    · intro hx
      change ∀ y : R, (∀ b ∈ r(I), b * y = 0) → x * y = 0 at hx
      have he := hd (r(I))
      exact SetLike.mem_coe.mp (he ▸ (show x ∈ {x : R | ∀ y : R,
        (∀ b ∈ r(I), b * y = 0) → x * y = 0} from hx))
    · intro hx y hy
      exact hy x hx
  have hj : r(J) ≤ r(I) := by
    rw [← inv J, ← inv I]
    exact leftAnnihilator_antitone h
  intro x hx
  rw [← SetLike.mem_coe, ← hd J]
  exact fun y hy => hj hy x hx

theorem sup (hi : P_80.left R) (I J : Ideal R) : Φ(I ⊔ J) = Φ(I) ⊔ Φ(J) := by
  have hr : r(I ⊔ J) = r(I) ⊓ r(J) := by
    ext x
    constructor
    · intro hx
      exact ⟨fun y hy => hx y (Submodule.mem_sup_left hy),
        fun y hy => hx y (Submodule.mem_sup_right hy)⟩
    · intro hx y hy
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
      rw [add_mul, hx.1 _ ha, hx.2 _ hb, zero_add]
  exact (show r(r(I ⊔ J)) = _ by
    rw [hr]
    exact IsClosedIdeal.rightAnnihilator_inf hl hi _ _)

theorem span (hr : P_84.right R) (hi : P_80.left R) {x v : R}
    (hv : ∀ z, z * v = 0 ↔ x * z = 0) : Φ(Ideal.span {x}) = Ideal.span {v} := by
  have h : r(Ideal.span {x}) = leftAnnihilator (Ideal.span {v} : Set R) := by
    ext z
    rw [mem_rightAnn_span hl, mem_leftAnn_span hr, hv]
  change r(r(Ideal.span {x})) = _
  rw [h]
  apply le_antisymm
  · intro y hy
    have hc : IsClosedIdeal (Ideal.span {v} : Ideal R) := by
      simpa using isClosedIdeal_span_finset hl hr hi {v}
    exact (isClosedIdeal_iff _).mp hc y (fun a ha => hy a ha)
  · intro y hy z hz
    exact hz _ hy

include hl in
theorem exists_element (hr : P_84.right R) (hi : P_80.left R) (hk : P_81.left R)
    {s : R} (hs0 : s ≠ 0) (hs : ∀ t : R, t ≠ 0 → ∃ a : R, a * t = s) (x : R) :
    ∃ v, ∀ z, z * v = 0 ↔ x * z = 0 := by
  by_cases hx : x = 0
  · subst x
    exact ⟨0, by simp⟩
  let I := r(Ideal.span {x})
  let _ := hl I
  obtain ⟨a, ha⟩ := hs x hx
  obtain ⟨b, hb⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hr a x
  have hb' : x * b = s := hb.symm.trans ha
  have ha0 : I.mkQ b ≠ 0 := by
    intro hz
    exact hs0 (hb'.symm.trans ((mem_rightAnn_span hl).mp
      ((Submodule.Quotient.mk_eq_zero I).mp hz)))
  let S := Submodule.span R {I.mkQ b}
  have hS0 : S ≠ ⊥ := fun h => ha0 ((Submodule.mem_bot R).mp
    (h ▸ Submodule.mem_span_singleton_self (I.mkQ b)))
  have hS (J : Submodule R (R ⧸ I)) (hJ : J ≠ ⊥) : S ≤ J := by
    obtain ⟨q, hq, hq0⟩ := (Submodule.ne_bot_iff _).mp hJ
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hc : x * c ≠ 0 := fun h => hq0 ((Submodule.Quotient.mk_eq_zero I).mpr
      ((mem_rightAnn_span hl).mpr h))
    obtain ⟨d, hd⟩ := hs _ hc
    obtain ⟨e, he⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hr d x
    have hbc : b - e * c ∈ I := (mem_rightAnn_span hl).mpr (by
      rw [mul_sub, hb', ← mul_assoc, ← he, mul_assoc, hd, sub_self])
    have heq : I.mkQ b = e • I.mkQ c := by
      have h := (Submodule.Quotient.mk_eq_zero I).mpr hbc
      change I.mkQ (b - e * c) = 0 at h
      rw [map_sub, sub_eq_zero, ← smul_eq_mul, map_smul] at h
      exact h
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (heq ▸ J.smul_mem e hq))
  have hSa : IsAtom S := ⟨hS0, fun J hJ => by
    by_contra hne
    exact hJ.not_ge (hS J hne)⟩
  obtain ⟨J, _, ⟨e⟩⟩ := hk S (isSimpleModule_iff_isAtom.mpr hSa)
  obtain ⟨f, hf⟩ := hi.out S.subtype S.subtype_injective (J.subtype.comp e.toLinearMap)
  have hfker : f.ker = ⊥ := by
    by_contra hne
    have hh := hf ⟨I.mkQ b, Submodule.mem_span_singleton_self _⟩
    have hz : f (I.mkQ b) = 0 := hS f.ker hne (Submodule.mem_span_singleton_self _)
    change f (I.mkQ b) = (e ⟨I.mkQ b, _⟩ : R) at hh
    exact ha0 (congrArg Subtype.val
      (e.injective ((Subtype.ext (hh.symm.trans hz)).trans (map_zero e).symm)))
  let g := f.comp I.mkQ
  have hg (z : R) : g z = z * g 1 := by
    simpa only [smul_eq_mul, mul_one] using g.map_smul z (1 : R)
  refine ⟨g 1, fun z => ?_⟩
  rw [← hg]
  change f (I.mkQ z) = 0 ↔ x * z = 0
  rw [← LinearMap.mem_ker, hfker, Submodule.mem_bot, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero I]
  exact mem_rightAnn_span hl

theorem mem_iInf_sup_powers_iff (hr : P_84.right R) (hi : P_80.left R) (hd : P_91.left R)
    (a : SeparatedData R (fun n : ℕ => Φ(H ^ n))) {x v : R}
    (hv : ∀ z, z * v = 0 ↔ x * z = 0) (I : Ideal R) :
    (∀ n : ℕ, x ∈ I ⊔ H ^ n) ↔ v ∈ Φ(I) ⊔ ⨅ n : ℕ, Φ(H ^ n) := by
  rw [← a.closed (Φ(I)), Submodule.mem_iInf]
  apply forall_congr'
  intro n
  rw [← sup hl hi]
  simp only [← Ideal.span_singleton_le_iff_mem]
  rw [← span hl hr hi hv]
  exact ⟨fun h => mono hl h, reflects hl hd⟩

theorem product_relation {a b va vb : R}
    (ha : ∀ z, z * va = 0 ↔ a * z = 0)
    (hb : ∀ z, z * vb = 0 ↔ b * z = 0) (z : R) :
    z * (va * vb) = 0 ↔ (a * b) * z = 0 := by
  rw [← mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

open scoped Pointwise

include hl in
theorem span_mul (x y : R) :
    (Ideal.span {x} : Ideal R) * Ideal.span {y} = Ideal.span {x * y} := by
  let _ := hl (Ideal.span {x})
  rw [Ideal.span_mul_span, Set.singleton_mul_singleton]

include hl in
theorem span_pow (x : R) (n : ℕ) :
    (Ideal.span {x} : Ideal R) ^ n = Ideal.span {x ^ n} := by
  let _ := hl (Ideal.span {x})
  induction n with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih => rw [Ideal.IsTwoSided.pow_succ, ih, span_mul hl, pow_succ']

section Supports

variable (hr : P_84.right R) (hi : P_80.left R)
variable {ν : R → R} (hν : ∀ x z, z * ν x = 0 ↔ x * z = 0)

include hν

omit hν in
theorem closed_above_intersection
    (a : SeparatedData R (fun n : ℕ => Φ(H ^ n)))
    (ht : ∀ n : ℕ, ∀ I : Ideal R, Φ(H ^ n) ≤ I → IsClosedIdeal I)
    {I : Ideal R} (hI : (⨅ n : ℕ, Φ(H ^ n)) ≤ I) : IsClosedIdeal I := by
  rw [← sup_eq_left.mpr hI, ← a.closed I]
  exact IsClosedIdeal.iInf fun n => ht n _ le_sup_right

omit hν in
theorem le_transport_of_closed_span_supp
    (hd : P_91.left R) {I J : Ideal R} (hJ : IsClosedIdeal J) (hv : ∀ x ∈ I, Φ(Ideal.span {x}) ≤ J) :
    Φ(I) ≤ J := by
  intro y hy
  apply (isClosedIdeal_iff J).mp hJ y
  intro z hz
  apply hy z
  intro x hx
  have he : z ∈ leftAnnihilator (Φ(Ideal.span {x}) : Set R) :=
    leftAnnihilator_antitone (hv x hx) hz
  have heq : leftAnnihilator (Φ(Ideal.span {x}) : Set R) = r(Ideal.span {x}) :=
    SetLike.coe_injective (hd (r(Ideal.span {x})))
  rw [heq] at he
  exact he _ (Ideal.mem_span_singleton_self _)

include hr hi in
theorem nu_span_le (I : Ideal R) {x : R} (hx : x ∈ I) :
    Ideal.span {ν x} ≤ Φ(I) := by
  rw [← span hl hr hi (hν x)]
  exact mono hl ((Ideal.span_singleton_le_iff_mem I).mpr hx)

/-- The inverse image of a support under principal annihilator transport. -/
def pull (hr : P_84.right R) (hi : P_80.left R) (P : Ideal R) : Ideal R where
  carrier := {x | Φ(Ideal.span {x}) ≤ P}
  zero_mem' := by
    change Φ(Ideal.span {(0 : R)}) ≤ P
    rw [span hl hr hi (v := 0) (by simp), Ideal.span_singleton_zero]
    exact bot_le
  add_mem' {x y} hx hy := by
    change Φ(Ideal.span {x + y}) ≤ P
    have h : Ideal.span {x + y} ≤ Ideal.span {x} ⊔ Ideal.span {y} :=
      (Ideal.span_singleton_le_iff_mem _).mpr
        (Submodule.add_mem_sup (Ideal.mem_span_singleton_self _) (Ideal.mem_span_singleton_self _))
    exact (mono hl h).trans (by rw [sup hl hi]; exact sup_le hx hy)
  smul_mem' r x hx := (mono hl ((Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.mul_mem_left _ r (Ideal.mem_span_singleton_self x)))).trans hx

include hr hi in
theorem mem_pull (P : Ideal R) {x : R} : x ∈ pull hl hr hi P ↔ ν x ∈ P := by
  change Φ(Ideal.span {x}) ≤ P ↔ _
  rw [span hl hr hi (hν x), Ideal.span_singleton_le_iff_mem]

include hr hi in
theorem full_support
    (hd : P_91.left R) (a : SeparatedData R (fun n : ℕ => Φ(H ^ n)))
    (ht : ∀ n : ℕ, ∀ I : Ideal R, Φ(H ^ n) ≤ I → IsClosedIdeal I) :
    ∃ h ∈ H, (∀ i, ν h ∉ a.P i) ∧ (∀ i, h ∉ a.P i) := by
  classical
  let Q : Fin a.indexCount ⊕ Fin a.indexCount → Ideal R :=
    Sum.elim (fun i => pull hl hr hi (a.P i)) a.P
  have hn (i) : ¬ H ≤ Q i := by
    cases i with
    | inr i => exact fun hh => a.avoid i (hh a.mem)
    | inl i =>
      intro hh
      have h := le_transport_of_closed_span_supp hl hd
        (closed_above_intersection hl a ht (a.le i))
        (I := H) (fun x hx => hh hx)
      let _ := hl H
      have hone : H ^ 1 = H := by
        rw [Ideal.IsTwoSided.pow_succ, Submodule.pow_zero, Ideal.one_eq_top, Ideal.mul_top]
      have hh' : H ≤ Φ(H) := by
        intro x hx z hz
        exact (mul_pow_commutatorIdeal_eq_zero_iff hl hr 1 z).mp
          (by rwa [hone]) x (by rwa [hone])
      exact a.avoid i (h (hh' a.mem))
  have hprime (i) {x y : R} : x * y ∈ Q i → x ∈ Q i ∨ y ∈ Q i := by
    cases i with
    | inr i => exact a.prime i x y
    | inl i =>
      change Φ(Ideal.span {x * y}) ≤ a.P i → Φ(Ideal.span {x}) ≤ a.P i ∨
        Φ(Ideal.span {y}) ≤ a.P i
      rw [span hl hr hi (product_relation (hν x) (hν y)), span hl hr hi (hν x),
        span hl hr hi (hν y), Ideal.span_singleton_le_iff_mem,
        Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
      exact a.prime i _ _
  let f (i : Fin a.indexCount ⊕ Fin a.indexCount) := (Q i : Set R)
  obtain ⟨h, hh, hv⟩ := DistributiveUniformDim.exists_forall_not_mem
    (I := (H : Set R)) (zero_mem _) (fun _ hx _ hy => add_mem hx hy)
    (fun x _ y hy => (commutatorIdeal R).mul_mem_left x hy) (Finset.univ.image f)
    (by
      intro P hP
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
      let _ := hl (Q i)
      exact ⟨zero_mem _, add_mem, (Q i).mul_mem_left, fun r hx => (Q i).mul_mem_right r hx,
        fun h => hn i (fun x _ => by simpa using (Q i).mul_mem_left x h), hprime i⟩)
    (by
      intro P hP
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
      exact hn i)
  refine ⟨h, hh, fun i => ?_, fun i => hv (f (Sum.inr i)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  rw [← mem_pull hl hr hi hν]
  exact hv (f (Sum.inl i)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))

end Supports

end AnnihilatorTransport

end DartLean.T102199

/-! ## Closed cosets and successive approximations -/

namespace DartLean.T102199

universe u

variable {R : Type u} [Ring R]

namespace AnnihilatorTransport

local notation "H" => commutatorIdeal R

/-- Corrections in decreasing closed ideals can be summed while preserving each
congruence already attained. -/
theorem approximate (hi : P_80.left R) {I : Ideal R} {x : R}
    (F J : ℕ → Ideal R) (hF : Antitone F) (hclosed : ∀ n, IsClosedIdeal (F n))
    (hFI : ∀ n, F n ≤ I) (hFP : ∀ n, F n ≤ H ^ n) (hJP : ∀ n, J n ≤ H ^ n)
    (hstart : ∃ t ∈ I, x - t ∈ J 0)
    (hstep : ∀ n t, t ∈ I → x - t ∈ J n →
      ∃ p ∈ F n, x - (t + p) ∈ J (n + 1)) :
    x ∈ I ⊔ ⨅ n : ℕ, H ^ n := by
  classical
  let B (n : ℕ) := {t : R // t ∈ I ∧ x - t ∈ J n}
  obtain ⟨t, htI, htJ⟩ := hstart
  let next (n : ℕ) (b : B n) := Classical.choose (hstep n b.val b.property.1 b.property.2)
  have hnext (n) (b : B n) : next n b ∈ F n ∧ x - (b.val + next n b) ∈ J (n + 1) :=
    Classical.choose_spec (hstep n b.val b.property.1 b.property.2)
  let p : (n : ℕ) → B n := Nat.rec ⟨t, htI, htJ⟩ fun n b =>
    ⟨b.val + next n b, add_mem b.property.1 (hFI n (hnext n b).1), (hnext n b).2⟩
  have hp (n) : (p (n + 1)).val - (p n).val ∈ F n := by
    change (p n).val + next n (p n) - (p n).val ∈ F n
    rw [add_sub_cancel_left]
    exact (hnext n (p n)).1
  have hf (m n : ℕ) (hmn : m ≤ n) : (p n).val - (p m).val ∈ F m := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [show (p (n + 1)).val - (p m).val =
        ((p (n + 1)).val - (p n).val) + ((p n).val - (p m).val) by abel]
      exact add_mem (hF hmn (hp n)) ih
  obtain ⟨p', hp'⟩ := exists_mem_cosets_of_isClosedIdeal hi
    (fun n : ULift.{u} ℕ => F n.down) (fun n => (p n.down).val) (fun n => hclosed n.down)
    fun s => ⟨(p (s.sup ULift.down)).val,
      fun n hn => hf n.down _ (Finset.le_sup (f := ULift.down) hn)⟩
  have hpI : p' ∈ I := by
    rw [show p' = (p' - (p 0).val) + (p 0).val by abel]
    exact add_mem (hFI 0 (hp' ⟨0⟩)) (p 0).property.1
  refine Submodule.mem_sup.mpr ⟨p', hpI, x - p', Submodule.mem_iInf _ |>.mpr ?_, by abel⟩
  intro n
  rw [show x - p' = (x - (p n).val) - (p' - (p n).val) by abel]
  exact sub_mem (hJP n (p n).property.2) (hFP n (hp' ⟨n⟩))

end AnnihilatorTransport

end DartLean.T102199

/-! ## Closedness for the actual commutator powers -/

namespace DartLean.T102199

universe u

variable {R : Type u} [Ring R]

namespace AnnihilatorTransport

local notation "H" => commutatorIdeal R

variable (hl : P_84.left R) (hr : P_84.right R) (hi : P_80.left R) (hd : P_91.left R)

local notation:max "Φ(" I ")" => doubleRightAnnihilator hl I
local notation:max "K(" n ")" => doubleRightAnnihilator hl (commutatorIdeal R ^ n)
local notation "D" => ⨅ n : ℕ, H ^ n

variable (a : SeparatedData R (fun n : ℕ => doubleRightAnnihilator hl (commutatorIdeal R ^ n)))
variable (ht : ∀ n : ℕ, ∀ I : Ideal R,
  doubleRightAnnihilator hl (commutatorIdeal R ^ n) ≤ I → IsClosedIdeal I)
variable {ν : R → R} (hν : ∀ x z, z * ν x = 0 ↔ x * z = 0)

include hr in
theorem power_le_transport (n : ℕ) : H ^ n ≤ K(n) := by
  intro x hx z hz
  exact (mul_pow_commutatorIdeal_eq_zero_iff hl hr n z).mp hz x hx

include hi hr hd ht hν in
private theorem choose_fg_supports (I : Ideal R) :
    ∃ F : Ideal R, F.FG ∧ F ≤ I ∧
      ∀ i, ¬ Φ(I) ≤ a.P i → ∃ f ∈ F, ν f ∉ a.P i := by
  classical
  have hex (i : Fin a.indexCount) : ∃ f ∈ I, ¬ Φ(I) ≤ a.P i → ν f ∉ a.P i := by
    by_cases h : Φ(I) ≤ a.P i
    · exact ⟨0, zero_mem _, fun hn => False.elim (hn h)⟩
    · have he : ¬ ∀ f ∈ I, Φ(Ideal.span {f}) ≤ a.P i := fun hs =>
        h (le_transport_of_closed_span_supp hl hd
          (closed_above_intersection hl a ht (a.le i)) hs)
      push Not at he
      obtain ⟨f, hf, he⟩ := he
      refine ⟨f, hf, fun _ => ?_⟩
      rwa [span hl hr hi (hν f), Ideal.span_singleton_le_iff_mem] at he
  choose f hf hfo using hex
  refine ⟨Ideal.span (Set.range f), Submodule.fg_span (Set.finite_range f),
    Ideal.span_le.mpr (Set.range_subset_iff.mpr hf), ?_⟩
  exact fun i h => ⟨f i, Ideal.subset_span (Set.mem_range_self i), hfo i h⟩

include hl hr hi hd ht hν in
theorem actual_closed {I : Ideal R} {x h : R} (hh : h ∈ H) (ho : ∀ i, ν h ∉ a.P i)
    (hx : ∀ n : ℕ, x ∈ I ⊔ H ^ n) : x ∈ I ⊔ D := by
  classical
  let _ := hl H
  obtain ⟨G, hGfg, hGI, hG⟩ := choose_fg_supports hl hr hi hd a ht hν I
  let F (n : ℕ) := Ideal.span {h ^ n} * G
  have hFi (n) : F n ≤ I := Ideal.mul_le_right.trans hGI
  have hpow (n : ℕ) : h ^ n ∈ H ^ n := by
    induction n with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      rw [pow_succ', Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul hh ih
  have hFp (n) : F n ≤ H ^ n := by
    let _ := hl (Ideal.span {h ^ n})
    exact
    (Ideal.mul_le_left (I := Ideal.span {h ^ n}) (J := G)).trans ((Ideal.span_singleton_le_iff_mem _).mpr (hpow n))
  have hFa : Antitone F := by
    intro m n hmn
    apply Ideal.mul_mono _ le_rfl
    rw [← span_pow hl, ← span_pow hl]
    let _ := hl (Ideal.span {h})
    exact Ideal.pow_le_pow_right hmn
  have hFc (n) : IsClosedIdeal (F n) := by
    apply IsClosedIdeal.span_singleton_mul hr hi
    obtain ⟨s, rfl⟩ := hGfg
    exact isClosedIdeal_span_finset hl hr hi s
  have hFull (n) (i) (hle : Φ(F n) ≤ a.P i) : Φ(I) ≤ a.P i := by
    by_contra hn
    obtain ⟨f, hf, hfo⟩ := hG i hn
    have hmem : h ^ n * f ∈ F n := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hf
    have ht' := (mono hl ((Ideal.span_singleton_le_iff_mem _).mpr hmem)).trans hle
    have hv (k : ℕ) (z : R) : z * (ν h ^ k) = 0 ↔ h ^ k * z = 0 := by
      induction k generalizing z with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ]
        exact product_relation ih (hν h) z
    rw [span hl hr hi (product_relation (hv n) (hν f)), Ideal.span_singleton_le_iff_mem] at ht'
    have havoid (k : ℕ) : ν h ^ k ∉ a.P i := by
      induction k with
      | zero =>
        intro h1
        exact ho i (by simpa using (a.P i).mul_mem_left (ν h) h1)
      | succ k ih =>
        rw [pow_succ]
        exact fun h => (a.prime i _ _ h).elim ih (ho i)
    exact (a.prime i _ _ ht').elim (havoid n) hfo
  choose m hm using fun n => a.deep (Φ(F n))
  let J (n : ℕ) := H ^ max n (m n)
  refine approximate hi F J hFa hFc hFi hFp (fun n => Ideal.pow_le_pow_right (le_max_left _ _)) ?_ ?_
  · obtain ⟨t, htI, z, hzJ, rfl⟩ := Submodule.mem_sup.mp (hx (max 0 (m 0)))
    exact ⟨t, htI, by simpa [J] using hzJ⟩
  · intro n t htI hxt
    have hxI : ∀ k : ℕ, x - t ∈ I ⊔ H ^ k := fun k =>
      sub_mem (hx k) (Submodule.mem_sup_left htI)
    have hpow' : x - t ∈ H ^ (m n) := Ideal.pow_le_pow_right (le_max_right _ _) hxt
    have hvk : ν (x - t) ∈ K(m n) :=
      nu_span_le hl hr hi hν _ hpow' (Ideal.mem_span_singleton_self _)
    have hvi := (mem_iInf_sup_powers_iff hl hr hi hd a (hν (x - t)) I).mp hxI
    have hsupp (i) (hle : Φ(F n) ≤ a.P i) : ν (x - t) ∈ a.P i :=
      sup_le (hFull n i hle) (a.le i) hvi
    have hcut : ∀ k : ℕ, x - t ∈ F n ⊔ H ^ k :=
      (mem_iInf_sup_powers_iff hl hr hi hd a (hν (x - t)) (F n)).mpr (hm n _ hvk hsupp)
    have hcorr : x - t ∈ F n ⊔ J (n + 1) := hcut _
    obtain ⟨p, hp, z, hz, he⟩ := Submodule.mem_sup.mp hcorr
    refine ⟨p, hp, ?_⟩
    rwa [show x - (t + p) = z by rw [← sub_sub, ← he]; abel]

include hl hr hi hd ht hν in
theorem cofinal_actual {h : R} (hh : h ∈ H) (ho : ∀ i, ν h ∉ a.P i) :
    ∃ d : ℕ, H ^ d ≤ Ideal.span {h} ⊔ D := by
  obtain ⟨d, hd'⟩ := a.deep (Ideal.span {ν h})
  refine ⟨d, fun x hx => actual_closed hl hr hi hd a ht hν hh ho ?_⟩
  apply (mem_iInf_sup_powers_iff hl hr hi hd a (hν x) (Ideal.span {h})).mpr
  rw [span hl hr hi (hν h)]
  exact hd' _ (nu_span_le hl hr hi hν _ hx (Ideal.mem_span_singleton_self _)) fun i hle =>
    False.elim (ho i (hle (Ideal.mem_span_singleton_self _)))

include hl in
theorem pow_cofinal_actual {h : R} {d : ℕ} (hcover : H ^ d ≤ Ideal.span {h} ⊔ D)
    (n : ℕ) : H ^ (d * n) ≤ Ideal.span {h ^ n} ⊔ D := by
  let _ := hl H
  let _ := hl D
  let _ := hl (Ideal.span {h})
  induction n with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih =>
    rw [Nat.mul_succ, Ideal.IsTwoSided.pow_add]
    refine (Ideal.mul_mono ih hcover).trans ?_
    rw [Ideal.sup_mul, Ideal.mul_sup, span_mul hl, pow_succ]
    exact sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right))
      (Ideal.mul_le_left.trans le_sup_right)

include hl hr hi hd ht hν in
theorem commute_intersection {h : R} (hh : h ∈ H) (ho : ∀ i, ν h ∉ a.P i)
    (x : R) :
    D * Ideal.span {x} = ⨅ n : ℕ, H ^ n * Ideal.span {x} := by
  let _ := hl D
  refine le_antisymm (le_iInf fun n => Ideal.mul_mono (iInf_le _ n) le_rfl) ?_
  intro y hy
  have he (n : ℕ) : ∃ t ∈ H ^ n, t * x = y := by
    let _ := hl (H ^ n)
    exact Ideal.mem_mul_span_singleton.mp ((Submodule.mem_iInf _).mp hy n)
  obtain ⟨t, _, ht'⟩ := he 0
  have htD : t ∈ leftAnnihilator ({x} : Set R) ⊔ D := by
    apply actual_closed hl hr hi hd a ht hν hh ho
    intro n
    obtain ⟨q, hq, heq⟩ := he n
    refine Submodule.mem_sup.mpr ⟨t - q, ?_, q, hq, by abel⟩
    exact mem_leftAnnihilator_singleton.mpr (by rw [sub_mul, ht', heq, sub_self])
  obtain ⟨c, hc, d, hd', rfl⟩ := Submodule.mem_sup.mp htD
  refine Ideal.mem_mul_span_singleton.mpr ⟨d, hd', ?_⟩
  rwa [add_mul, mem_leftAnnihilator_singleton.mp hc, zero_add] at ht'

include hl hr hi hd ht hν in
theorem commute_intersection_left {h : R} (hh : h ∈ H) (ho : ∀ i, ν h ∉ a.P i)
    (x : R) :
    Ideal.span {x} * D = D * Ideal.span {x} := by
  let _ := hl D
  rw [commute_intersection hl hr hi hd a ht hν hh ho x]
  refine le_antisymm (le_iInf fun n => ?_) ?_
  · rw [← (commute_commutatorIdeal_pow hl hr x n).eq]
    exact Ideal.mul_mono le_rfl (iInf_le _ n)
  · intro y hy
    let I := @rightAnnihilatorIdeal R _ (Ideal.span {x}) (hl _)
    have he (n : ℕ) : ∃ t ∈ H ^ n, x * t = y := by
      let _ := hl (H ^ n)
      obtain ⟨r, hrH, hrx⟩ := Ideal.mem_mul_span_singleton.mp ((Submodule.mem_iInf _).mp hy n)
      obtain ⟨t, htH, htx⟩ := exists_mul_eq_of_mem_commutatorIdeal_pow hl hr n hrH
      exact ⟨t, htH, htx.trans hrx⟩
    obtain ⟨t, _, ht'⟩ := he 0
    have htD : t ∈ I ⊔ D := by
      apply actual_closed hl hr hi hd a ht hν hh ho
      intro n
      obtain ⟨q, hq, heq⟩ := he n
      refine Submodule.mem_sup.mpr ⟨t - q, (mem_rightAnn_span hl).mpr ?_, q, hq, by abel⟩
      rw [mul_sub, ht', heq, sub_self]
    obtain ⟨c, hc, d, hd', rfl⟩ := Submodule.mem_sup.mp htD
    rw [mul_add, (mem_rightAnn_span hl).mp hc, zero_add] at ht'
    exact ht' ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hd'

end AnnihilatorTransport

end DartLean.T102199

/-! ## Saturated ideals and the uniform torsion bound -/

namespace DartLean.T102199

universe u

variable {R : Type u} [Ring R]

namespace AnnihilatorTransport

local notation "H" => commutatorIdeal R
local notation "D" => ⨅ n : ℕ, commutatorIdeal R ^ n

variable (hl : P_84.left R) (hr : P_84.right R) (hi : P_80.left R) (hd : P_91.left R)

local notation:max "Φ(" I ")" => doubleRightAnnihilator hl I
local notation:max "K(" n ")" => doubleRightAnnihilator hl (commutatorIdeal R ^ n)
local notation "T" => ⨅ n : ℕ, doubleRightAnnihilator hl (commutatorIdeal R ^ n)

variable (a : SeparatedData R (fun n : ℕ => doubleRightAnnihilator hl (commutatorIdeal R ^ n)))
variable (ht : ∀ n : ℕ, ∀ I : Ideal R,
  doubleRightAnnihilator hl (commutatorIdeal R ^ n) ≤ I → IsClosedIdeal I)
variable {ν : R → R} (hν : ∀ x z, z * ν x = 0 ↔ x * z = 0)

include hr in
theorem actual_le_separated : D ≤ T :=
  le_iInf fun n => (iInf_le _ n).trans (power_le_transport hl hr n)

include hr hi hd a hν in
theorem mem_actual_iff {x : R} : x ∈ D ↔ ν x ∈ T := by
  have he : Φ((⊥ : Ideal R)) = ⊥ := by
    rw [← Ideal.span_singleton_zero, span hl hr hi (v := 0) (by simp), Ideal.span_singleton_zero]
  simpa [he, Submodule.mem_iInf] using mem_iInf_sup_powers_iff hl hr hi hd a (hν x) ⊥

theorem pow_relation {x v : R} (hv : ∀ z, z * v = 0 ↔ x * z = 0)
    (n : ℕ) (z : R) : z * v ^ n = 0 ↔ x ^ n * z = 0 := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact product_relation ih hv z

include hr hi hν in
theorem transported_pow_mem {h : R} (hh : h ∈ H) (n : ℕ) :
    ν h ^ n ∈ K(n) := by
  let _ := hl H
  have hpow : h ^ n ∈ H ^ n := by
    induction n with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      rw [pow_succ', Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul hh ih
  have hle := mono hl ((Ideal.span_singleton_le_iff_mem _).mpr hpow)
  rw [span hl hr hi (pow_relation (hν h) n)] at hle
  exact hle (Ideal.mem_span_singleton_self _)

include hr in
theorem torsion_bound_closed :
    ∃ n : ℕ, ∀ x, (∀ i, x ∈ a.P i) → ∀ y ∈ K(n), x * y ∈ T := by
  obtain ⟨n, hn⟩ := a.torsionBound
  refine ⟨n, fun x hx y hy => ?_⟩
  apply (Submodule.mem_iInf _).mpr
  intro m r hrm
  rw [← mul_assoc]
  apply hy
  apply (mul_pow_commutatorIdeal_eq_zero_iff hl hr n (r * x)).mpr
  intro z hz
  -- Move the multiplication in the other direction using the equality of ideal products.
  have hm := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) hz
  rw [(commute_commutatorIdeal_pow hl hr x n).eq] at hm
  let _ := hl (H ^ n)
  obtain ⟨t', ht', he⟩ := Ideal.mem_mul_span_singleton.mp hm
  rw [mul_assoc, ← he]
  exact ((Submodule.mem_iInf _).mp (hn x hx t' ht') m) r hrm

include hr hi hd ht hν in
theorem saturated_determined {h : R} (hh : h ∈ H) (ho : ∀ i, ν h ∉ a.P i)
    {I : Ideal R} (hDI : D ≤ I) (hSat : ∀ x, x * h ∈ I → x ∈ I)
    {x : R} (hx : ∀ i, Φ(I) ≤ a.P i → ν x ∈ a.P i) : x ∈ I := by
  obtain ⟨n, hn⟩ := a.deep (Φ(I))
  let _ := hl (K(n))
  have hk : ν x * ν h ^ n ∈ K(n) :=
    (K(n)).mul_mem_left _ (transported_pow_mem hl hr hi hν hh n)
  have hc : ν x * ν h ^ n ∈ Φ(I) ⊔ T := hn _ hk fun i hle => by
    let _ := hl (a.P i)
    exact Ideal.mul_mem_right (ν h ^ n) _ (hx i hle)
  have he := actual_closed hl hr hi hd a ht hν hh ho
    ((mem_iInf_sup_powers_iff hl hr hi hd a (product_relation (hν x)
      (pow_relation (hν h) n)) I).mpr hc)
  have hxpow : x * h ^ n ∈ I := (sup_le le_rfl hDI) he
  have hnSat (k : ℕ) : x * h ^ k ∈ I → x ∈ I := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc]
      exact fun he => ih (hSat _ he)
  exact hnSat n hxpow

include hr hi hd hν in
theorem transported_torsion_bound {h : R} (hh : h ∈ H) :
    ∃ n : ℕ, ∀ x, (∀ i, ν x ∈ a.P i) → x * h ^ n ∈ D := by
  obtain ⟨n, hn⟩ := torsion_bound_closed hl hr a
  refine ⟨n, fun x hx => ?_⟩
  have he := hn (ν x) hx _ (transported_pow_mem hl hr hi hν hh n)
  have hv := product_relation (hν x) (pow_relation (hν h) n)
  have hc := (mem_iInf_sup_powers_iff hl hr hi hd a hv ⊥).mpr
    (Submodule.mem_sup_right he)
  simpa [Submodule.mem_iInf] using hc

include hl in
theorem inf_supports_le_iff (s : Finset (Fin a.indexCount)) (i : Fin a.indexCount) :
    s.inf a.P ≤ a.P i ↔ i ∈ s := by
  classical
  by_cases hi : i ∈ s
  · exact iff_of_true (Finset.inf_le hi) hi
  · refine iff_of_false ?_ hi
    have hne (j : Fin a.indexCount) (hj : j ∈ s) : ¬ a.P j ≤ a.P i :=
      a.incomparable j i (fun he => hi (he ▸ hj))
    clear hi
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.inf_empty]
      exact fun he => a.avoid i (he Submodule.mem_top)
    | insert j s hjs ih =>
      rw [Finset.inf_insert]
      obtain ⟨x, hx, hxo⟩ := not_le_iff_exists_mem_notMem.mp (hne j (Finset.mem_insert_self _ _))
      obtain ⟨y, hy, hyo⟩ := not_le_iff_exists_mem_notMem.mp
        (ih fun k hk => hne k (Finset.mem_insert_of_mem hk))
      let _ := hl (a.P j)
      exact fun he => (a.prime i x y (he ⟨Ideal.mul_mem_right _ _ hx,
        (s.inf a.P).mul_mem_left _ hy⟩)).elim hxo hyo

include hr hi hd ht hν in
theorem exists_inf_supports_of_saturated {h : R} (hh : h ∈ H)
    (ho : ∀ i, ν h ∉ a.P i) (hh' : ∀ i, h ∉ a.P i)
    (I : Ideal R) (hDI : D ≤ I) (hSatI : ∀ y, y * h ∈ I → y ∈ I) :
    ∃ s : Finset (Fin a.indexCount), s.inf a.P = I := by
  classical
  let J (s : Finset (Fin a.indexCount)) : Ideal R := s.inf a.P
  have hDJ (s : Finset (Fin a.indexCount)) : D ≤ J s :=
    Finset.le_inf fun i _ => (actual_le_separated hl hr).trans (a.le i)
  have hSatJ (s : Finset (Fin a.indexCount)) (y : R) (hy : y * h ∈ J s) : y ∈ J s := by
    apply (Finset.le_inf (a := Ideal.span {y}) (fun i hi => ?_))
      (Ideal.mem_span_singleton_self _)
    exact (Ideal.span_singleton_le_iff_mem _).mpr
      ((a.prime i _ _ ((Finset.inf_le (f := a.P) hi : J s ≤ a.P i) hy)).resolve_right (hh' i))
  let supp (I : Ideal R) : Finset (Fin a.indexCount) :=
    Finset.univ.filter (fun i => Φ(I) ≤ a.P i)
  have hmono {I L : Ideal R} (hI : D ≤ I)
      (hsI : ∀ y, y * h ∈ I → y ∈ I) (he : supp I ⊆ supp L) : L ≤ I := by
    intro y hy
    refine saturated_determined hl hr hi hd a ht hν hh ho hI hsI fun i hle => ?_
    have hL : Φ(L) ≤ a.P i := (Finset.mem_filter.mp (he (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hle⟩))).2
    exact hL (nu_span_le hl hr hi hν L hy (Ideal.mem_span_singleton_self _))
  have hinj : Function.Injective (supp ∘ J) := by
    intro s t he
    have heq : J s = J t := le_antisymm
      (hmono (hDJ t) (hSatJ t) (le_of_eq he.symm))
      (hmono (hDJ s) (hSatJ s) (le_of_eq he))
    exact Finset.ext fun i => by
      rw [← inf_supports_le_iff hl a s i, ← inf_supports_le_iff hl a t i]
      change J s ≤ a.P i ↔ J t ≤ a.P i
      rw [heq]
  obtain ⟨s, hs⟩ := Finite.surjective_of_injective hinj (supp I)
  exact ⟨s, le_antisymm (hmono hDI hSatI (le_of_eq hs.symm))
    (hmono (hDJ s) (hSatJ s) (le_of_eq hs))⟩

include hr hi hd ht hν in
theorem original_torsion_iff {h : R} (hh : h ∈ H)
    (ho : ∀ i, ν h ∉ a.P i) (hh' : ∀ i, h ∉ a.P i) (x : R) :
    (∀ i, x ∈ a.P i) ↔ (∀ i, ν x ∈ a.P i) := by
  let P' : Ideal R := ⨅ i, pull hl hr hi (a.P i)
  have hP' (x : R) : x ∈ P' ↔ ∀ i, ν x ∈ a.P i := by
    rw [Submodule.mem_iInf]
    exact forall_congr' fun i => mem_pull hl hr hi hν _
  have hD' : D ≤ P' := fun y hy => (hP' y).mpr fun i => a.le i
    ((mem_actual_iff hl hr hi hd a hν).mp hy)
  have hSat' (y : R) (hy : y * h ∈ P') : y ∈ P' := by
    apply (hP' y).mpr
    intro i
    have hm := (mem_pull hl hr hi hν (a.P i)).mpr ((hP' _).mp hy i)
    change Φ(Ideal.span {y * h}) ≤ a.P i at hm
    rw [span hl hr hi (product_relation (hν y) (hν h)), Ideal.span_singleton_le_iff_mem] at hm
    exact (a.prime i _ _ hm).resolve_right (ho i)
  obtain ⟨s, he⟩ := exists_inf_supports_of_saturated hl hr hi hd a ht hν hh ho hh' P' hD' hSat'
  constructor
  · intro hx
    apply (hP' x).mp
    rw [← he]
    exact (Finset.le_inf (a := Ideal.span {x}) fun i _ =>
      (Ideal.span_singleton_le_iff_mem _).mpr (hx i)) (Ideal.mem_span_singleton_self _)
  · intro hx i
    obtain ⟨n, hn⟩ := transported_torsion_bound hl hr hi hd a hν hh
    have hhpow (m : ℕ) : h ^ m ∉ a.P i := by
      induction m with
      | zero =>
        intro h1
        exact hh' i (by simpa using (a.P i).mul_mem_left h h1)
      | succ m ih => rw [pow_succ]; exact fun hm => (a.prime i _ _ hm).elim ih (hh' i)
    exact (a.prime i _ _ (a.le i (actual_le_separated hl hr (hn x hx)))).resolve_right (hhpow n)

end AnnihilatorTransport

end DartLean.T102199

/-! ## The eventual products of the commutator powers -/

namespace DartLean.T102199

universe u

variable {R : Type u} [Ring R]

namespace AnnihilatorTransport

local notation "H" => commutatorIdeal R
local notation "D" => ⨅ n : ℕ, commutatorIdeal R ^ n

variable (hl : P_84.left R) (hr : P_84.right R) (hi : P_80.left R) (hd : P_91.left R)

local notation "T" => ⨅ n : ℕ, doubleRightAnnihilator hl (commutatorIdeal R ^ n)

variable (a : SeparatedData R (fun n : ℕ => doubleRightAnnihilator hl (commutatorIdeal R ^ n)))
variable (ht : ∀ n : ℕ, ∀ I : Ideal R,
  doubleRightAnnihilator hl (commutatorIdeal R ^ n) ≤ I → IsClosedIdeal I)
variable {ν : R → R} (hν : ∀ x z, z * ν x = 0 ↔ x * z = 0)

include hl in
theorem commute_ideal_of_commute_principal {A : Ideal R}
    (hA : ∀ x : R, A * Ideal.span {x} = Ideal.span {x} * A) (B : Ideal R) :
    A * B = B * A := by
  let _ := hl A
  let _ := hl B
  apply le_antisymm <;> apply Ideal.mul_le.mpr
  · intro x hx y hy
    have hm := Ideal.mul_mem_mul hx (Ideal.mem_span_singleton_self y)
    rw [hA] at hm
    exact Ideal.mul_mono ((Ideal.span_singleton_le_iff_mem _).mpr hy) le_rfl hm
  · intro x hx y hy
    have hm := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) hy
    rw [← hA] at hm
    exact Ideal.mul_mono le_rfl ((Ideal.span_singleton_le_iff_mem _).mpr hx) hm

include hl hr in
theorem commute_power_ideal (n : ℕ) (I : Ideal R) : H ^ n * I = I * H ^ n :=
  commute_ideal_of_commute_principal hl (fun x => (commute_commutatorIdeal_pow hl hr x n).eq.symm) I

include hl in
theorem actual_le_H : D ≤ H := by
  let _ := hl H
  have he : H ^ 1 = H := by
    rw [Ideal.IsTwoSided.pow_succ, Submodule.pow_zero, Ideal.one_eq_top, Ideal.mul_top]
  exact (iInf_le (fun n : ℕ => H ^ n) 1).trans he.le

include hr hi hd ht hν in
theorem mul_actual_eq {h : R} (hh : h ∈ H) (ho : ∀ i, ν h ∉ a.P i) (hh' : ∀ i, h ∉ a.P i) :
    H * D = D := by
  let _ := hl H
  let _ := hl D
  obtain ⟨d, hc⟩ := cofinal_actual hl hr hi hd a ht hν hh ho
  obtain ⟨N, hN⟩ := transported_torsion_bound hl hr hi hd a hν hh
  have hHD : H * D ≤ D := Ideal.mul_le_right
  have hDH : D * H = H * D := by
    simpa [Ideal.IsTwoSided.pow_succ, Submodule.pow_zero, Ideal.one_eq_top, Ideal.mul_top]
      using (commute_power_ideal hl hr 1 D).symm
  have hdH := actual_le_H (R := R) hl
  have hsH (m : ℕ) : Ideal.span {h ^ (m + 1)} ≤ H := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [pow_succ']
    exact Ideal.mul_mem_right _ _ hh
  have hcut : H ^ (d * (N + 2)) ≤ Ideal.span {h ^ (N + 2)} ⊔ H * D := by
    have he : d * (N + 2) = d * (N + 1) + d := Nat.mul_succ d (N + 1)
    rw [he, Ideal.IsTwoSided.pow_add]
    refine (Ideal.mul_mono (pow_cofinal_actual hl hc (N + 1)) hc).trans ?_
    rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup, span_mul hl, ← pow_succ]
    have hfirst : Ideal.span {h ^ (N + 1)} * D ≤ H * D := Ideal.mul_mono (hsH N) le_rfl
    have hsecond : D * Ideal.span {h} ≤ H * D :=
      (Ideal.mul_mono le_rfl ((Ideal.span_singleton_le_iff_mem _).mpr hh)).trans hDH.le
    have hthird : D * D ≤ H * D := Ideal.mul_mono hdH le_rfl
    exact sup_le (sup_le le_sup_left (hfirst.trans le_sup_right))
      ((sup_le hsecond hthird).trans le_sup_right)
  refine le_antisymm hHD fun x hx => ?_
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hcut ((Submodule.mem_iInf _).mp hx (d * (N + 2))))
  apply add_mem _ hz
  have hyD : y ∈ D := (add_mem_cancel_right (hHD hz)).mp hx
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  have hcP (i : Fin a.indexCount) : c ∈ a.P i := by
    have hp : h ^ (N + 2) ∉ a.P i := by
      have hhpow (m : ℕ) : h ^ m ∉ a.P i := by
        induction m with
        | zero =>
          intro h1
          exact hh' i (by simpa using (a.P i).mul_mem_left h h1)
        | succ m ih => rw [pow_succ]; exact fun hm => (a.prime i _ _ hm).elim ih (hh' i)
      exact hhpow _
    exact (a.prime i _ _ (a.le i (actual_le_separated hl hr hyD))).resolve_right hp
  have hcD := hN c ((original_torsion_iff hl hr hi hd a ht hν hh ho hh' c).mp hcP)
  rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc, ← hDH]
  exact Ideal.mul_mem_mul (Ideal.mul_mem_right h D hcD) hh

include hl in
theorem pow_mul_actual_eq (hD : H * D = D) (n : ℕ) : H ^ n * D = D := by
  let _ := hl H
  induction n with
  | zero => rw [Submodule.pow_zero, Ideal.one_eq_top, Ideal.top_mul]
  | succ n ih => rw [Ideal.IsTwoSided.pow_succ, Ideal.mul_assoc, ih, hD]

include hr hi hd ht hν in
theorem eventual_support_products {h : R} (hh : h ∈ H) (ho : ∀ i, ν h ∉ a.P i)
    (hh' : ∀ i, h ∉ a.P i) :
    ∃ m : ℕ, ∀ n ≥ m,
      let P := ⨅ i : Fin a.indexCount, a.P i
      H ^ n * P = D ∧ P * H ^ n = D ∧ P ⊓ H ^ n = D := by
  let P := ⨅ i : Fin a.indexCount, a.P i
  let _ := hl P
  let _ := hl D
  let _ := hl H
  have hDP : D ≤ P := le_iInf fun i => (actual_le_separated hl hr).trans (a.le i)
  have hHD := mul_actual_eq hl hr hi hd a ht hν hh ho hh'
  obtain ⟨d, hc⟩ := cofinal_actual hl hr hi hd a ht hν hh ho
  obtain ⟨N, hN⟩ := transported_torsion_bound hl hr hi hd a hν hh
  let m := d * N
  have hcut (n : ℕ) (hn : m ≤ n) : H ^ n ≤ Ideal.span {h ^ N} ⊔ D :=
    (Ideal.pow_le_pow_right hn).trans (pow_cofinal_actual hl hc N)
  have hkill (x : R) (hx : x ∈ P) : x * h ^ N ∈ D :=
    hN x ((original_torsion_iff hl hr hi hd a ht hν hh ho hh' x).mp
      ((Submodule.mem_iInf _).mp hx))
  refine ⟨m, fun n hn => ?_⟩
  have hright : P * H ^ n = D := by
    apply le_antisymm _ (by
      rw [← commute_power_ideal hl hr n P, ← pow_mul_actual_eq hl hHD n]
      exact Ideal.mul_mono le_rfl hDP)
    refine (Ideal.mul_mono le_rfl (hcut n hn)).trans ?_
    rw [Ideal.mul_sup]
    exact sup_le (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Ideal.mem_mul_span_singleton.mp hx
      exact hkill y hy) Ideal.mul_le_right
  refine ⟨(commute_power_ideal hl hr n P).trans hright, hright,
    le_antisymm ?_ (le_inf hDP (iInf_le _ n))⟩
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hcut n hn hx.2)
  have hyP : y ∈ P := (add_mem_cancel_right (hDP hz)).mp hx.1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  apply add_mem _ hz
  apply hkill
  apply (Submodule.mem_iInf _).mpr
  intro i
  have hpow (k : ℕ) : h ^ k ∉ a.P i := by
    induction k with
    | zero =>
      intro h1
      exact hh' i (by simpa using (a.P i).mul_mem_left h h1)
    | succ k ih => rw [pow_succ]; exact fun hm => (a.prime i _ _ hm).elim ih (hh' i)
  exact (a.prime i _ _ ((Submodule.mem_iInf _).mp hyP i)).resolve_right (hpow N)

end AnnihilatorTransport

end DartLean.T102199
