module

public import DartLean.Slop.Regular.StableRange

import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

namespace DartLean

namespace ChenExchange

/-! # The "maximal bad ideal" reduction for exchange rings (Chen 1999, proof of Theorem 1)

H. Chen, *Exchange rings with Artinian primitive factors*, Algebr. Represent. Theory **2** (1999)
201–207, proof of Theorem 1: if `x ∈ R` is not clean, Zorn's lemma gives a two-sided ideal `Q`
maximal among those modulo which `x` is not clean; `S = R ⧸ Q` is then indecomposable and has zero
Jacobson radical (when `R` is exchange).  Hence **an exchange ring all of whose nontrivial
indecomposable semiprimitive quotients are clean is clean** (`isClean_of_quotients`).

The same template proves the stable-range-one analogue (`isStableRange1_of_quotients`, the
reduction behind H.-P. Yu, *Stable range one for exchange rings*, J. Pure Appl. Algebra **98**
(1995) 105–109, Theorem 1 — there it needs no exchange hypothesis at all).

* `exists_maximal_bad` — the Zorn template for an arbitrary "finitary" property `G` of ideals;
* `good_comap` — a maximal bad `Q`: every nonzero ideal of `R ⧸ Q` pulls back to a good ideal;
* `glue_mul` — Peirce gluing across a central idempotent.
-/

universe u

section Zorn

variable {R : Type u} [Ring R]

/-- The union of a nonempty chain of two-sided ideals. -/
def chainSup (c : Set (TwoSidedIdeal R)) (hc : IsChain (· ≤ ·) c) (I₀ : TwoSidedIdeal R)
    (hI₀ : I₀ ∈ c) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {y : R | ∃ I ∈ c, y ∈ I} ⟨I₀, hI₀, I₀.zero_mem⟩
    (by
      rintro y z ⟨I, hI, hy⟩ ⟨J, hJ, hz⟩
      rcases hc.total hI hJ with h | h
      · exact ⟨J, hJ, add_mem (h hy) hz⟩
      · exact ⟨I, hI, add_mem hy (h hz)⟩)
    (by rintro y ⟨I, hI, hy⟩; exact ⟨I, hI, neg_mem hy⟩)
    (by rintro y z ⟨I, hI, hz⟩; exact ⟨I, hI, I.mul_mem_left _ _ hz⟩)
    (by rintro y z ⟨I, hI, hy⟩; exact ⟨I, hI, I.mul_mem_right _ _ hy⟩)

theorem mem_chainSup {c : Set (TwoSidedIdeal R)} {hc : IsChain (· ≤ ·) c} {I₀ : TwoSidedIdeal R}
    {hI₀ : I₀ ∈ c} {y : R} : y ∈ chainSup c hc I₀ hI₀ ↔ ∃ I ∈ c, y ∈ I := by
  simp [chainSup]

/-- Finitely many elements of the union of a nonempty chain lie in a common member. -/
theorem exists_mem_chain_finset {c : Set (TwoSidedIdeal R)} (hc : IsChain (· ≤ ·) c)
    {I₀ : TwoSidedIdeal R} (hI₀ : I₀ ∈ c) (s : Finset R)
    (hs : ∀ y ∈ s, y ∈ chainSup c hc I₀ hI₀) : ∃ I ∈ c, ∀ y ∈ s, y ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨I₀, hI₀, by simp⟩
  | insert a s _ ih =>
    obtain ⟨I, hI, hIs⟩ := ih fun y hy => hs y (Finset.mem_insert_of_mem hy)
    obtain ⟨J, hJ, haJ⟩ := mem_chainSup.mp (hs a (Finset.mem_insert_self a s))
    rcases hc.total hI hJ with h | h
    · refine ⟨J, hJ, fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact haJ
      · exact h (hIs y hy)
    · refine ⟨I, hI, fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact h haJ
      · exact hIs y hy

/-- **Zorn's lemma for a "bad" ideal.**  If `G` fails at `⊥` and is finitary (whenever `G` holds
at the union of a nonempty chain it holds at a member), some `Q` is maximal with `¬ G Q`. -/
theorem exists_maximal_bad (G : TwoSidedIdeal R → Prop) (h0 : ¬ G ⊥)
    (hfin : ∀ (c : Set (TwoSidedIdeal R)) (hc : IsChain (· ≤ ·) c) (I₀ : TwoSidedIdeal R)
      (hI₀ : I₀ ∈ c), G (chainSup c hc I₀ hI₀) → ∃ I ∈ c, G I) :
    ∃ Q, ¬ G Q ∧ ∀ K, Q < K → G K := by
  set B : Set (TwoSidedIdeal R) := {I | ¬ G I}
  have hbound : ∀ c ⊆ B, IsChain (· ≤ ·) c → ∃ ub ∈ B, ∀ z ∈ c, z ≤ ub := by
    intro c hcB hchain
    rcases c.eq_empty_or_nonempty with rfl | ⟨I₀, hI₀⟩
    · exact ⟨⊥, h0, by simp⟩
    · refine ⟨chainSup c hchain I₀ hI₀, fun hG => ?_, fun z hz y hy => ?_⟩
      · obtain ⟨I, hI, hGI⟩ := hfin c hchain I₀ hI₀ hG
        exact hcB hI hGI
      · exact mem_chainSup.mpr ⟨z, hz, hy⟩
  obtain ⟨Q, hQB, hQmax⟩ := zorn_le₀ B hbound
  refine ⟨Q, hQB, fun K hK => ?_⟩
  by_contra hGK
  exact hK.not_ge (hQmax hGK hK.le)

/-- For a maximal bad `Q`, every nonzero two-sided ideal of `R ⧸ Q` pulls back to a good ideal. -/
theorem good_comap {G : TwoSidedIdeal R → Prop} {Q : TwoSidedIdeal R}
    (hQ : ∀ K, Q < K → G K) (T : TwoSidedIdeal (R ⧸ Q.asIdeal)) (hT : T ≠ ⊥) :
    G (T.comap (Ideal.Quotient.mk Q.asIdeal)) := by
  apply hQ
  have hle : Q ≤ T.comap (Ideal.Quotient.mk Q.asIdeal) := by
    intro x hx
    rw [TwoSidedIdeal.mem_comap,
      Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr hx)]
    exact T.zero_mem
  refine lt_of_le_of_ne hle fun heq => hT ?_
  ext s
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [TwoSidedIdeal.mem_bot]
  constructor
  · intro hs
    have : r ∈ Q := by rw [heq, TwoSidedIdeal.mem_comap]; exact hs
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr this)
  · intro hs; rw [hs]; exact T.zero_mem

end Zorn

section Glue

variable {S : Type u} [Ring S]

/-- **Peirce gluing across a central idempotent.** -/
theorem glue_mul {e : S} (he : e * e = e) (hc : ∀ s, e * s = s * e) (a b c d : S) :
    (a * e + b * (1 - e)) * (c * e + d * (1 - e)) = a * c * e + b * d * (1 - e) := by
  have h1 : (1 - e) * c = c * (1 - e) := by rw [sub_mul, mul_sub, one_mul, mul_one, hc]
  have h2 : (1 - e) * d = d * (1 - e) := by rw [sub_mul, mul_sub, one_mul, mul_one, hc]
  have k1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have k2 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have k3 : (1 - e) * (1 - e) = 1 - e := by rw [sub_mul, one_mul, k1, sub_zero]
  calc (a * e + b * (1 - e)) * (c * e + d * (1 - e))
      = a * (e * c) * e + a * (e * d) * (1 - e) + b * ((1 - e) * c) * e
        + b * ((1 - e) * d) * (1 - e) := by noncomm_ring
    _ = a * c * (e * e) + a * d * (e * (1 - e)) + b * c * ((1 - e) * e)
        + b * d * ((1 - e) * (1 - e)) := by rw [hc c, hc d, h1, h2]; noncomm_ring
    _ = _ := by rw [he, k1, k2, k3]; simp

/-- The ideal `{s | s e = 0} = S (1 - e)` of a central idempotent `e`. -/
def annIdeal (e : S) (hc : ∀ s, e * s = s * e) : TwoSidedIdeal S :=
  TwoSidedIdeal.mk' {s : S | s * e = 0} (zero_mul e)
    (by intro x y hx hy; simp only [Set.mem_ofPred_eq] at *; rw [add_mul, hx, hy, add_zero])
    (by intro x hx; simp only [Set.mem_ofPred_eq] at *; rw [neg_mul, hx, neg_zero])
    (by intro x y hy; simp only [Set.mem_ofPred_eq] at *; rw [mul_assoc, hy, mul_zero])
    (by intro x y hx; simp only [Set.mem_ofPred_eq] at *; rw [mul_assoc, ← hc, ← mul_assoc, hx,
      zero_mul])

theorem mem_annIdeal {e : S} {hc : ∀ s, e * s = s * e} {s : S} :
    s ∈ annIdeal e hc ↔ s * e = 0 := by simp [annIdeal]

theorem ne_bot_of_mem {T : TwoSidedIdeal S} {s : S} (hs : s ∈ T) (h0 : s ≠ 0) : T ≠ ⊥ := by
  rintro rfl; exact h0 ((TwoSidedIdeal.mem_bot S).mp hs)

end Glue

/-! ## Cleanness -/

section Clean

/-- `x` is clean modulo the two-sided ideal `I`. -/
def CleanMod {R : Type u} [Ring R] (x : R) (I : TwoSidedIdeal R) : Prop :=
  ∃ f w v : R, x - f - w ∈ I ∧ f * f - f ∈ I ∧ w * v - 1 ∈ I ∧ v * w - 1 ∈ I

variable {S : Type u} [Ring S]

theorem cleanMod_of_eq {X f w : S} (hf : IsIdempotentElem f) (hw : IsUnit w) (hX : X = f + w)
    (T : TwoSidedIdeal S) : CleanMod X T := by
  obtain ⟨W, rfl⟩ := hw
  refine ⟨f, W, ↑W⁻¹, ?_, ?_, ?_, ?_⟩
  · rw [hX, sub_sub, sub_self]; exact T.zero_mem
  · rw [hf.eq, sub_self]; exact T.zero_mem
  · rw [W.mul_inv, sub_self]; exact T.zero_mem
  · rw [W.inv_mul, sub_self]; exact T.zero_mem

/-- **Chen 1999, Theorem 1, the ring-theoretic core.**  In an exchange ring `S`, if `X` is clean
modulo every nonzero ideal and every nontrivial indecomposable semiprimitive such `S` is clean,
then `X` is clean. -/
theorem exists_clean_of_good (hS : IsExchange S) (X : S)
    (hgood : ∀ T : TwoSidedIdeal S, T ≠ ⊥ → CleanMod X T)
    (hsimple : Nontrivial S → Ring.jacobson S = ⊥ →
      (∀ e : S, IsIdempotentElem e → (∀ s, e * s = s * e) → e = 0 ∨ e = 1) → IsClean S) :
    ∃ f w : S, IsIdempotentElem f ∧ IsUnit w ∧ X = f + w := by
  by_contra hbad
  -- nontrivial
  have hnt : Nontrivial S := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact hbad ⟨0, 0, IsIdempotentElem.zero, ⟨1, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
  -- zero Jacobson radical
  have hJ : Ring.jacobson S = ⊥ := by
    by_contra hJ
    have hT : (Ring.jacobson S).toTwoSided ≠ ⊥ := by
      intro h0; apply hJ
      ext s
      rw [← Ideal.mem_toTwoSided, h0, TwoSidedIdeal.mem_bot, Submodule.mem_bot]
    obtain ⟨f, w, v, h1, h2, h3, h4⟩ := hgood _ hT
    simp only [Ideal.mem_toTwoSided] at h1 h2 h3 h4
    set mk := Ideal.Quotient.mk (Ring.jacobson S)
    have hmkf : IsIdempotentElem (mk f) := by
      change mk f * mk f = mk f
      rw [← map_mul, Ideal.Quotient.eq]; exact h2
    obtain ⟨e, he, hef⟩ := hS.exists_isIdempotentElem_map_eq mk Ideal.Quotient.mk_surjective hmkf
    have hU : IsUnit (mk w) := by
      refine ⟨⟨mk w, mk v, ?_, ?_⟩, rfl⟩
      · rw [← map_mul, ← map_one mk, Ideal.Quotient.eq]; exact h3
      · rw [← map_mul, ← map_one mk, Ideal.Quotient.eq]; exact h4
    have hXe : mk (X - e) = mk w := by
      rw [map_sub, hef, sub_eq_iff_eq_add, ← map_add, Ideal.Quotient.eq]
      rw [show X - (w + f) = X - f - w by abel]; exact h1
    refine hbad ⟨e, X - e, he, isUnit_of_isUnit_quotient_jacobson S ?_, by abel⟩
    rw [show Ideal.Quotient.mk (Ring.jacobson S) (X - e) = mk (X - e) from rfl, hXe]
    exact hU
  -- indecomposable
  have hind : ∀ e : S, IsIdempotentElem e → (∀ s, e * s = s * e) → e = 0 ∨ e = 1 := by
    intro e he hc
    by_contra hne
    push Not at hne
    have hee : e * e = e := he.eq
    have hc' : ∀ s, (1 - e) * s = s * (1 - e) := fun s => by
      rw [sub_mul, mul_sub, one_mul, mul_one, hc]
    have k2 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, hee, sub_self]
    have k1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hee, sub_self]
    have hT1 : annIdeal e hc ≠ ⊥ :=
      ne_bot_of_mem (mem_annIdeal.mpr k2) (sub_ne_zero.mpr (Ne.symm hne.2))
    have hT2 : annIdeal (1 - e) hc' ≠ ⊥ := ne_bot_of_mem (mem_annIdeal.mpr k1) hne.1
    obtain ⟨f1, w1, v1, a1, a2, a3, a4⟩ := hgood _ hT1
    obtain ⟨f2, w2, v2, b1, b2, b3, b4⟩ := hgood _ hT2
    simp only [mem_annIdeal, sub_mul, one_mul, sub_eq_zero] at a1 a2 a3 a4 b1 b2 b3 b4
    have hg := glue_mul hee hc
    refine hbad ⟨f1 * e + f2 * (1 - e), w1 * e + w2 * (1 - e), ?_, ?_, ?_⟩
    · change _ * _ = _
      rw [hg, a2, b2]
    · refine ⟨⟨w1 * e + w2 * (1 - e), v1 * e + v2 * (1 - e), ?_, ?_⟩, rfl⟩
      · rw [hg, a3, b3]; abel
      · rw [hg, a4, b4]; abel
    · have : X = X * e + X * (1 - e) := by noncomm_ring
      have ha : X * e = f1 * e + w1 * e := by rw [← a1]; abel
      have hb : X * (1 - e) = f2 * (1 - e) + w2 * (1 - e) := by rw [← b1]; abel
      rw [this, ha, hb]; abel
  exact hbad (hsimple hnt hJ hind X)

variable {R : Type u} [Ring R]

/-- **Chen's reduction.**  An exchange ring is clean as soon as each of its nontrivial,
indecomposable, semiprimitive quotients `R ⧸ Q` is clean. -/
theorem isClean_of_quotients (hR : IsExchange R)
    (h : ∀ Q : TwoSidedIdeal R, Nontrivial (R ⧸ Q.asIdeal) →
      Ring.jacobson (R ⧸ Q.asIdeal) = ⊥ →
      (∀ e : R ⧸ Q.asIdeal, IsIdempotentElem e → (∀ s, e * s = s * e) → e = 0 ∨ e = 1) →
      IsClean (R ⧸ Q.asIdeal)) :
    IsClean R := by
  classical
  intro x
  by_contra hx
  have h0 : ¬ CleanMod x ⊥ := by
    rintro ⟨f, w, v, h1, h2, h3, h4⟩
    simp only [TwoSidedIdeal.mem_bot, sub_eq_zero] at h1 h2 h3 h4
    exact hx ⟨f, w, h2, ⟨⟨w, v, h3, h4⟩, rfl⟩, by rw [← h1]; abel⟩
  have hfin : ∀ (c : Set (TwoSidedIdeal R)) (hc : IsChain (· ≤ ·) c) (I₀ : TwoSidedIdeal R)
      (hI₀ : I₀ ∈ c), CleanMod x (chainSup c hc I₀ hI₀) → ∃ I ∈ c, CleanMod x I := by
    rintro c hc I₀ hI₀ ⟨f, w, v, h1, h2, h3, h4⟩
    obtain ⟨I, hI, hall⟩ := exists_mem_chain_finset hc hI₀
      {x - f - w, f * f - f, w * v - 1, v * w - 1} (by simp [h1, h2, h3, h4])
    exact ⟨I, hI, f, w, v, hall _ (by simp), hall _ (by simp), hall _ (by simp),
      hall _ (by simp)⟩
  obtain ⟨Q, hQ, hQmax⟩ := exists_maximal_bad (CleanMod x) h0 hfin
  set π := Ideal.Quotient.mk Q.asIdeal
  have hgood : ∀ T : TwoSidedIdeal (R ⧸ Q.asIdeal), T ≠ ⊥ → CleanMod (π x) T := by
    intro T hT
    obtain ⟨f, w, v, h1, h2, h3, h4⟩ := good_comap hQmax T hT
    simp only [TwoSidedIdeal.mem_comap, map_sub, map_mul, map_one] at h1 h2 h3 h4
    exact ⟨π f, π w, π v, h1, h2, h3, h4⟩
  obtain ⟨F, W, hF, hW, hX⟩ := exists_clean_of_good (hR.surjective π Ideal.Quotient.mk_surjective)
    (π x) hgood (h Q)
  obtain ⟨Wu, rfl⟩ := hW
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective F
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (Wu : R ⧸ Q.asIdeal)
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (↑Wu⁻¹ : R ⧸ Q.asIdeal)
  have mem : ∀ y : R, π y = 0 → y ∈ Q := fun y hy =>
    TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy)
  refine hQ ⟨f, w, v, mem _ ?_, mem _ ?_, mem _ ?_, mem _ ?_⟩
  · rw [map_sub, map_sub, hX, hw]; abel
  · rw [map_sub, map_mul, hF.eq, sub_self]
  · rw [map_sub, map_mul, hw, hv, Wu.mul_inv, map_one, sub_self]
  · rw [map_sub, map_mul, hw, hv, Wu.inv_mul, map_one, sub_self]

end Clean

/-! ## Stable range one -/

section SR

/-- `a + y b` is a unit modulo `I` for some `y`. -/
def SrMod {R : Type u} [Ring R] (a b : R) (I : TwoSidedIdeal R) : Prop :=
  ∃ y v : R, (a + y * b) * v - 1 ∈ I ∧ v * (a + y * b) - 1 ∈ I

variable {S : Type u} [Ring S]

/-- The stable-range-one analogue of `exists_clean_of_good` (no exchange hypothesis needed). -/
theorem exists_unit_of_good (A B : S) (hAB : ∃ X, X * A + B = 1)
    (hgood : ∀ T : TwoSidedIdeal S, T ≠ ⊥ → SrMod A B T)
    (hsimple : Nontrivial S → Ring.jacobson S = ⊥ →
      (∀ e : S, IsIdempotentElem e → (∀ s, e * s = s * e) → e = 0 ∨ e = 1) →
      IsStableRange1 S) :
    ∃ Y : S, IsUnit (A + Y * B) := by
  by_contra hbad
  have hnt : Nontrivial S := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact hbad ⟨0, (1 : Sˣ), Subsingleton.elim _ _⟩
  have hJ : Ring.jacobson S = ⊥ := by
    by_contra hJ
    have hT : (Ring.jacobson S).toTwoSided ≠ ⊥ := by
      intro h0; apply hJ
      ext s
      rw [← Ideal.mem_toTwoSided, h0, TwoSidedIdeal.mem_bot, Submodule.mem_bot]
    obtain ⟨y, v, h1, h2⟩ := hgood _ hT
    simp only [Ideal.mem_toTwoSided] at h1 h2
    set mk := Ideal.Quotient.mk (Ring.jacobson S)
    refine hbad ⟨y, isUnit_of_isUnit_quotient_jacobson S ⟨⟨mk (A + y * B), mk v, ?_, ?_⟩, rfl⟩⟩
    · rw [← map_mul, ← map_one mk, Ideal.Quotient.eq]; exact h1
    · rw [← map_mul, ← map_one mk, Ideal.Quotient.eq]; exact h2
  have hind : ∀ e : S, IsIdempotentElem e → (∀ s, e * s = s * e) → e = 0 ∨ e = 1 := by
    intro e he hc
    by_contra hne
    push Not at hne
    have hee : e * e = e := he.eq
    have hc' : ∀ s, (1 - e) * s = s * (1 - e) := fun s => by
      rw [sub_mul, mul_sub, one_mul, mul_one, hc]
    have k2 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, hee, sub_self]
    have k1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hee, sub_self]
    obtain ⟨y1, v1, a1, a2⟩ := hgood _
      (ne_bot_of_mem (mem_annIdeal (hc := hc) |>.mpr k2) (sub_ne_zero.mpr (Ne.symm hne.2)))
    obtain ⟨y2, v2, b1, b2⟩ := hgood _ (ne_bot_of_mem (mem_annIdeal (hc := hc') |>.mpr k1) hne.1)
    simp only [mem_annIdeal, sub_mul, one_mul, sub_eq_zero] at a1 a2 b1 b2
    have hg := glue_mul hee hc
    have hsplit : ∀ z : S, z = z * e + z * (1 - e) := fun z => by noncomm_ring
    have hZ : A + (y1 * e + y2 * (1 - e)) * B
        = (A + y1 * B) * e + (A + y2 * B) * (1 - e) := by
      have hYB : (y1 * e + y2 * (1 - e)) * B = y1 * B * e + y2 * B * (1 - e) := by
        conv_lhs => rw [hsplit B]
        rw [hg]
      rw [hYB]
      conv_lhs => rw [hsplit A]
      noncomm_ring
    refine hbad ⟨y1 * e + y2 * (1 - e), ⟨⟨_, v1 * e + v2 * (1 - e), ?_, ?_⟩, hZ.symm⟩⟩
    · rw [hg, a1, b1]; abel
    · rw [hg, a2, b2]; abel
  obtain ⟨X, hX⟩ := hAB
  exact hbad (hsimple hnt hJ hind A B X hX)

variable {R : Type u} [Ring R]

/-- **Stable range one reduces to nontrivial indecomposable semiprimitive quotients.** -/
theorem isStableRange1_of_quotients
    (h : ∀ Q : TwoSidedIdeal R, Nontrivial (R ⧸ Q.asIdeal) →
      Ring.jacobson (R ⧸ Q.asIdeal) = ⊥ →
      (∀ e : R ⧸ Q.asIdeal, IsIdempotentElem e → (∀ s, e * s = s * e) → e = 0 ∨ e = 1) →
      IsStableRange1 (R ⧸ Q.asIdeal)) :
    IsStableRange1 R := by
  classical
  intro a b x hx
  by_contra hno
  have h0 : ¬ SrMod a b ⊥ := by
    rintro ⟨y, v, h1, h2⟩
    simp only [TwoSidedIdeal.mem_bot, sub_eq_zero] at h1 h2
    exact hno ⟨y, ⟨⟨_, v, h1, h2⟩, rfl⟩⟩
  have hfin : ∀ (c : Set (TwoSidedIdeal R)) (hc : IsChain (· ≤ ·) c) (I₀ : TwoSidedIdeal R)
      (hI₀ : I₀ ∈ c), SrMod a b (chainSup c hc I₀ hI₀) → ∃ I ∈ c, SrMod a b I := by
    rintro c hc I₀ hI₀ ⟨y, v, h1, h2⟩
    obtain ⟨I, hI, hall⟩ := exists_mem_chain_finset hc hI₀
      {(a + y * b) * v - 1, v * (a + y * b) - 1} (by simp [h1, h2])
    exact ⟨I, hI, y, v, hall _ (by simp), hall _ (by simp)⟩
  obtain ⟨Q, hQ, hQmax⟩ := exists_maximal_bad (SrMod a b) h0 hfin
  set π := Ideal.Quotient.mk Q.asIdeal
  have hgood : ∀ T : TwoSidedIdeal (R ⧸ Q.asIdeal), T ≠ ⊥ → SrMod (π a) (π b) T := by
    intro T hT
    obtain ⟨y, v, h1, h2⟩ := good_comap hQmax T hT
    simp only [TwoSidedIdeal.mem_comap, map_sub, map_mul, map_one, map_add] at h1 h2
    exact ⟨π y, π v, h1, h2⟩
  obtain ⟨Y, U, hU⟩ := exists_unit_of_good (π a) (π b)
    ⟨π x, by rw [← map_mul, ← map_add, hx, map_one]⟩ hgood (h Q)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective Y
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (↑U⁻¹ : R ⧸ Q.asIdeal)
  have mem : ∀ z : R, π z = 0 → z ∈ Q := fun z hz =>
    TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  refine hQ ⟨y, v, mem _ ?_, mem _ ?_⟩
  · rw [map_sub, map_mul, map_add, map_mul, ← hU, hv, U.mul_inv, map_one, sub_self]
  · rw [map_sub, map_mul, map_add, map_mul, ← hU, hv, U.inv_mul, map_one, sub_self]

end SR

/-! ## Exchange rings with zero Jacobson radical are I-rings -/

section IRing

variable {S : Type u} [Ring S]

/-- If `1 + x y` is right invertible for every `y`, then `x ∈ J(S)`. -/
theorem mem_jacobson_of_forall_right_inv {x : S} (h : ∀ y, ∃ z, (1 + x * y) * z = 1) :
    x ∈ Ring.jacobson S := by
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mpr fun y => ?_
  obtain ⟨z, hz⟩ := h y
  have hz' : z = 1 + x * (-(y * z)) := by
    have e : z - (1 + x * (-(y * z))) = (1 + x * y) * z - 1 := by noncomm_ring
    rw [← sub_eq_zero, e, hz, sub_self]
  obtain ⟨w, hw⟩ := h (-(y * z))
  rw [← hz'] at hw
  have hwz : w = 1 + x * y :=
    calc w = (1 + x * y) * z * w := by rw [hz, one_mul]
      _ = 1 + x * y := by rw [mul_assoc, hw, mul_one]
  exact ⟨⟨1 + x * y, z, hz, by rw [← hwz]; exact hw⟩, rfl⟩

/-- **Nicholson 1977, Prop. 1.9 (strong form).**  In an exchange ring with zero Jacobson radical,
every nonzero `x` has a nonzero idempotent of the form `x * t`. -/
theorem exists_idem_of_jacobson_eq_bot (hS : IsExchange S) (hJ : Ring.jacobson S = ⊥) :
    ∀ x : S, x ≠ 0 → ∃ t, IsIdempotentElem (x * t) ∧ x * t ≠ 0 := by
  intro x hx
  have hxJ : x ∉ Ring.jacobson S := by rw [hJ, Submodule.mem_bot]; exact hx
  have : ∃ y, ¬ ∃ z, (1 + x * y) * z = 1 := by
    by_contra hcon
    push Not at hcon
    exact hxJ (mem_jacobson_of_forall_right_inv fun y => by
      by_contra h'; push Not at h'; exact hcon y |>.elim fun z hz => h' z hz)
  obtain ⟨y, hy⟩ := this
  obtain ⟨r, s, hr, hs, hsum⟩ := hS (x * -y) (1 + x * y) (by rw [mul_neg]; abel)
  refine ⟨-y * r, by rw [← mul_assoc]; exact hr, fun h0 => hy ⟨s, ?_⟩⟩
  rw [← mul_assoc] at h0
  rw [h0, zero_add] at hsum
  exact hsum

end IRing

end ChenExchange

end DartLean
