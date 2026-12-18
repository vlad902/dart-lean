module

public import DartLean.Slop.RingProperties.P_110.Def
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.NoncommRing
public import DartLean.Slop.FPF.FPFBezoutHull
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.CSContinuous.CSHalving

@[expose] public section

/-! # Triangular families of idempotents in right CS rings

Elementary tools for right CS rings, stated with elements and right ideals
`Submodule Rᵐᵒᵖ R`.

* `RSing a`: the element `a` lies in the right singular ideal.
* `IsClosure K e h`: `h` is an idempotent of `eRe` and `K` is essential in `hR`.
* `TriFam f S`: a triangular family of idempotents. The order is not part of the data: every
  nonempty finite subfamily has a last and a first member. This is a condition of finite
  character, so maximal families come from Zorn's lemma without ordinals.
* `exists_split`, `exists_diag`: compressions of elements outside the right singular ideal.
-/

namespace DartLean.FPFRightCS

universe u

variable {R : Type u} [Ring R]

/-! ## The right singular ideal, elementwise -/

/-- `a` belongs to the right singular ideal: its right annihilator is essential. -/
def RSing (a : R) : Prop := ∀ v : R, v ≠ 0 → ∃ b, v * b ≠ 0 ∧ a * (v * b) = 0

theorem rsing_iff {a : R} : RSing a ↔ MulOpposite.op a ∈ singularIdeal Rᵐᵒᵖ :=
  op_mem_singularIdeal_iff_forall.symm

theorem RSing.zero : RSing (0 : R) := rsing_iff.mpr (zero_mem _)

theorem RSing.add {a b : R} (ha : RSing a) (hb : RSing b) : RSing (a + b) :=
  rsing_iff.mpr (add_mem (rsing_iff.mp ha) (rsing_iff.mp hb))

theorem RSing.mul_left {a : R} (ha : RSing a) (c : R) : RSing (c * a) :=
  rsing_iff.mpr ((singularIdeal Rᵐᵒᵖ).mul_mem_right _ (.op c) (rsing_iff.mp ha))

theorem RSing.mul_right {a : R} (ha : RSing a) (c : R) : RSing (a * c) :=
  rsing_iff.mpr ((singularIdeal Rᵐᵒᵖ).mul_mem_left (.op c) _ (rsing_iff.mp ha))

theorem RSing.sub {a b : R} (ha : RSing a) (hb : RSing b) : RSing (a - b) :=
  rsing_iff.mpr (sub_mem (rsing_iff.mp ha) (rsing_iff.mp hb))

theorem RSing.sum {α : Type*} (s : Finset α) (a : α → R) (h : ∀ i ∈ s, RSing (a i)) :
    RSing (∑ i ∈ s, a i) :=
  Finset.sum_induction a RSing (fun _ _ => RSing.add) RSing.zero h

theorem RSing.eq_zero {e : R} (he : RSing e) (hi : e * e = e) : e = 0 := by
  by_contra h
  obtain ⟨b, hb, hb'⟩ := he e h
  exact hb (by rwa [← mul_assoc, hi] at hb')

/-- Finitely many singular elements are killed by a common multiple. -/
theorem exists_mul_of_forall_rsing {α : Type*} (s : Finset α) (c : α → R)
    (h : ∀ i ∈ s, RSing (c i)) {v : R} (hv : v ≠ 0) :
    ∃ b, v * b ≠ 0 ∧ ∀ i ∈ s, c i * (v * b) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simpa using hv, by simp⟩
  | insert a s ha ih =>
    obtain ⟨b, hb, hs⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨d, hd, had⟩ := h a (Finset.mem_insert_self a s) _ hb
    refine ⟨b * d, by rwa [← mul_assoc], fun i hi => ?_⟩
    rw [← mul_assoc v]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact had
    · rw [← mul_assoc, hs i hi, zero_mul]

/-- Cancelling a left factor that is injective on `hR` preserves singularity. -/
theorem RSing.of_mul {r h w : R} (hr : ∀ b, h * b = b → r * b = 0 → b = 0) (hw : h * w = w)
    (hs : RSing (r * w)) : RSing w := by
  intro v hv
  obtain ⟨b, hb, h0⟩ := hs v hv
  exact ⟨b, hb, hr _ (by rw [← mul_assoc, hw]) (by rw [← mul_assoc, h0])⟩

/-! ## Closures of right ideals -/

/-- `h` is an idempotent of `eRe` and the right ideal `K` is essential in `hR`. -/
structure IsClosure (K : Submodule Rᵐᵒᵖ R) (e h : R) : Prop where
  idem : h * h = h
  left : e * h = h
  right : h * e = h
  fix : ∀ k ∈ K, h * k = k
  ess : ∀ v, h * v = v → v ≠ 0 → ∃ b, v * b ≠ 0 ∧ v * b ∈ K

theorem mul_mem_right {K : Submodule Rᵐᵒᵖ R} {k : R} (hk : k ∈ K) (b : R) : k * b ∈ K :=
  K.smul_mem (MulOpposite.op b) hk

private theorem exists_closure_one (hcs : P_110.right R) (K : Submodule Rᵐᵒᵖ R) :
    ∃ g : R, g * g = g ∧ (∀ k ∈ K, g * k = k) ∧
      ∀ v, g * v = v → v ≠ 0 → ∃ b, v * b ≠ 0 ∧ v * b ∈ K := by
  let I : Ideal Rᵐᵒᵖ :=
    { carrier := {x | x.unop ∈ K}
      add_mem' := fun ha hb => K.add_mem ha hb
      zero_mem' := K.zero_mem
      smul_mem' := fun c x hx => mul_mem_right hx c.unop }
  obtain ⟨d, hd, hI⟩ := exists_idem_isEssentialIn (isCSRing_of_P_110 hcs) I
  have hfix (x : Rᵐᵒᵖ) := TauCeti.mem_span_singleton_iff_mul_eq_self hd (x := x)
  refine ⟨d.unop, congrArg MulOpposite.unop hd.eq,
    fun k hk => congrArg MulOpposite.unop ((hfix (.op k)).mp (hI.le hk)), fun v hv hv0 => ?_⟩
  obtain ⟨r, hr, hrI⟩ := exists_smul_mem_of_isEssentialIn hI
    ((hfix (.op v)).mpr (MulOpposite.unop_injective hv))
    (fun h => hv0 (MulOpposite.op_injective h))
  exact ⟨r.unop, fun h => hr (MulOpposite.unop_injective h), hrI⟩

/-- In a right CS ring every right ideal inside `eR` has a closure inside `eR`. -/
theorem exists_closure (hcs : P_110.right R) {e : R} (he : e * e = e) (K : Submodule Rᵐᵒᵖ R)
    (hK : ∀ k ∈ K, e * k = k) : ∃ h, IsClosure K e h := by
  let C : Submodule Rᵐᵒᵖ R := Submodule.span Rᵐᵒᵖ {1 - e}
  have hC (k : R) (hk : k ∈ C) : e * k = 0 := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hk
    change e * ((1 - e) * c.unop) = 0
    rw [← mul_assoc, mul_sub, mul_one, he, sub_self, zero_mul]
  obtain ⟨g, hg, hgK, hgess⟩ := exists_closure_one hcs (K ⊔ C)
  have hge : g * e = g - 1 + e := by
    have h := hgK (1 - e) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    rw [mul_sub, mul_one] at h
    rw [← sub_sub_cancel g (g * e), h]
    abel
  have hgeg : g * (e * g) = e * g := by
    rw [← mul_assoc, hge, add_mul, sub_mul, hg, one_mul, sub_self, zero_add]
  have hh : e * g * e * (e * g) = e * g := by
    rw [mul_assoc (e * g), ← mul_assoc e, he, mul_assoc, hgeg, ← mul_assoc, he]
  refine ⟨e * g * e, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc (e * g * e), hh]
  · rw [← mul_assoc, ← mul_assoc, he]
  · rw [mul_assoc, he]
  · intro k hk
    rw [mul_assoc, hK k hk, mul_assoc, hgK k (Submodule.mem_sup_left hk), hK k hk]
  · intro v hv hv0
    have hev : e * v = v := by rw [← hv, ← mul_assoc, ← mul_assoc, ← mul_assoc, he]
    have hgv : g * v = v := by
      rw [← hv, mul_assoc (e * g), ← mul_assoc g, hgeg]
    obtain ⟨b, hb, hbK⟩ := hgess v hgv hv0
    refine ⟨b, hb, ?_⟩
    obtain ⟨k, hk, c, hc, hkc⟩ := Submodule.mem_sup.mp hbK
    have h := congrArg (e * ·) hkc
    simp only [mul_add, hK k hk, hC c hc, add_zero, ← mul_assoc, hev] at h
    rwa [← h]

/-! ## Triangular families -/

/-- A triangular family of idempotents: every nonempty finite subfamily has a last member
(killing the others from the left) and a first member (killed by the others). -/
structure TriFam {I : Type*} (f : I → R) (S : Set I) : Prop where
  idem : ∀ a ∈ S, f a * f a = f a
  last : ∀ J : Finset I, ↑J ⊆ S → J.Nonempty → ∃ a ∈ J, ∀ b ∈ J, b ≠ a → f a * f b = 0
  first : ∀ J : Finset I, ↑J ⊆ S → J.Nonempty → ∃ b ∈ J, ∀ a ∈ J, a ≠ b → f a * f b = 0

section Tri

variable {I : Type*} {f : I → R} {S : Set I}

theorem TriFam.insert_of (h : TriFam f S) {p : I} (hp : f p * f p = f p)
    (hpS : ∀ a ∈ S, f p * f a = 0) : TriFam f (insert p S) := by
  classical
  have hsub (J : Finset I) (hJ : ↑J ⊆ insert p S) (a : I) (ha : a ∈ J) (hap : a ≠ p) : a ∈ S :=
    (hJ ha).resolve_left hap
  refine ⟨?_, fun J hJ hne => ?_, fun J hJ hne => ?_⟩
  · rintro a (rfl | ha)
    · exact hp
    · exact h.idem a ha
  · by_cases hpJ : p ∈ J
    · exact ⟨p, hpJ, fun b hb hbp => hpS b (hsub J hJ b hb hbp)⟩
    · exact h.last J (fun a ha => hsub J hJ a ha fun e => hpJ (e ▸ ha)) hne
  · by_cases hpJ : (J.erase p).Nonempty
    · obtain ⟨b, hb, hbJ⟩ := h.first (J.erase p) (fun a ha => hsub J hJ a
        (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)) hpJ
      have hbS := hsub J hJ b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
      refine ⟨b, Finset.mem_of_mem_erase hb, fun a ha hab => ?_⟩
      by_cases hap : a = p
      · rw [hap]; exact hpS b hbS
      · exact hbJ a (Finset.mem_erase.mpr ⟨hap, ha⟩) hab
    · obtain ⟨b, hb⟩ := hne
      have hall (a : I) (ha : a ∈ J) : a = p := by
        by_contra hap
        exact hpJ ⟨a, Finset.mem_erase.mpr ⟨hap, ha⟩⟩
      exact ⟨b, hb, fun a ha hab => (hab ((hall a ha).trans (hall b hb).symm)).elim⟩

theorem TriFam.sUnion {c : Set (Set I)} (hc : IsChain (· ⊆ ·) c) (h : ∀ s ∈ c, TriFam f s) :
    TriFam f (⋃₀ c) := by
  have key (J : Finset I) (hJ : ↑J ⊆ ⋃₀ c) (hne : J.Nonempty) : ∃ s ∈ c, ↑J ⊆ s := by
    obtain ⟨a, ha⟩ := hne
    obtain ⟨s, hs, -⟩ := hJ ha
    exact hc.directedOn.exists_mem_subset_of_finite_of_subset_sUnion ⟨s, hs⟩ J.finite_toSet hJ
  refine ⟨fun a ⟨s, hs, ha⟩ => (h s hs).idem a ha, fun J hJ hne => ?_, fun J hJ hne => ?_⟩
  · obtain ⟨s, hs, hJs⟩ := key J hJ hne
    exact (h s hs).last J hJs hne
  · obtain ⟨s, hs, hJs⟩ := key J hJ hne
    exact (h s hs).first J hJs hne

/-- Maximal index sets for a pair of triangular families with a side condition. -/
theorem exists_maximal_triFam (f g : I → R) (P : I → Prop) :
    ∃ S : Set I, TriFam f S ∧ TriFam g S ∧ (∀ a ∈ S, P a) ∧
      ∀ p, P p → f p * f p = f p → g p * g p = g p → (∀ a ∈ S, f p * f a = 0) →
        (∀ a ∈ S, g p * g a = 0) → p ∈ S := by
  obtain ⟨S, hS⟩ := zorn_subset {S : Set I | TriFam f S ∧ TriFam g S ∧ ∀ a ∈ S, P a}
    (fun c hc hch => ⟨⋃₀ c, ⟨TriFam.sUnion hch fun s hs => (hc hs).1,
      TriFam.sUnion hch fun s hs => (hc hs).2.1,
      fun a ⟨s, hs, ha⟩ => (hc hs).2.2 a ha⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩)
  refine ⟨S, hS.prop.1, hS.prop.2.1, hS.prop.2.2, fun p hP hf hg hfS hgS => ?_⟩
  refine hS.le_of_ge (y := insert p S) ⟨hS.prop.1.insert_of hf hfS, hS.prop.2.1.insert_of hg hgS, ?_⟩
    (Set.subset_insert p S) (Set.mem_insert p S)
  rintro a (rfl | ha)
  · exact hP
  · exact hS.prop.2.2 a ha

theorem TriFam.sum_eq_zero (h : TriFam f S) (s : I → R) {v : R} (n : ℕ) :
    ∀ J : Finset I, J.card = n → ↑J ⊆ S → v = ∑ a ∈ J, f a * s a →
      (∀ a ∈ J, f a * v = 0) → v = 0 := by
  classical
  induction n with
  | zero =>
    intro J hJ _ hv _
    rw [hv, Finset.card_eq_zero.mp hJ, Finset.sum_empty]
  | succ n ih =>
    intro J hJ hJS hv h0
    obtain ⟨a, ha, hab⟩ := h.last J hJS (Finset.card_pos.mp (by omega))
    have h1 : f a * v = f a * s a := by
      rw [hv, Finset.mul_sum, Finset.sum_eq_single_of_mem a ha
        (fun b hb hba => by rw [← mul_assoc, hab b hb hba, zero_mul]),
        ← mul_assoc, h.idem a (hJS ha)]
    refine ih (J.erase a) (by rw [Finset.card_erase_of_mem ha, hJ]; rfl)
      (fun b hb => hJS (Finset.mem_of_mem_erase hb)) ?_
      (fun b hb => h0 b (Finset.mem_of_mem_erase hb))
    rw [← Finset.add_sum_erase J _ ha, ← h1, h0 a ha, zero_add] at hv
    exact hv

/-- A left combination of a triangular family that is killed on the right by its members has
zero terms. -/
theorem TriFam.terms_eq_zero (h : TriFam f S) (s : I → R) (n : ℕ) :
    ∀ J : Finset I, J.card = n → ↑J ⊆ S → (∀ b ∈ J, (∑ a ∈ J, s a * f a) * f b = 0) →
      ∀ a ∈ J, s a * f a = 0 := by
  classical
  induction n with
  | zero =>
    intro J hJ _ _ a ha
    rw [Finset.card_eq_zero.mp hJ] at ha
    exact absurd ha (Finset.notMem_empty a)
  | succ n ih =>
    intro J hJ hJS h0 a ha
    obtain ⟨b, hb, hba⟩ := h.first J hJS (Finset.card_pos.mp (by omega))
    have h1 : s b * f b = 0 := by
      have := h0 b hb
      rwa [Finset.sum_mul, Finset.sum_eq_single_of_mem b hb
        (fun c hc hcb => by rw [mul_assoc, hba c hc hcb, mul_zero]),
        mul_assoc, h.idem b (hJS hb)] at this
    by_cases hab : a = b
    · rw [hab, h1]
    refine ih (J.erase b) (by rw [Finset.card_erase_of_mem hb, hJ]; rfl)
      (fun c hc => hJS (Finset.mem_of_mem_erase hc)) (fun c hc => ?_) a
      (Finset.mem_erase.mpr ⟨hab, ha⟩)
    have := h0 c (Finset.mem_of_mem_erase hc)
    rwa [← Finset.add_sum_erase J _ hb, h1, zero_add] at this

theorem exists_sum_of_mem_span {v : R} (hv : v ∈ Submodule.span Rᵐᵒᵖ (f '' S)) :
    ∃ (J : Finset I) (s : I → R), ↑J ⊆ S ∧ v = ∑ a ∈ J, f a * s a := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination _).mp hv
  exact ⟨l.support, fun a => (l a).unop, (Finsupp.mem_supported _ _).mp hl, rfl⟩

theorem subset_fix {K : Submodule Rᵐᵒᵖ R} {e : R} {T : Set R} (hK : K = Submodule.span Rᵐᵒᵖ T)
    (hT : ∀ k ∈ T, e * k = k) : ∀ k ∈ K, e * k = k := by
  subst hK
  intro k hk
  induction hk using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, hx, hy]
  | smul c x _ hx =>
    change e * (x * c.unop) = x * c.unop
    rw [← mul_assoc, hx]

/-- The closure of a family of principal right ideals in `eR`. -/
theorem exists_closure_span (hcs : P_110.right R) {e : R} (he : e * e = e)
    (hS : ∀ a ∈ S, e * f a = f a) : ∃ h, IsClosure (Submodule.span Rᵐᵒᵖ (f '' S)) e h :=
  exists_closure hcs he _ (subset_fix rfl (by rintro _ ⟨a, ha, rfl⟩; exact hS a ha))

theorem IsClosure.fix_apply {e h : R} (hh : IsClosure (Submodule.span Rᵐᵒᵖ (f '' S)) e h)
    {a : I} (ha : a ∈ S) : h * f a = f a :=
  hh.fix _ (Submodule.subset_span ⟨a, ha, rfl⟩)

/-- The members of a triangular family separate the elements of its closure. -/
theorem TriFam.eq_zero (h : TriFam f S) {e H : R}
    (hH : IsClosure (Submodule.span Rᵐᵒᵖ (f '' S)) e H) {v : R} (hv : H * v = v)
    (h0 : ∀ a ∈ S, f a * v = 0) : v = 0 := by
  by_contra hne
  obtain ⟨b, hb, hbK⟩ := hH.ess v hv hne
  obtain ⟨J, s, hJ, hs⟩ := exists_sum_of_mem_span hbK
  exact hb (h.sum_eq_zero s _ J rfl hJ hs fun a ha => by
    rw [← mul_assoc, h0 a (hJ ha), zero_mul])

/-- Singularity in the closure of a triangular family is detected by its members, however
many there are. -/
theorem TriFam.rsing (h : TriFam f S) {e H : R}
    (hH : IsClosure (Submodule.span Rᵐᵒᵖ (f '' S)) e H) {d : R} (hd : H * d = d)
    (h0 : ∀ a ∈ S, RSing (f a * d)) : RSing d := by
  classical
  intro v hv
  by_cases hdv : d * v = 0
  · exact ⟨1, by simpa using hv, by simpa using hdv⟩
  obtain ⟨b, hb, hbK⟩ := hH.ess (d * v) (by rw [← mul_assoc, hd]) hdv
  obtain ⟨J, s, hJ, hs⟩ := exists_sum_of_mem_span hbK
  have hvb : v * b ≠ 0 := fun h => hb (by rw [mul_assoc, h, mul_zero])
  obtain ⟨c, hc, hcJ⟩ := exists_mul_of_forall_rsing J (fun a => f a * d)
    (fun a ha => h0 a (hJ ha)) hvb
  refine ⟨b * c, by rwa [← mul_assoc], ?_⟩
  rw [← mul_assoc v]
  refine h.sum_eq_zero (fun a => s a * c) _ J rfl hJ ?_ fun a ha => ?_
  · rw [← mul_assoc, ← mul_assoc, hs, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
  · rw [← mul_assoc]; exact hcJ a ha

end Tri

/-! ## Compressing nonsingular elements -/

/-- Splitting an element of `fRf` outside the right singular ideal. -/
theorem exists_split (hcs : P_110.right R) {f s : R} (hf : f * f = f) (hfs : f * s = s)
    (hsf : s * f = s) (hs : ¬ RSing s) :
    ∃ k p : R, k * k = k ∧ f * k = k ∧ k * f = k ∧ p * p = p ∧ f * p = p ∧ p * f = p ∧
      p ≠ 0 ∧ k * s = k * s * p ∧ ∀ b, p * b = b → k * s * b = 0 → b = 0 := by
  let K₁ : Submodule Rᵐᵒᵖ R :=
    { carrier := {x | s * x = 0 ∧ f * x = x}
      add_mem' := fun ha hb => ⟨by rw [mul_add, ha.1, hb.1, add_zero], by rw [mul_add, ha.2, hb.2]⟩
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        change s * (x * c.unop) = 0 ∧ f * (x * c.unop) = x * c.unop
        rw [← mul_assoc, ← mul_assoc, hx.1, hx.2, zero_mul]; exact ⟨rfl, rfl⟩ }
  obtain ⟨ρ, hρ⟩ := exists_closure hcs hf K₁ fun k hk => hk.2
  obtain ⟨μ, hμ⟩ := exists_closure hcs hf (Submodule.span Rᵐᵒᵖ {s * ρ})
    (subset_fix rfl (by rintro _ rfl; rw [← mul_assoc, hfs]))
  have hμρ : μ * (s * ρ) = s * ρ := hμ.fix _ (Submodule.mem_span_singleton_self _)
  have hsρ : RSing (s * ρ) := by
    intro v hv
    by_cases hρv : ρ * v = 0
    · exact ⟨1, by simpa using hv, by rw [mul_one, mul_assoc, hρv, mul_zero]⟩
    · obtain ⟨b, hb, hbK⟩ := hρ.ess (ρ * v) (by rw [← mul_assoc, hρ.idem]) hρv
      refine ⟨b, fun h => hb (by rw [mul_assoc, h, mul_zero]), ?_⟩
      rw [mul_assoc, ← mul_assoc ρ]
      exact hbK.1
  refine ⟨f - μ, f - ρ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sub_mul, mul_sub, mul_sub, hf, hμ.left, hμ.right, hμ.idem]; abel
  · rw [mul_sub, hf, hμ.left]
  · rw [sub_mul, hf, hμ.right]
  · rw [sub_mul, mul_sub, mul_sub, hf, hρ.left, hρ.right, hρ.idem]; abel
  · rw [mul_sub, hf, hρ.left]
  · rw [sub_mul, hf, hρ.right]
  · intro h
    rw [← sub_eq_zero.mp h, hsf] at hsρ
    exact hs hsρ
  · have h : (f - μ) * s * ρ = 0 := by
      rw [mul_assoc, sub_mul, hμρ, ← mul_assoc, hfs, sub_self]
    rw [mul_sub, h, sub_zero, mul_assoc, hsf]
  · intro b hb hkb
    have hfb : f * b = b := by rw [← hb, ← mul_assoc, mul_sub, hf, hρ.left]
    have hρb : ρ * b = 0 := by rw [sub_mul, hfb] at hb; simpa using hb
    have hsb : s * b = 0 := by
      by_contra hne
      have hμs : μ * (s * b) = s * b := by
        rw [mul_assoc, sub_mul, ← mul_assoc f, hfs] at hkb
        exact (sub_eq_zero.mp hkb).symm
      obtain ⟨c, hc, hcK⟩ := hμ.ess _ hμs hne
      obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp hcK
      change s * ρ * x.unop = s * b * c at hx
      have hK : b * c - ρ * x.unop ∈ K₁ := by
        constructor
        · rw [mul_sub, ← mul_assoc, ← mul_assoc, hx, sub_self]
        · rw [mul_sub, ← mul_assoc, ← mul_assoc, hfb, hρ.left]
      have h := hρ.fix _ hK
      rw [mul_sub, ← mul_assoc, hρb, zero_mul, ← mul_assoc, hρ.idem, zero_sub] at h
      have hbc : b * c = 0 := by
        have h2 := eq_add_of_sub_eq h.symm
        rwa [neg_add_cancel] at h2
      exact hc (by rw [mul_assoc, hbc, mul_zero])
    have h := hρ.fix b ⟨hsb, hfb⟩
    rwa [hρb, eq_comm] at h

/-- If a nonzero idempotent `p` is a finite sum modulo the right singular ideal, one of the
summands is injective on `p'R` after compression to some nonzero idempotent `p' ∈ pRp`. -/
theorem exists_diag (hcs : P_110.right R) {α : Type*} (s : α → R) (T : Finset α) :
    ∀ p : R, p * p = p → p ≠ 0 → RSing (p - ∑ l ∈ T, p * s l * p) →
      ∃ q : R, q * q = q ∧ p * q = q ∧ q * p = q ∧ q ≠ 0 ∧
        ∃ l ∈ T, ∀ b, q * b = b → q * s l * b = 0 → b = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro p hp hp0 h
    exact (hp0 (RSing.eq_zero (by simpa using h) hp)).elim
  | insert l T hl ih =>
    intro p hp hp0 h
    by_cases hinj : ∀ b, p * b = b → p * s l * b = 0 → b = 0
    · exact ⟨p, hp, hp, hp, hp0, l, Finset.mem_insert_self l T, hinj⟩
    push Not at hinj
    obtain ⟨a, hpa, hla, ha⟩ := hinj
    obtain ⟨q, hq⟩ := exists_closure hcs hp (Submodule.span Rᵐᵒᵖ {a})
      (subset_fix rfl (by rintro _ rfl; exact hpa))
    have hqa : q * a = a := hq.fix a (Submodule.mem_span_singleton_self a)
    have hq0 : q ≠ 0 := fun h => ha (by rw [← hqa, h, zero_mul])
    have hsing : RSing (p * s l * q) := by
      intro v hv
      by_cases hqv : q * v = 0
      · exact ⟨1, by simpa using hv, by rw [mul_one, mul_assoc, hqv, mul_zero]⟩
      · obtain ⟨b, hb, hbK⟩ := hq.ess (q * v) (by rw [← mul_assoc, hq.idem]) hqv
        obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp hbK
        change a * x.unop = q * v * b at hx
        refine ⟨b, fun h => hb (by rw [mul_assoc, h, mul_zero]), ?_⟩
        rw [mul_assoc, ← mul_assoc q, ← hx, ← mul_assoc, hla, zero_mul]
    have hrec : RSing (q - ∑ t ∈ T, q * s t * q) := by
      have h1 := ((h.mul_left q).mul_right q).add (hsing.mul_left q)
      convert h1 using 1
      rw [Finset.sum_insert hl, mul_sub, sub_mul, hq.right, hq.idem, mul_add, add_mul,
        Finset.mul_sum, Finset.sum_mul]
      have h2 (t : α) : q * (p * s t * p) * q = q * s t * q := by
        rw [show q * (p * s t * p) * q = q * p * s t * (p * q) by noncomm_ring, hq.right, hq.left]
      have h3 : q * (p * s l * q) = q * s l * q := by
        rw [← mul_assoc, ← mul_assoc, hq.right]
      simp only [h2, h3]
      abel
    obtain ⟨q', h1, h2, h3, h4, t, ht, h5⟩ := ih q hq.idem hq0 hrec
    exact ⟨q', h1, by rw [← h2, ← mul_assoc, hq.left], by rw [← h3, mul_assoc, hq.right],
      h4, t, Finset.mem_insert_of_mem ht, h5⟩

end DartLean.FPFRightCS

/-! # Central supports in the hull quotient of a left FPF ring

Let `E` be an injective hull of `R` as a left module and `Q = End E / J(End E)`. The class of
right multiplication by `a` is `cl a`; the map `cl` reverses products.

* `Cov x z`: a central element killing `x` kills `z`. This replaces pointwise statements on
  the Pierce spectrum of `Q`.
* `exists_patch`: finitely many elements `β (cl sᵢ) δ` are covered by one `β (cl r) δ`.
* `exists_full`: an idempotent `g ∈ R` generates its central support in `Q`, with
  coefficients in `R`.
* `eq_zero_of_abelian`: over an abelian class, an endomorphism of full support is injective.
* `isEssential_of_right_annihilator`: a left ideal with zero right annihilator is essential.
* `exists_glue`: a vector of `E` with prescribed rows along a triangular family.
-/

namespace DartLean.FPFRightCS

open MulOpposite FPFHullTrace

universe u

/-! ## Coverings and abelian elements in a ring -/

section Ring

variable {S : Type u} [Ring S]

/-- Every central element that kills `x` kills `z`. -/
def Cov (x z : S) : Prop := ∀ t ∈ Set.center S, t * x = 0 → t * z = 0

theorem Cov.trans {x y z : S} (h : Cov x y) (h' : Cov y z) : Cov x z :=
  fun t ht hx => h' t ht (h t ht hx)

theorem center_comm {t : S} (ht : t ∈ Set.center S) (x : S) : x * t = t * x :=
  Semigroup.mem_center_iff.mp ht x

theorem mul_eq_zero_of_mem_span {t x c : S} (ht : t ∈ Set.center S) (h : t * x = 0)
    (hc : c ∈ TwoSidedIdeal.span {x}) : t * c = 0 := by
  obtain ⟨n, p, q, rfl⟩ := TwoSidedSpan.exists_sum_of_mem_span hc
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← center_comm ht, mul_assoc (p i), h, mul_zero, zero_mul]

/-- The annihilator form of an abelian element: `a p x = 0` implies `a p S p x = 0`. -/
def Ab (p : S) : Prop := ∀ x a, a * p * x = 0 → ∀ b, a * p * b * p * x = 0

theorem Ab.of_factor {ε p α β : S} (h : Ab ε) (hp : p = α * ε * β) : Ab p := by
  subst hp
  intro x a hax b
  have := h (β * x) (a * α) (by rw [← hax]; noncomm_ring) (β * b * α)
  rw [← this]; noncomm_ring

theorem ab_of_isAbelianIdem (hreg : IsVonNeumannRegular S) {e : S} (he : IsIdempotentElem e)
    (hab : IsAbelianIdem e) : Ab e := by
  intro x a hax b
  obtain ⟨y, hy⟩ := hreg (a * e)
  have hee : a * e * e = a * e := by rw [mul_assoc, he.eq]
  let i := e * y * (a * e)
  have hi : IsIdempotentElem i := by
    change e * y * (a * e) * (e * y * (a * e)) = e * y * (a * e)
    calc _ = e * y * (a * e * e * y * (a * e)) := by noncomm_ring
      _ = _ := by rw [hee, ← hy]
  have hei : e * i = i := by change e * (e * y * (a * e)) = _; rw [← mul_assoc e (e * y), ← mul_assoc e e, he.eq]
  have hie : i * e = i := by change e * y * (a * e) * e = _; rw [mul_assoc, hee]
  have hai : a * e * i = a * e := by
    change a * e * (e * y * (a * e)) = _
    rw [← mul_assoc _ (e * y), ← mul_assoc _ e y, hee, ← hy]
  have hix : i * x = 0 := by
    change e * y * (a * e) * x = 0
    rw [mul_assoc, hax, mul_zero]
  calc a * e * b * e * x = a * e * i * b * e * x := by rw [hai]
    _ = a * e * (i * e) * b * e * x := by rw [hie, hai]
    _ = a * e * (i * (e * b * e)) * x := by noncomm_ring
    _ = a * e * (e * b * e) * (i * x) := by rw [hab i hi hei hie b]; noncomm_ring
    _ = 0 := by rw [hix, mul_zero]

theorem Ab.unop {e : Sᵐᵒᵖ} (h : Ab e) : Ab e.unop := by
  intro x a hax b
  have h1 : op x * e * op a = 0 := unop_injective (by simpa [mul_assoc] using hax)
  have := congrArg MulOpposite.unop (h _ _ h1 (op b))
  simpa [mul_assoc] using this

end Ring

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]

local notation "A" => Module.End R E
local notation "Q" => (A ⧸ QCNonIBN.singularIdeal R E)
local notation "π" => Ideal.Quotient.mk (QCNonIBN.singularIdeal R E)

variable {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)

/-- The class of right multiplication by `a` in the hull quotient. -/
noncomputable def cl (a : R) : Q := multiplierClass hι (op a)

theorem cl_mul (a b : R) : cl hι (a * b) = cl hι b * cl hι a := by
  rw [cl, op_mul, map_mul]; rfl

theorem cl_add (a b : R) : cl hι (a + b) = cl hι a + cl hι b := by
  rw [cl, op_add, map_add]; rfl

theorem cl_one : cl hι (1 : R) = 1 := by rw [cl, op_one, map_one]

theorem cl_sum {α : Type*} (s : Finset α) (f : α → R) :
    cl hι (∑ i ∈ s, f i) = ∑ i ∈ s, cl hι (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, cl, op_zero, map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cl_add, ih]

omit hι in
theorem map_iota (f : A) (r : R) : f (ι r) = r • f (ι 1) := by
  rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]

include hι

theorem class_eq_of_one {f g : A} (h : f (ι 1) = g (ι 1)) : π f = π g :=
  eq_class_of_agree hι fun r => by rw [map_iota, h, ← map_iota]

theorem class_eq_cl {f : A} {a : R} (h : f (ι 1) = ι a) : π f = cl hι a :=
  eq_multiplierClass_of_apply hι h

theorem class_eq_of_essential {f g : A} {D : Ideal R} (hD : IsEssential D)
    (h : ∀ r ∈ D, f (ι r) = g (ι r)) : π f = π g := by
  refine Ideal.Quotient.eq.mpr (QCNonIBN.mem_singularIdeal.mpr
    (isEssential_of_forall_exists_smul fun x hx => ?_))
  obtain ⟨r, hr, a, ha⟩ := exists_smul_mem_of_isEssentialIn
    (isEssentialIn_top_iff.mpr hι.essential_range) (Submodule.mem_top : x ∈ ⊤) hx
  obtain ⟨s, hs, hsD⟩ := exists_smul_mem_of_isEssentialIn (isEssentialIn_top_iff.mpr hD)
    (Submodule.mem_top : a ∈ ⊤) (fun h => hr (by rw [← ha, h, map_zero]))
  have hsr : (s * r) • x = ι (s • a) := by rw [mul_smul, ← ha, map_smul]
  refine ⟨s * r, ?_, ?_⟩
  · rw [hsr]
    exact fun h => hs (hι.injective_map (by rw [h, map_zero]))
  · rw [hsr, LinearMap.mem_ker, LinearMap.sub_apply, h _ hsD, sub_self]

theorem exists_support (h79 : P_79.left R) (x : Q) :
    ∃ c : Q, c ∈ Set.center Q ∧ IsIdempotentElem c ∧ c * x = x ∧ c ∈ TwoSidedIdeal.span {x} := by
  obtain ⟨c, h1, h2, h3, h4⟩ := exists_central_support hι h79 x
  exact ⟨c, h2, h1, h3, h4⟩

/-- Central idempotents of the hull quotient are classes of elements of `R`. -/
theorem exists_cl_eq (h79 : P_79.left R) {c : Q} (hc : c ∈ Set.center Q)
    (hci : IsIdempotentElem c) : ∃ a : R, cl hι a = c := by
  obtain ⟨a, ha⟩ := center_idempotent_mem_range hι h79 hci hc
  exact ⟨a.unop, ha⟩

/-- For `x` there is `a ∈ R` of central class such that `x + (cl a) y` covers `x` and `y`. -/
theorem exists_central_patch (h79 : P_79.left R) (x : Q) :
    ∃ a : R, cl hι a ∈ Set.center Q ∧
      ∀ y : Q, Cov (x + cl hι a * y) x ∧ Cov (x + cl hι a * y) y := by
  obtain ⟨c, hc, hci, hcx, hcs⟩ := exists_support hι h79 x
  have hc' : 1 - c ∈ Set.center Q := (Subring.center Q).sub_mem (Subring.center Q).one_mem hc
  obtain ⟨a, ha⟩ := exists_cl_eq hι h79 hc' hci.one_sub
  refine ⟨a, ha ▸ hc', fun y => ?_⟩
  rw [ha]
  have key : ∀ t ∈ Set.center Q, t * (x + (1 - c) * y) = 0 → t * x = 0 ∧ t * y = 0 := by
    intro t ht h
    have h1 : t * x = 0 := by
      have h2 := congrArg (c * ·) h
      simp only [mul_zero] at h2
      rw [← h2]
      calc t * x = t * (c * x) := by rw [hcx]
        _ = t * (c * x + (c - c * c) * y) := by rw [hci.eq, sub_self, zero_mul, add_zero]
        _ = t * c * (x + (1 - c) * y) := by noncomm_ring
        _ = c * (t * (x + (1 - c) * y)) := by rw [center_comm hc, mul_assoc]
    refine ⟨h1, ?_⟩
    have h3 := mul_eq_zero_of_mem_span ht h1 hcs
    rw [mul_add, h1, zero_add, ← mul_assoc, mul_sub, mul_one, h3, sub_zero] at h
    exact h
  exact ⟨fun t ht h => (key t ht h).1, fun t ht h => (key t ht h).2⟩

/-- Finitely many elements `β (cl sᵢ) δ` are covered by a single one of the same form. -/
theorem exists_patch (h79 : P_79.left R) {α : Type*} (T : Finset α) (s : α → R) (β δ : Q) :
    ∃ r : R, ∀ i ∈ T, Cov (β * cl hι r * δ) (β * cl hι (s i) * δ) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert l T _ ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨a, ha, hcov⟩ := exists_central_patch hι h79 (β * cl hι (s l) * δ)
    have h := hcov (β * cl hι r * δ)
    have e : β * cl hι (s l + r * a) * δ =
        β * cl hι (s l) * δ + cl hι a * (β * cl hι r * δ) := by
      rw [cl_add, cl_mul, ← mul_assoc, ← mul_assoc, ← center_comm ha β]
      noncomm_ring
    refine ⟨s l + r * a, fun i hi => ?_⟩
    rw [e]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h.1
    · exact h.2.trans (hr i hi)

omit hι in
/-- An idempotent endomorphism onto an injective hull of a submodule. -/
theorem exists_projection (hE : Module.Injective R E) (N : Submodule R E) :
    ∃ P : A, IsIdempotentElem P ∧ (∀ x ∈ N, P x = x) ∧ IsEssentialIn N (LinearMap.range P) := by
  obtain ⟨D, hND, -, ⟨D', hD⟩, -⟩ := exists_isCompl_isEssentialIn_of_injective hE N
  have hfix (x : E) (hx : x ∈ D) : (D.projection D' hD : A) x = x :=
    Submodule.projection_apply_of_mem_left hD hx
  have hmem (x : E) : (D.projection D' hD : A) x ∈ D := by simp
  refine ⟨D.projection D' hD, ?_, fun x hx => hfix x (hND.le hx), ?_⟩
  · ext x
    exact hfix _ (hmem x)
  · convert hND
    refine le_antisymm ?_ fun x hx => ⟨x, hfix x hx⟩
    rintro _ ⟨x, rfl⟩
    exact hmem x

/-- An idempotent of `R` generates its central support, with coefficients in `R`. -/
theorem exists_full (h79 : P_79.left R) {g : R} (hg : g * g = g) {c : Q}
    (hc : c ∈ Set.center Q) (hci : IsIdempotentElem c) (hcg : c ∈ TwoSidedIdeal.span {cl hι g}) :
    ∃ (n : ℕ) (s z : Fin n → R), c = ∑ i, cl hι (z i) * cl hι g * cl hι (s i) * c := by
  obtain ⟨C₀, hC₀⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨C, hC, hCc⟩ := InjectiveEndQuotient.lift_idempotent hι.injective_module C₀
    (by rw [hC₀]; exact hci)
  rw [hC₀] at hCc
  let L₁ : Ideal R := LinearMap.ker (LinearMap.mulRight R g)
  let L₂ : Ideal R := LinearMap.ker ((C - 1) ∘ₗ ι)
  have hL₁ (a : R) : a ∈ L₁ ↔ a * g = 0 := by simp [L₁]
  have hL₂ (a : R) : a ∈ L₂ ↔ C (ι a) = ι a := by simp [L₂, sub_eq_zero]
  have hfaith : ∀ r : R, (∀ s, r * s ∈ L₁) → (∀ s, r * s ∈ L₂) → r = 0 := by
    intro r h1 h2
    let I : Ideal R := Submodule.span R (Set.range fun s => r * s)
    obtain ⟨P, hP, hPI, hPess⟩ := exists_projection hι.injective_module (Submodule.map ι I)
    have hI1 (a : R) (ha : a ∈ I) (s : R) : a * s * g = 0 := by
      induction ha using Submodule.span_induction with
      | mem x hx => obtain ⟨t, rfl⟩ := hx; rw [mul_assoc r]; exact (hL₁ _).mp (h1 _)
      | zero => simp
      | add x y _ _ hx hy => rw [add_mul, add_mul, hx, hy, add_zero]
      | smul b x _ hx => rw [smul_eq_mul, mul_assoc b, mul_assoc b, hx, mul_zero]
    have hI2 : I ≤ L₂ := Submodule.span_le.mpr (by rintro _ ⟨s, rfl⟩; exact h2 s)
    have hD : IsEssential ((Submodule.map ι I).comap (P ∘ₗ ι)) :=
      isEssential_comap_of_isEssentialIn _ hPess fun x => LinearMap.mem_range_self P _
    obtain ⟨d, hd, -, hdp, hds⟩ := exists_support hι h79 (π P)
    let T : Ideal Qᵐᵒᵖ :=
      { carrier := {x | cl hι g * x.unop = 0}
        add_mem' := fun {a b} ha hb => by
          change cl hι g * (a.unop + b.unop) = 0
          rw [mul_add, show _ = _ from ha, show _ = _ from hb, add_zero]
        zero_mem' := by simp
        smul_mem' := fun b x hx => by
          change cl hι g * (x.unop * b.unop) = 0
          rw [← mul_assoc, show _ = _ from hx, zero_mul] }
    have hdT : cl hι g * d = 0 := central_mem_right_ideal hι h79 T (q := π P) (fun s => by
      change cl hι g * (cl hι s.unop * π P) = 0
      rw [← mul_assoc, ← cl_mul, ← map_zero π]
      change π (multiplier hι _) * π P = _
      rw [← map_mul]
      refine class_eq_of_essential hι hD fun t ht => ?_
      obtain ⟨a, ha, hat⟩ := ht
      change multiplier hι _ (P (ι t)) = 0
      rw [show P (ι t) = ι a from hat.symm, multiplier_apply, unop_op, ← mul_assoc,
        hI1 a ha, map_zero]) hd hds
    have hdc : d * c = 0 :=
      mul_eq_zero_of_mem_span hd (by rw [← center_comm hd, hdT]) hcg
    have hcP : c * π P = π P := by
      rw [← hCc, ← map_mul]
      refine class_eq_of_essential hι hD fun t ht => ?_
      obtain ⟨a, ha, hat⟩ := ht
      change C (P (ι t)) = P (ι t)
      rw [show P (ι t) = ι a from hat.symm]
      exact (hL₂ a).mp (hI2 ha)
    have hP0 : π P = 0 := by
      rw [← hcP, ← hdp, ← mul_assoc, center_comm hd, hdc, zero_mul]
    have hr : P (ι r) = ι r :=
      hPI _ ⟨r, Submodule.subset_span ⟨1, mul_one r⟩, rfl⟩
    by_contra hr0
    refine InjectiveEndQuotient.nonzero_of_proj hP (fun h => hr0 (hι.injective_map ?_)) hP0
    have : P (ι r) ∈ LinearMap.range P := LinearMap.mem_range_self P _
    rw [h, Submodule.mem_bot, hr] at this
    rw [this, map_zero]
  obtain ⟨n, s₁, z₁, s₂, z₂, h1, h2, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful h79 L₁ L₂ hfaith
  refine ⟨n, s₁, z₁, ?_⟩
  have hz1 (i : Fin n) : cl hι (z₁ i) * cl hι g = cl hι (z₁ i) := by
    have h := h1 i (1 - g) ((hL₁ _).mpr (by rw [sub_mul, one_mul, hg, sub_self]))
    rw [sub_mul, one_mul, sub_eq_zero] at h
    rw [← cl_mul, ← h]
  have hz2 (i : Fin n) : cl hι (z₂ i) * c = 0 := by
    rw [← hCc, ← map_zero π]
    change π (multiplier hι _) * _ = _
    rw [← map_mul]
    refine class_eq_of_essential hι
      (essential_comap (C ∘ₗ ι) hι.essential_range) fun t ht => ?_
    obtain ⟨a, ha⟩ := ht
    change ι a = C (ι t) at ha
    change multiplier hι _ (C (ι t)) = 0
    rw [← ha, multiplier_apply, unop_op, h2 i a, map_zero]
    rw [hL₂, ha]
    exact congrArg (fun f : A => f (ι t)) hC.eq
  calc c = cl hι 1 * c := by rw [cl_one, one_mul]
    _ = ∑ i, (cl hι (z₁ i) * cl hι (s₁ i) + cl hι (z₂ i) * cl hι (s₂ i)) * c := by
      rw [← hsum, cl_sum, Finset.sum_mul]
      simp only [cl_add, cl_mul]
    _ = _ := Finset.sum_congr rfl fun i _ => by
      rw [add_mul, mul_assoc (cl hι (z₂ i)), center_comm hc (cl hι (s₂ i)), ← mul_assoc (cl hι (z₂ i)),
        hz2, zero_mul, add_zero, hz1]

/-- For `u ∈ gR` some `u r g` covers `u`. -/
theorem exists_cov_right (h79 : P_79.left R) {g u : R} (hg : g * g = g) (hu : g * u = u) :
    ∃ r, Cov (cl hι (u * r * g)) (cl hι u) := by
  obtain ⟨c, hc, hci, hcx, hcs⟩ := exists_support hι h79 (cl hι g)
  obtain ⟨n, s, z, h⟩ := exists_full hι h79 hg hc hci hcs
  obtain ⟨r, hr⟩ := exists_patch hι h79 Finset.univ s (cl hι g) (cl hι u)
  refine ⟨r, fun t ht h0 => ?_⟩
  have hcu : c * cl hι u = cl hι u := by
    rw [← hu, cl_mul, ← mul_assoc, ← center_comm hc, mul_assoc, hcx]
  rw [cl_mul, cl_mul, ← mul_assoc (cl hι g)] at h0
  rw [← hcu, h, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 := hr i (Finset.mem_univ i) t ht h0
  rw [mul_assoc _ c, hcu, show t * (cl hι (z i) * cl hι g * cl hι (s i) * cl hι u) =
    t * cl hι (z i) * (cl hι g * cl hι (s i) * cl hι u) by noncomm_ring,
    ← center_comm ht, mul_assoc, h1, mul_zero]

/-- For a class `y`, some `y (cl r) (cl g)` covers the part of `y` in the support of `g`. -/
theorem exists_cov_left (h79 : P_79.left R) {g : R} (hg : g * g = g) (y : Q) {c : Q}
    (hc : c ∈ Set.center Q) (hci : IsIdempotentElem c) (hcg : c ∈ TwoSidedIdeal.span {cl hι g}) :
    ∃ r, Cov (y * cl hι r * cl hι g) (y * c) := by
  obtain ⟨n, s, z, h⟩ := exists_full hι h79 hg hc hci hcg
  obtain ⟨r, hr⟩ := exists_patch hι h79 Finset.univ z y (cl hι g)
  refine ⟨r, fun t ht h0 => ?_⟩
  rw [h, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show t * (y * (cl hι (z i) * cl hι g * cl hι (s i) * c)) =
    t * (y * cl hι (z i) * cl hι g) * (cl hι (s i) * c) by noncomm_ring,
    hr i (Finset.mem_univ i) t ht h0, zero_mul]

/-- Over an abelian class, an endomorphism whose class has full central support is injective
on the fixed vectors. -/
theorem eq_zero_of_abelian (h79 : P_79.left R) {P Φ : A} (hP : π P * π P = π P)
    (hab : Ab (π P)) (hcov : Cov (π Φ * π P) (π P)) {e : E} (h1 : P e = e) (h2 : Φ e = 0) :
    e = 0 := by
  obtain ⟨r, hr⟩ := InjectiveEndQuotient.regular hι.injective_module (π Φ * π P)
  obtain ⟨c, hc, hci, hcx, hcs⟩ := exists_support hι h79 (π Φ * π P)
  have hcP : c * π P = π P := by
    have h := hcov (1 - c) ((Subring.center Q).sub_mem (Subring.center Q).one_mem hc)
      (by rw [sub_mul, one_mul, hcx, sub_self])
    rw [sub_mul, one_mul, sub_eq_zero] at h
    exact h.symm
  let x : Q := π P - π P * r * (π Φ * π P)
  have hΦx : π Φ * π P * x = 0 := by
    change π Φ * π P * (π P - π P * r * (π Φ * π P)) = 0
    rw [mul_sub, mul_assoc (π Φ), hP]
    rw [show π Φ * π P * (π P * r * (π Φ * π P)) = π Φ * (π P * π P) * r * (π Φ * π P) by
      noncomm_ring, hP, ← hr, sub_self]
  have hPx : π P * x = x := by
    change π P * (π P - π P * r * (π Φ * π P)) = _
    rw [mul_sub, hP, ← mul_assoc _ (π P * r), ← mul_assoc _ (π P) r, hP]
  have hx : x = 0 := by
    have hcx' : c * x = x := by rw [← hPx, ← mul_assoc, hcP]
    rw [← hcx']
    obtain ⟨n, p, q, hpq⟩ := TwoSidedSpan.exists_sum_of_mem_span hcs
    rw [hpq, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hab x (π Φ) hΦx (q i)
    rw [mul_assoc _ (π P) x, hPx] at this
    rw [mul_assoc (p i), mul_assoc (p i), this, mul_zero]
  obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective r
  have hker : P - P * r' * (Φ * P) ∈ QCNonIBN.singularIdeal R E := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa only [map_sub, map_mul] using hx
  by_contra he
  obtain ⟨s, hs, hsk⟩ := exists_smul_mem_of_isEssentialIn
    (isEssentialIn_top_iff.mpr (QCNonIBN.mem_singularIdeal.mp hker))
    (Submodule.mem_top : e ∈ ⊤) he
  apply hs
  have h3 : P (s • e) - P (r' (Φ (P (s • e)))) = 0 := hsk
  rwa [map_smul, h1, map_smul, h2, smul_zero, map_zero, map_zero, sub_zero] at h3

/-! ## Vectors of the hull -/

/-- A vector of the hull can be moved into `R` together with `1`. -/
theorem exists_embed (h79 : P_79.left R) (x : E) :
    ∃ (F : A) (r u : R), Function.Injective F ∧ IsUnit F ∧ F (ι 1) = ι r ∧ F x = ι u := by
  obtain ⟨F, hF, ⟨r, hr⟩, ⟨u, hu⟩⟩ := FPFBezoutHull.exists_unit_preserving hι h79 x
  exact ⟨F, r, u, ((Module.End.isUnit_iff F).mp hF).1, hF, hr.symm, hu.symm⟩

omit hι in
theorem exists_extend (hE : Module.Injective R E) {P M : Type u} [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M] (f : P →ₗ[R] M) (g : P →ₗ[R] E)
    (h : ∀ x, f x = 0 → g x = 0) : ∃ ψ : M →ₗ[R] E, ∀ x, ψ (f x) = g x := by
  obtain ⟨ψ, hψ⟩ := hE.out ((LinearMap.ker f).liftQ f le_rfl)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    ((LinearMap.ker f).liftQ g h)
  exact ⟨ψ, fun x => hψ (Submodule.Quotient.mk x)⟩

omit hι in
/-- Send a vector to a vector of the hull with larger annihilator. -/
theorem exists_map (hE : Module.Injective R E) {M : Type u} [AddCommGroup M] [Module R M]
    (m : M) (y : E) (h : ∀ r : R, r • m = 0 → r • y = 0) : ∃ ψ : M →ₗ[R] E, ψ m = y := by
  obtain ⟨ψ, hψ⟩ := exists_extend hE (LinearMap.toSpanSingleton R M m)
    (LinearMap.toSpanSingleton R E y) h
  exact ⟨ψ, by simpa using hψ 1⟩

/-- Over a left FPF ring a left ideal with zero right annihilator is essential. -/
theorem isEssential_of_right_annihilator (h79 : P_79.left R) {C : Ideal R}
    (h : ∀ v, (∀ a ∈ C, a * v = 0) → v = 0) : IsEssential C := by
  refine isEssential_of_forall_exists_mul fun b hb => ?_
  by_contra hn
  push Not at hn
  obtain ⟨ψ, hψ⟩ := exists_map hι.injective_module (Submodule.Quotient.mk b : R ⧸ C) (ι b)
    (fun r hr => by
      rw [← map_smul, smul_eq_mul]
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hr
      by_contra h0
      exact hn r (fun h => h0 (by rw [h, map_zero])) hr)
  obtain ⟨F, r, u, hF, -, -, hu⟩ := exists_embed hι h79 (ψ (Submodule.Quotient.mk 1))
  have hmk (a : R) : F (ψ (Submodule.Quotient.mk a)) = ι (a * u) := by
    rw [← smul_eq_mul, map_smul, ← hu, ← map_smul, ← map_smul, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, mul_one]
  have hu0 : u = 0 := h u fun a ha => hι.injective_map (by
    rw [← hmk, (Submodule.Quotient.mk_eq_zero C).mpr ha, map_zero, map_zero, map_zero])
  have := hmk b
  rw [hu0, mul_zero, map_zero, hψ, ← map_zero F] at this
  exact hb (hι.injective_map (by rw [hF this, map_zero]))

omit hι in
/-- Along a triangular family with closure `H` there is a vector with prescribed rows. -/
theorem exists_glue (hE : Module.Injective R E) {I : Type u} {f : I → R} {S : Set I}
    (hf : TriFam f S) {e H : R} (hH : IsClosure (Submodule.span Rᵐᵒᵖ (f '' S)) e H)
    (y : I → E) (hy : ∀ a ∈ S, f a • y a = y a) :
    ∃ z : E, H • z = z ∧ ∀ a ∈ S, f a • z = y a := by
  classical
  let φ : (S →₀ R) →ₗ[R] R := Finsupp.lsum ℕ fun a : S => LinearMap.toSpanSingleton R R (f a * H)
  let γ : (S →₀ R) →ₗ[R] E := Finsupp.lsum ℕ fun a : S => LinearMap.toSpanSingleton R E (y a)
  have hφ (l : S →₀ R) : φ l = ∑ a ∈ l.support, l a * (f a * H) := by
    simp [φ, Finsupp.sum]
  have hγ (l : S →₀ R) : γ l = ∑ a ∈ l.support, l a • y a := by
    simp [γ, Finsupp.sum]
  obtain ⟨ψ, hψ⟩ := exists_extend hE φ γ (fun l hl => by
    rw [hφ] at hl
    rw [hγ]
    let s : I → R := fun a => if h : a ∈ S then l ⟨a, h⟩ else 0
    have hs (a : S) : s a = l a := by simp [s]
    let J := l.support.map (Function.Embedding.subtype _)
    have hJS : ↑J ⊆ S := by
      intro a ha
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp ha
      exact b.property
    have hsum : (∑ a ∈ J, s a * f a) * H = 0 := by
      rw [Finset.sum_map, Finset.sum_mul, ← hl]
      exact Finset.sum_congr rfl fun a _ => by
        change s a * f a * H = _
        rw [hs, mul_assoc]
    have h := hf.terms_eq_zero s _ J rfl hJS (fun b hb => by
      rw [← hH.fix_apply (hJS hb), ← mul_assoc, hsum, zero_mul])
    refine Finset.sum_eq_zero fun a ha => ?_
    have h1 := h a (Finset.mem_map_of_mem _ ha)
    rw [hs] at h1
    rw [← hy a a.property, ← mul_smul, h1, zero_smul])
  have hψ1 (r : R) : ψ r = r • ψ 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  refine ⟨H • ψ 1, by rw [← mul_smul, hH.idem], fun a ha => ?_⟩
  have h := hψ (Finsupp.single ⟨a, ha⟩ 1)
  have h1 : φ (Finsupp.single ⟨a, ha⟩ 1) = f a * H := by simp [φ]
  have h2 : γ (Finsupp.single ⟨a, ha⟩ 1) = y a := by simp [γ]
  rwa [h1, h2, hψ1, mul_smul] at h

end DartLean.FPFRightCS
