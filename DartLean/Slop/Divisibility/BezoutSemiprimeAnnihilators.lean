module

public import DartLean.Slop.Divisibility.BezoutCompressibleHelpers
public import DartLean.Slop.Injectivity.IkedaNakayamaNoetherian
public import DartLean.Slop.PI.PISemiprimeNil
public import DartLean.Slop.RingTheorems.T_118
public import DartLean.Slop.RingTheorems.T_120
public import DartLean.Slop.RingTheorems.T_151
public import Mathlib.LinearAlgebra.Finsupp.Span

@[expose] public section

/-! # Semiprime Bézout rings with both annihilator chain conditions

A minimal stabilized left annihilator among elements of an essential left ideal is zero.
Indeed, a nonnilpotent element in its intersection with the ideal would give a strictly
smaller stabilized annihilator. The Levitzki–Herstein lemma then makes the intersection zero.

In a directly finite left Bézout ring a left regular element generates an essential left ideal.
An infinite independent family of left ideals would give a regular element in an essential
sum, and its finite support would contradict this essentiality.
-/

namespace DartLean.BezoutSemiprimeAnnihilators

universe u

variable {R : Type u} [Ring R]

private theorem exists_pow_stable (hacc : P_89.left R) (y : R) :
    ∃ n : ℕ, ∀ x : R, x * y ^ (n + 2) = 0 → x * y ^ (n + 1) = 0 := by
  let A (n : ℕ) := leftAnnihilator {y ^ (n + 1)}
  obtain ⟨n, hn⟩ := hacc (fun n => A n) (fun n => ⟨_, rfl⟩)
    (fun n => by
      change A n ≤ A (n + 1)
      dsimp [A]
      rw [pow_succ y (n + 1)]
      exact leftAnnihilator_singleton_le_mul_right (y ^ (n + 1)) y)
  exact ⟨n, fun x hx => mem_leftAnnihilator_singleton.mp (hn (mem_leftAnnihilator_singleton.mpr hx))⟩

private theorem eq_zero_of_mul_pow {y : R} {n : ℕ}
    (hn : ∀ x : R, x * y ^ (n + 2) = 0 → x * y ^ (n + 1) = 0) :
    ∀ k x, x * y ^ (n + 1 + k) = 0 → x * y ^ (n + 1) = 0 := by
  intro k
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    apply ih
    have h := hn (x * y ^ k) (by rwa [mul_assoc, ← pow_add,
      show k + (n + 2) = n + 1 + (k + 1) by omega])
    rwa [mul_assoc, ← pow_add, Nat.add_comm k] at h

private theorem exists_regular_in_essential (hs : P_11 R) (hl : P_89.left R) (hr : P_89.right R)
    {E : Ideal R} (hE : IsEssential E) :
    ∃ z ∈ E, ∀ x : R, x * z = 0 → x = 0 := by
  let stable (z : R) := ∀ x : R, x * (z * z) = 0 → x * z = 0
  let ann (z : R) : LeftAnnSets R := ⟨leftAnnihilator {z}, {z}, rfl⟩
  let F : Set (LeftAnnSets R) := {A | ∃ z ∈ E, stable z ∧ A = ann z}
  obtain ⟨_, ⟨z, hzE, hzs, rfl⟩, hmin⟩ :=
    (wellFoundedLT_leftAnnSets (T_120.mp hr)).has_min F
      ⟨ann 0, 0, zero_mem E, fun _ _ => mul_zero _, rfl⟩
  let L := leftAnnihilator {z}
  have hsep {a b : R} (ha : a ∈ Ideal.span {z}) (hb : b ∈ L) (hab : a + b = 0) : a = 0 ∧ b = 0 := by
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have hw : w * (z * z) = 0 := by
      have hbz := mem_leftAnnihilator_singleton.mp hb
      calc w * (z * z) = (w * z + b) * z := by rw [add_mul, hbz, add_zero, mul_assoc]
        _ = 0 := by rw [hab, zero_mul]
    exact ⟨hzs w hw, by simpa [hzs w hw] using hab⟩
  have hnil (a : R) (ha : a ∈ L ⊓ E) : IsNilpotent a := by
    by_contra hna
    obtain ⟨n, hn⟩ := exists_pow_stable hl a
    let y := a ^ (n + 1)
    have hyE : y ∈ E := by rw [show y = a ^ n * a from pow_succ a n]; exact E.mul_mem_left _ ha.2
    have hyL : y ∈ L := by rw [show y = a ^ n * a from pow_succ a n]; exact L.mul_mem_left _ ha.1
    have hyz : y * z = 0 := mem_leftAnnihilator_singleton.mp hyL
    have hys : stable y := fun x hx => eq_zero_of_mul_pow hn (n + 1) x (by
      rwa [pow_add])
    have hyy : y * y ≠ 0 := fun h => hna ⟨2 * (n + 1), by rw [Nat.mul_comm, pow_mul, pow_two]; exact h⟩
    have hx_y (x : R) : x * (z + y) = 0 ↔ x * z = 0 ∧ x * y = 0 := by
      constructor
      · intro hx
        rw [mul_add] at hx
        exact hsep (Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩) (L.mul_mem_left x hyL) hx
      · rintro ⟨hz, hy⟩
        rw [mul_add, hz, hy, zero_add]
    have hsum : stable (z + y) := by
      intro x hx
      have h_exp : x * (z + y) * (z + y) =
          x * (z * z) + (x * z * y + x * (y * y)) := by
        calc _ = x * (z * z) + (x * z * y + x * (y * y)) + x * (y * z) := by noncomm_ring
          _ = _ := by rw [hyz, mul_zero, add_zero]
      rw [← mul_assoc, h_exp] at hx
      have h1 := hsep (a := x * (z * z)) (b := x * z * y + x * (y * y))
        (Ideal.mem_span_singleton'.mpr ⟨x * z, mul_assoc _ _ _⟩)
        (L.add_mem (L.mul_mem_left _ hyL) (by rw [← mul_assoc]; exact L.mul_mem_left _ hyL))
        hx
      have hxz := hzs _ h1.1
      have hxyy : x * (y * y) = 0 := by simpa [hxz] using h1.2
      exact (hx_y _).mpr ⟨hxz, hys _ hxyy⟩
    apply hmin (ann (z + y)) ⟨z + y, E.add_mem hzE hyE, hsum, rfl⟩
    apply lt_of_le_of_ne (show ann (z + y) ≤ ann z from fun x hx =>
      mem_leftAnnihilator_singleton.mpr ((hx_y x).mp (mem_leftAnnihilator_singleton.mp hx)).1)
    intro heq
    have heq' : (leftAnnihilator {z + y} : Set R) = leftAnnihilator {z} := congrArg Subtype.val heq
    have hm : y ∈ leftAnnihilator {z + y} := by
      change y ∈ (leftAnnihilator {z + y} : Set R)
      rw [heq']
      exact hyL
    exact hyy ((hx_y _).mp (mem_leftAnnihilator_singleton.mp hm)).2
  have hbot : L ⊓ E = ⊥ := by
    rw [Submodule.eq_bot_iff]
    exact PISemiprimeNil.eq_zero_of_mul_left_closed_of_acc hs
      (wellFoundedGT_leftAnnihilatorPoset hr) (fun _ hx r => (L ⊓ E).mul_mem_left r hx) hnil
  exact ⟨z, hzE, fun x hx => by
    by_contra hne
    exact hE L (by
      intro hc
      have hm : x ∈ L := mem_leftAnnihilator_singleton.mpr hx
      rw [hc, Submodule.mem_bot] at hm
      exact hne hm)
      (by rwa [inf_comm])⟩

private theorem isEssential_span_of_regular [IsBezout R] [IsDedekindFiniteMonoid R] {z : R}
    (hz : ∀ x : R, x * z = 0 → x = 0) : IsEssential (Ideal.span {z}) := by
  intro K hK hdis
  have hdis' := disjoint_iff.mpr hdis
  obtain ⟨b, hbK, hb0⟩ := (Submodule.ne_bot_iff K).mp hK
  obtain ⟨c, hc⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span ({z, b} : Set R))
    (Submodule.fg_span (Set.toFinite _))).principal
  have hmem : ∀ x, x ∈ Ideal.span ({z, b} : Set R) ↔ ∃ t, t * c = x := by
    intro x
    rw [hc]
    exact Ideal.mem_span_singleton'
  obtain ⟨u, hu⟩ := (hmem z).mp (Ideal.subset_span (by simp))
  obtain ⟨v, hv⟩ := (hmem b).mp (Ideal.subset_span (by simp))
  obtain ⟨a, d, had⟩ := Ideal.mem_span_pair.mp ((hmem c).mpr ⟨1, one_mul _⟩)
  have heq : z - (u * a) * z = (u * d) * b := by
    calc _ = u * c - (u * a) * z := by rw [hu]
      _ = _ := by rw [← had]; noncomm_ring
  have hz0 : z - (u * a) * z = 0 :=
    Submodule.disjoint_def.mp hdis' _ (Ideal.mem_span_singleton'.mpr ⟨1 - u * a, by
      rw [sub_mul, one_mul]⟩) (by rw [heq]; exact K.smul_mem _ hbK)
  have hleft : u * a = 1 := by
    have h := hz (1 - u * a) (by rwa [sub_mul, one_mul])
    exact (sub_eq_zero.mp h).symm
  have hright := mul_eq_one_symm hleft
  have hcz : c = a * z := by rw [← hu, ← mul_assoc, hright, one_mul]
  have hbm : b ∈ Ideal.span ({z} : Set R) := Ideal.mem_span_singleton'.mpr
    ⟨v * a, by rw [mul_assoc, ← hcz, hv]⟩
  exact hb0 (Submodule.disjoint_def.mp hdis' _ hbm hbK)

/-- The semiprime left Bézout ring has finite left uniform dimension. -/
theorem goldie [IsBezout R] (hs : P_11 R) (hl : P_89.left R) (hr : P_89.right R) :
    P_86.left R := by
  let : IsDedekindFiniteMonoid R := T_151 (T_118 (Or.inl hl))
  refine ⟨?_, wellFoundedGT_leftAnnihilatorPoset hl⟩
  rintro ⟨U, hU, hUi⟩
  obtain ⟨C, hC, hEss⟩ := exists_disjoint_sup_essential (⨆ i, U i)
  obtain ⟨z, hz, hz0⟩ := exists_regular_in_essential hs hl hr hEss
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hx
  obtain ⟨i, hi⟩ := Finset.exists_notMem s
  have hsu : (⨆ j ∈ s, U j) ≤ ⨆ j ≠ i, U j :=
    iSup_le fun j => iSup_le fun hj => le_iSup_of_le j
      (le_iSup_of_le (fun h => hi (h ▸ hj)) le_rfl)
  let A : Ideal R := ⨆ j ≠ i, U j
  have hdis : Disjoint (U i) (A ⊔ C) := by
    rw [Submodule.disjoint_def]
    intro a ha h
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp h
    have hAC : A ≤ ⨆ j, U j := iSup_le fun j => iSup_le fun _ => le_iSup U j
    have hc0 : c = 0 := Submodule.disjoint_def.mp hC.symm _ hc (by
      rw [← add_sub_cancel_left b c]
      exact sub_mem ((le_iSup U i) ha) (hAC hb))
    rw [hc0, add_zero] at ha ⊢
    exact Submodule.disjoint_def.mp (hUi i) _ ha hb
  have hspan : Ideal.span {x + y} ≤ A ⊔ C :=
    Ideal.span_le.mpr fun w hw => by
      rw [Set.mem_singleton_iff.mp hw]
      exact Submodule.mem_sup.mpr ⟨x, hsu hs, y, hy, rfl⟩
  exact isEssential_span_of_regular hz0 (U i) (hU i) (disjoint_iff.mp (hdis.symm.mono_left hspan))

end DartLean.BezoutSemiprimeAnnihilators
