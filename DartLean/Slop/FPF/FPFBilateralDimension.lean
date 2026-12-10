module

public import DartLean.Slop.FPF.FPFKaschFiniteTypes
public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingTheorems.T_120

@[expose] public section

namespace DartLean.FPFBilateralDimension

/-! # Independent two-sided ideals in FPF rings -/

open FPFSocle

variable {R : Type*} [Ring R]

/-- The trace of two disjoint cyclic quotients separates disjoint two-sided ideals. -/
theorem exists_separator (hf : P_79.left R) {I J : Ideal R} (hI : RightClosed I)
    (hJ : RightClosed J) (hdisj : Disjoint I J) :
    ∃ c : R, (∀ x ∈ I, x * c = x) ∧ (∀ x ∈ J, x * c = 0) := by
  classical
  obtain ⟨n, x, a, y, b, ha, hb, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful hf I J
      (fun r hr hs => hdisj.le_bot ⟨by simpa using hr 1, by simpa using hs 1⟩)
  refine ⟨∑ k, y k * b k, ?_, ?_⟩
  · intro z hz
    conv_rhs => rw [← mul_one z, ← hsum]
    simp [Finset.mul_sum, mul_add, ← mul_assoc, fun k => ha k _ (hI z hz (x k))]
  · intro z hz
    simp [Finset.mul_sum, ← mul_assoc, fun k => hb k _ (hJ z hz (y k))]

/-- Infinite independent nonzero two-sided ideals provide biorthogonal elements. -/
theorem exists_dual_family (hf : P_79.left R) {I : ℕ → Ideal R}
    (hI : ∀ i, RightClosed (I i)) (h0 : ∀ i, I i ≠ ⊥) (hind : iSupIndep I) :
    ∃ x c : ℕ → R, (∀ i, x i * c i ≠ 0) ∧ ∀ i j, j ≠ i → x j * c i = 0 := by
  classical
  choose x hx hx0 using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (h0 i)
  have hc : ∀ i, ∃ c : R, (∀ z ∈ I i, z * c = z) ∧
      (∀ j, j ≠ i → ∀ z ∈ I j, z * c = 0) := by
    intro i
    obtain ⟨c, hc, hc'⟩ := exists_separator hf (hI i)
      (rightClosed_iSup fun j => rightClosed_iSup fun _ : j ≠ i => hI j) (hind i)
    exact ⟨c, hc, fun j hji z hz =>
      hc' z (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hji hz))⟩
  choose c hci hcj using hc
  exact ⟨x, c, fun i => by rw [hci i _ (hx i)]; exact hx0 i,
    fun i j hji => hcj i j hji _ (hx j)⟩

/-- Annihilator chain conditions on either side exclude infinite independent
nonzero two-sided ideals in a left FPF ring. -/
theorem not_indep_of_ann (hf : P_79.left R) (hacc : P_89.left R ∨ P_89.right R)
    {I : ℕ → Ideal R} (hI : ∀ i, RightClosed (I i)) (h0 : ∀ i, I i ≠ ⊥) :
    ¬ iSupIndep I := by
  intro hind
  obtain ⟨x, c, hii, hij⟩ := exists_dual_family hf hI h0 hind
  have hmem : ∀ (p : ℕ → Prop) (j : ℕ),
      x j ∈ {a : R | ∀ z ∈ {z | ∃ i, p i ∧ z = c i}, a * z = 0} ↔ ¬ p j := by
    intro p j
    constructor
    · intro h hj
      exact hii j (h _ ⟨j, hj, rfl⟩)
    · rintro hj _ ⟨i, hi, rfl⟩
      exact hij i j fun h => hj (h ▸ hi)
  rcases hacc with h89 | h89
  · obtain ⟨n, hn⟩ := h89 (fun n => {a : R | ∀ z ∈ {z | ∃ i, n < i ∧ z = c i}, a * z = 0})
      (fun n => ⟨_, rfl⟩) (fun n a ha z ⟨i, hi, hz⟩ => ha z ⟨i, by omega, hz⟩)
    have h1 := (hmem (fun i => n + 1 < i) (n + 1)).mpr (by omega)
    exact (hmem (fun i => n < i) (n + 1)).mp (hn h1) (by omega)
  · obtain ⟨n, hn⟩ := T_120.mp h89
      (fun n => {a : R | ∀ z ∈ {z | ∃ i, i < n ∧ z = c i}, a * z = 0})
      (fun n => ⟨_, rfl⟩) (fun n a ha z ⟨i, hi, hz⟩ => ha z ⟨i, by omega, hz⟩)
    have h1 := (hmem (fun i => i < n) n).mpr (by omega)
    exact (hmem (fun i => i < n + 1) n).mp (hn h1) (by omega)

/-- Finitely many left primitive ideals exclude infinite independent nonzero
two-sided ideals in a left FPF ring. -/
theorem not_indep_of_finite_primSet (hf : P_79.left R) (hk : P_81.left R)
    {I : ℕ → Ideal R} (hI : ∀ i, RightClosed (I i)) (h0 : ∀ i, I i ≠ ⊥) :
    ¬ iSupIndep I := by
  classical
  intro hind
  let A (i : ℕ) : Ideal R := {
    carrier := {a | ∀ b ∈ I i, b * a = 0}
    add_mem' ha hb c hc := by rw [mul_add, ha _ hc, hb _ hc, add_zero]
    zero_mem' c _ := mul_zero c
    smul_mem' r a ha b hb := by rw [smul_eq_mul, ← mul_assoc, ha _ (hI i b hb r)] }
  have hA (i : ℕ) : A i ≠ ⊤ := by
    intro h
    have h1 : (1 : R) ∈ A i := h ▸ Submodule.mem_top
    exact h0 i (eq_bot_iff.mpr fun x hx => by simpa using h1 x hx)
  choose M hM hAM using fun i => Ideal.exists_le_maximal (A i) (hA i)
  let P (i : ℕ) : FPFKaschFT.primSet R :=
    ⟨Module.annihilator R (R ⧸ M i), FPFKaschFT.annihilator_mem_primSet hk (hM i)⟩
  have hAP (i : ℕ) : A i ≤ (P i).val := by
    intro a ha
    refine FPFKaschFT.mem_annihilator_quot_iff.mpr fun r => hAM i ?_
    change ∀ x ∈ I i, x * (a * r) = 0
    intro x hx
    rw [← mul_assoc, ha x hx, zero_mul]
  have hPinj : Function.Injective P := by
    intro i j hp
    by_contra hij
    obtain ⟨c, hc, hc'⟩ := exists_separator hf (hI i) (hI j) (hind.pairwiseDisjoint hij)
    have h1 : (1 : R) ∈ M i := by
      have ha : 1 - c ∈ A i := fun z hz => by rw [mul_sub, mul_one, hc z hz, sub_self]
      have hb : c ∈ A j := hc'
      have hbi : c ∈ (P i).val := hp ▸ hAP j hb
      simpa using add_mem (hAM i ha) (FPFKaschFT.annihilator_quot_le (M := M i) hbi)
    exact (hM i).out.1 (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  let := (FPFKaschFT.finite_primSet hf hk).to_subtype
  have hnat : Finite ℕ := Finite.of_injective P hPinj
  exact not_finite ℕ

/-- Opposite-side finite uniform dimension excludes independent bilateral ideals. -/
theorem not_indep_of_P_85_right (h85 : P_85.right R) {I : ℕ → Ideal R}
    (hI : ∀ i, RightClosed (I i)) (h0 : ∀ i, I i ≠ ⊥) : ¬ iSupIndep I := by
  intro hind
  exact h85 ⟨fun n => opIdeal (I n) (hI n),
    fun n hbot => h0 n (by
      ext x
      simpa using congrArg (MulOpposite.op x ∈ ·) hbot),
    iSupIndep_opIdeal I hI hind⟩

end DartLean.FPFBilateralDimension
