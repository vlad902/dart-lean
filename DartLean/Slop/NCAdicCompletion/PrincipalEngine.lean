module

public import Mathlib.RingTheory.PrincipalIdealDomain
public import DartLean.Slop.NCAdicCompletion.Engines

/-! # A principal-ideal engine for the noncommutative `I`-adic completion

Let `R` be a left principal ideal ring and `I` a two-sided ideal. We give a criterion for
`R̂ = NCAdicCompletion I R` to be a left principal ideal ring
(`isPrincipalIdealRing_of_gradedStab`): every "graded" chain of left ideals
`I ^ (m + 1) ≤ G m ≤ I ^ m` with `I * G m ≤ G (m + 1)` eventually satisfies
`G (m + 1) ≤ I * G m ⊔ I ^ (m + 2)`.

*Proof (direct approximation).* Let `F k = ker (R̂ → R ⧸ Iᵏ)` (`Principal.filt`), so
`F a * F b ⊆ F (a + b)` and `⋂ F k = 0`. For a left ideal `L` of `R̂`, the graded pieces
`G m = {ρ ∈ Iᵐ | ∃ l ∈ L, l - ρ̂ ∈ F (m + 1)}` (`Principal.graded`) satisfy the hypotheses, so they
stabilize from some `N` on. Choose `x ∈ L` whose level-`(N + 1)` value generates the image of `L`
(this uses that `R` is a left PIR). Then by induction on `j`, every `l ∈ L ∩ F (N + j)` is
`r x` modulo `F (N + j + 1)` with `r ∈ F j` (`Principal.approx`); iterating and summing the
convergent series of coefficients gives `l ∈ R̂ x` (`Principal.mem_of_approx`). -/

@[expose] public section

universe u

open Submodule

namespace NCAdicCompletion

namespace Principal

variable {R : Type u} [Ring R] (I : Ideal R)

/-- The filtration `F k = ker (R̂ → R ⧸ Iᵏ)` of the completion. -/
def filt (k : ℕ) : Ideal (NCAdicCompletion I R) := RingHom.ker (evalRingHom I k)

theorem mem_filt {k : ℕ} {y : NCAdicCompletion I R} : y ∈ filt I k ↔ y.val k = 0 := by
  rw [filt, RingHom.mem_ker]
  rfl

theorem filt_anti {j k : ℕ} (hjk : j ≤ k) : filt I k ≤ filt I j := fun y hy ↦ by
  rw [mem_filt] at hy ⊢
  rw [← y.property hjk, hy, map_zero]

theorem mem_filt_zero (y : NCAdicCompletion I R) : y ∈ filt I 0 :=
  (mem_filt I).mpr (eq_zero_level_zero I _)

theorem mul_mem_filt_right {k : ℕ} {y : NCAdicCompletion I R} (hy : y ∈ filt I k)
    (z : NCAdicCompletion I R) : y * z ∈ filt I k := by
  rw [mem_filt] at hy ⊢
  rw [val_mul, hy, zero_mul]

theorem eq_zero_of_forall_mem_filt {y : NCAdicCompletion I R} (h : ∀ k, y ∈ filt I k) :
    y = 0 :=
  ext fun k ↦ (mem_filt I).mp (h k)

variable [I.IsTwoSided]

theorem ofRingHom_mem_filt {k : ℕ} {ρ : R} : ofRingHom I ρ ∈ filt I k ↔ ρ ∈ I ^ k := by
  rw [mem_filt]
  change Ideal.Quotient.mk _ ρ = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, smul_top_eq_pow]

theorem mem_pow_of_mem_filt {a k : ℕ} (hak : a ≤ k) {y : NCAdicCompletion I R}
    (hy : y ∈ filt I a) {p : R} (hp : y.val k = Ideal.Quotient.mk _ p) : p ∈ I ^ a := by
  rw [mem_filt, ← y.property hak, hp] at hy
  rw [← smul_top_eq_pow, ← Ideal.Quotient.eq_zero_iff_mem]
  exact hy

/-- `F 1 * F k ⊆ F (k + 1)` for the image of an element of `I`. -/
theorem ofRingHom_mul_mem_filt {i : R} (hi : i ∈ I) {k : ℕ} {y : NCAdicCompletion I R}
    (hy : y ∈ filt I k) : ofRingHom I i * y ∈ filt I (k + 1) := by
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (y.val (k + 1))
  have hqI := mem_pow_of_mem_filt I (Nat.le_succ k) hy hq.symm
  rw [mem_filt, val_mul, ← hq]
  change Ideal.Quotient.mk _ (i * q) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, smul_top_eq_pow]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [zero_add, Submodule.pow_one]
    exact Ideal.mul_mem_right _ _ hi
  · rw [Submodule.pow_succ' I hk.ne']
    exact Submodule.mul_mem_mul hi hqI

omit [I.IsTwoSided] in
/-- A series `∑ c i` with `c i ∈ F i` converges in `R̂`. -/
theorem exists_sum_limit (c : ℕ → NCAdicCompletion I R) (hc : ∀ i, c i ∈ filt I i) :
    ∃ s, ∀ K, s - ∑ i ∈ Finset.range K, c i ∈ filt I K := by
  have key : ∀ m n, m ≤ n →
      (∑ i ∈ Finset.range n, c i).val m = (∑ i ∈ Finset.range m, c i).val m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      rw [Finset.sum_range_succ, val_add_apply, ih, (mem_filt I).mp (filt_anti I hmn (hc n)),
        add_zero]
  refine ⟨⟨fun k ↦ (∑ i ∈ Finset.range k, c i).val k, fun {m n} hmn ↦
    ((∑ i ∈ Finset.range n, c i).property hmn).trans (key m n hmn)⟩, fun K ↦ ?_⟩
  rw [mem_filt]
  exact sub_self ((∑ i ∈ Finset.range K, c i).val K)

/-- The graded pieces of a left ideal `L` of `R̂`:
`G m = {ρ ∈ Iᵐ | ∃ l ∈ L, l - ρ̂ ∈ F (m + 1)}` (the "leading forms" of degree `m`). -/
def graded (L : Ideal (NCAdicCompletion I R)) (m : ℕ) : Ideal R where
  carrier := {ρ | ρ ∈ I ^ m ∧ ∃ l ∈ L, l - ofRingHom I ρ ∈ filt I (m + 1)}
  add_mem' := by
    rintro a b ⟨ha, l, hl, hla⟩ ⟨hb, l', hl', hlb⟩
    refine ⟨add_mem ha hb, l + l', add_mem hl hl', ?_⟩
    rw [map_add, add_sub_add_comm]
    exact add_mem hla hlb
  zero_mem' := ⟨zero_mem _, 0, zero_mem _, by rw [map_zero, sub_zero]; exact zero_mem _⟩
  smul_mem' := by
    rintro r a ⟨ha, l, hl, hla⟩
    refine ⟨Submodule.smul_mem _ r ha, ofRingHom I r * l, L.mul_mem_left _ hl, ?_⟩
    rw [smul_eq_mul, map_mul, ← mul_sub]
    exact (filt I _).mul_mem_left _ hla

omit [I.IsTwoSided] in
theorem mem_graded {L : Ideal (NCAdicCompletion I R)} {m : ℕ} {ρ : R} :
    ρ ∈ graded I L m ↔ ρ ∈ I ^ m ∧ ∃ l ∈ L, l - ofRingHom I ρ ∈ filt I (m + 1) :=
  Iff.rfl

theorem pow_succ_le_graded (L : Ideal (NCAdicCompletion I R)) (m : ℕ) :
    I ^ (m + 1) ≤ graded I L m := fun ρ hρ ↦
  ⟨Ideal.pow_le_pow_right (Nat.le_succ m) hρ, 0, zero_mem _, by
    rw [zero_sub]; exact neg_mem ((ofRingHom_mem_filt I).mpr hρ)⟩

omit [I.IsTwoSided] in
theorem graded_le_pow (L : Ideal (NCAdicCompletion I R)) (m : ℕ) : graded I L m ≤ I ^ m :=
  fun _ hρ ↦ hρ.1

theorem mul_graded_le (L : Ideal (NCAdicCompletion I R)) (m : ℕ) :
    I * graded I L m ≤ graded I L (m + 1) := by
  refine Submodule.mul_le.mpr fun i hi ρ ⟨hρ, l, hl, hlρ⟩ ↦ ⟨?_, ofRingHom I i * l,
    L.mul_mem_left _ hl, ?_⟩
  · have h := (ofRingHom_mem_filt I).mp
      (ofRingHom_mul_mem_filt I hi ((ofRingHom_mem_filt I (ρ := ρ)).mpr hρ))
    exact h
  · rw [map_mul, ← mul_sub]
    exact ofRingHom_mul_mem_filt I hi hlρ

omit [I.IsTwoSided] in
/-- The image of `L` at level `n` is generated by the level-`n` value of one `x ∈ L`
(this is where `R` being a left principal ideal ring is used). -/
theorem exists_generator [IsPrincipalIdealRing R] (L : Ideal (NCAdicCompletion I R)) (n : ℕ) :
    ∃ x ∈ L, ∀ l ∈ L, ∃ r, l - r * x ∈ filt I n := by
  let K : Ideal R :=
    { carrier := {ρ | ∃ l ∈ L, l.val n = Ideal.Quotient.mk _ ρ}
      add_mem' := by
        rintro a b ⟨l, hl, hla⟩ ⟨l', hl', hlb⟩
        refine ⟨l + l', add_mem hl hl', ?_⟩
        rw [val_add_apply, hla, hlb, map_add]
      zero_mem' := ⟨0, zero_mem _, by rw [map_zero]; rfl⟩
      smul_mem' := by
        rintro r a ⟨l, hl, hla⟩
        refine ⟨ofRingHom I r * l, L.mul_mem_left _ hl, ?_⟩
        rw [val_mul, hla]
        exact (map_mul (Ideal.Quotient.mk _) r a).symm }
  obtain ⟨x, hx, hxK⟩ := (Submodule.IsPrincipal.generator_mem K :
    Submodule.IsPrincipal.generator K ∈ K)
  refine ⟨x, hx, fun l hl ↦ ?_⟩
  obtain ⟨ρ, hρ⟩ := Ideal.Quotient.mk_surjective (l.val n)
  obtain ⟨a, ha⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator K).mp
    (show ρ ∈ K from ⟨l, hl, hρ.symm⟩)
  refine ⟨ofRingHom I a, ?_⟩
  rw [mem_filt, val_sub_apply, val_mul, hxK, ← hρ, ha]
  exact sub_eq_zero.mpr (map_mul (Ideal.Quotient.mk _) a _)

/-- **Approximation step.** If the graded pieces of `L` stabilize from `N` on and `x ∈ L`
generates `L` modulo `F (N + 1)`, then every `l ∈ L ∩ F (N + j)` is `r x` modulo `F (N + j + 1)`
for some `r ∈ F j`. -/
theorem approx (L : Ideal (NCAdicCompletion I R)) (N : ℕ) {x : NCAdicCompletion I R}
    (hgen : ∀ l ∈ L, ∃ r, l - r * x ∈ filt I (N + 1))
    (hstab : ∀ m, N ≤ m → graded I L (m + 1) ≤ I * graded I L m ⊔ I ^ (m + 2)) :
    ∀ j, ∀ l ∈ L, l ∈ filt I (N + j) → ∃ r ∈ filt I j, l - r * x ∈ filt I (N + j + 1) := by
  intro j
  induction j with
  | zero =>
    intro l hl _
    obtain ⟨r, hr⟩ := hgen l hl
    exact ⟨r, mem_filt_zero I r, hr⟩
  | succ j ih =>
    intro l hl hlF
    obtain ⟨ρ, hρ⟩ := Ideal.Quotient.mk_surjective (l.val (N + j + 2))
    have hlρ : l - ofRingHom I ρ ∈ filt I (N + j + 2) := by
      rw [mem_filt, val_sub_apply, ← hρ]
      exact sub_self _
    have hρI : ρ ∈ I ^ (N + j + 1) := by
      rw [← ofRingHom_mem_filt I]
      have h2 := sub_mem hlF (filt_anti I (Nat.le_succ _) hlρ)
      rwa [sub_sub_cancel] at h2
    have hρG : ρ ∈ graded I L (N + j + 1) := ⟨hρI, l, hl, hlρ⟩
    obtain ⟨σ, hσ, τ, hτ, hστ⟩ :=
      Submodule.mem_sup.mp (hstab (N + j) (Nat.le_add_right N j) hρG)
    let Q : NCAdicCompletion I R → Prop :=
      fun y ↦ ∃ r ∈ filt I (j + 1), y - r * x ∈ filt I (N + j + 2)
    have hQF : ∀ y ∈ filt I (N + j + 2), Q y := fun y hy ↦
      ⟨0, zero_mem _, by rwa [zero_mul, sub_zero]⟩
    have hQadd : ∀ y z, Q y → Q z → Q (y + z) := by
      rintro y z ⟨r, hr, hyr⟩ ⟨r', hr', hzr⟩
      refine ⟨r + r', add_mem hr hr', ?_⟩
      rw [add_mul, add_sub_add_comm]
      exact add_mem hyr hzr
    have hQσ : Q (ofRingHom I σ) := by
      refine Submodule.mul_induction_on (C := fun s ↦ Q (ofRingHom I s)) hσ ?_ ?_
      · rintro i hi g ⟨hgI, l', hl', hl'g⟩
        have hl'F : l' ∈ filt I (N + j) := by
          have h := add_mem (filt_anti I (Nat.le_succ _) hl'g) ((ofRingHom_mem_filt I).mpr hgI)
          rwa [sub_add_cancel] at h
        obtain ⟨r', hr', hl'r'⟩ := ih l' hl' hl'F
        refine ⟨ofRingHom I i * r', ofRingHom_mul_mem_filt I hi hr', ?_⟩
        have e : ofRingHom I (i * g) - ofRingHom I i * r' * x =
            ofRingHom I i * (ofRingHom I g - l') + ofRingHom I i * (l' - r' * x) := by
          rw [map_mul]; noncomm_ring
        have hg' : ofRingHom I g - l' ∈ filt I (N + j + 1) := by
          rw [← neg_sub]; exact neg_mem hl'g
        rw [e]
        exact add_mem (ofRingHom_mul_mem_filt I hi hg') (ofRingHom_mul_mem_filt I hi hl'r')
      · intro a b ha hb
        rw [map_add]
        exact hQadd _ _ ha hb
    have hlsplit : l = (l - ofRingHom I ρ) + ofRingHom I σ + ofRingHom I τ := by
      rw [← hστ, map_add]; abel
    have hQl := hQadd _ _ (hQadd _ _ (hQF _ hlρ) hQσ) (hQF _ ((ofRingHom_mem_filt I).mpr hτ))
    rw [← hlsplit] at hQl
    exact hQl

omit [I.IsTwoSided] in
/-- **Summation.** Iterating `approx` and summing the (convergent) coefficients: every `l ∈ L`
is a left multiple of `x`. -/
theorem mem_of_approx (L : Ideal (NCAdicCompletion I R)) (N : ℕ) {x : NCAdicCompletion I R}
    (hx : x ∈ L) (hgen : ∀ l ∈ L, ∃ r, l - r * x ∈ filt I (N + 1))
    (hC : ∀ j, ∀ l ∈ L, l ∈ filt I (N + j) → ∃ r ∈ filt I j, l - r * x ∈ filt I (N + j + 1))
    {l : NCAdicCompletion I R} (hl : l ∈ L) : ∃ r, l = r * x := by
  obtain ⟨r₀, hr₀⟩ := hgen l hl
  have hg : ∀ (j : ℕ) (y : NCAdicCompletion I R), ∃ r, y ∈ L → y ∈ filt I (N + j + 1) →
      r ∈ filt I (j + 1) ∧ y - r * x ∈ filt I (N + j + 2) := by
    intro j y
    by_cases h : y ∈ L ∧ y ∈ filt I (N + j + 1)
    · obtain ⟨r, hr, hyr⟩ := hC (j + 1) y h.1 h.2
      exact ⟨r, fun _ _ ↦ ⟨hr, hyr⟩⟩
    · exact ⟨0, fun h1 h2 ↦ (h ⟨h1, h2⟩).elim⟩
  choose g hg using hg
  let rem : ℕ → NCAdicCompletion I R := fun j ↦
    Nat.rec (l - r₀ * x) (fun j y ↦ y - g j y * x) j
  have hrem : ∀ j, rem j ∈ L ∧ rem j ∈ filt I (N + j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨sub_mem hl (L.mul_mem_left _ hx), hr₀⟩
    | succ j ih => exact ⟨sub_mem ih.1 (L.mul_mem_left _ hx), (hg j (rem j) ih.1 ih.2).2⟩
  obtain ⟨c, hc_def⟩ : ∃ c : ℕ → NCAdicCompletion I R, ∀ j, c j = g j (rem j) :=
    ⟨_, fun _ ↦ rfl⟩
  have hc : ∀ j, c j ∈ filt I j := fun j ↦ by
    rw [hc_def]
    exact filt_anti I (Nat.le_succ j) (hg j (rem j) (hrem j).1 (hrem j).2).1
  have hremeq : ∀ j, rem j = l - (r₀ + ∑ i ∈ Finset.range j, c i) * x := by
    intro j
    induction j with
    | zero => rw [Finset.sum_range_zero, add_zero]; rfl
    | succ j ih =>
      change rem j - g j (rem j) * x = _
      rw [← hc_def, ih, Finset.sum_range_succ]
      noncomm_ring
  obtain ⟨s, hs⟩ := exists_sum_limit I c hc
  refine ⟨r₀ + s, ?_⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_mem_filt I fun j ↦ ?_
  have e : l - (r₀ + s) * x = rem j - (s - ∑ i ∈ Finset.range j, c i) * x := by
    rw [hremeq j]; noncomm_ring
  rw [e]
  exact sub_mem (filt_anti I (by omega) (hrem j).2) (mul_mem_filt_right I (hs j) x)

end Principal

open Principal in
/-- **Principal-ideal engine for `MP_13`.** Let `R` be a left principal ideal ring and `I` a
two-sided ideal such that every graded chain of left ideals `I ^ (m + 1) ≤ G m ≤ I ^ m` with
`I * G m ≤ G (m + 1)` eventually satisfies `G (m + 1) ≤ I * G m ⊔ I ^ (m + 2)`. Then the
`I`-adic completion `R̂` is a left principal ideal ring. -/
theorem isPrincipalIdealRing_of_gradedStab {R : Type*} [Ring R] [IsPrincipalIdealRing R]
    (I : Ideal R) [I.IsTwoSided]
    (hH : ∀ G : ℕ → Ideal R, (∀ m, I ^ (m + 1) ≤ G m) → (∀ m, G m ≤ I ^ m) →
      (∀ m, I * G m ≤ G (m + 1)) → ∃ N, ∀ m, N ≤ m → G (m + 1) ≤ I * G m ⊔ I ^ (m + 2)) :
    IsPrincipalIdealRing (NCAdicCompletion I R) := by
  refine ⟨fun L ↦ ?_⟩
  obtain ⟨N, hN⟩ := hH (graded I L) (pow_succ_le_graded I L) (graded_le_pow I L)
    (mul_graded_le I L)
  obtain ⟨x, hx, hgen⟩ := exists_generator I L (N + 1)
  have hC := approx I L N hgen hN
  refine ⟨x, le_antisymm (fun l hl ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)⟩
  obtain ⟨r, rfl⟩ := mem_of_approx I L N hx hgen hC hl
  exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩

end NCAdicCompletion
