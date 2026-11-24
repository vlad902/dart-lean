module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Finite.List
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-! # Length bounds for finitely supported geometric matrix series

Let `C` and `A` be matrices over the free algebra `K⟨E⟩` on a finite alphabet, where the entries
of `C` have no constant term. The partial sums of `∑ₘ CᵐA` agree on each word once the
truncation is long enough. This file shows that when these stable coefficients vanish on all
long words, they vanish on every word of length at least an explicit state count.

The proof uses left quotients `∂ₑ`. On states `(P, Q)`, representing the series `P(∑ₘ Cᵐ)A + Q`,
a letter acts by `(P, Q) ↦ (∂ₑP + P(0)·∂ₑC, ∂ₑQ + P(0)·∂ₑA)`. The coefficient of a word is the
constant term after reading the word (`coeff_geomSeries_eq_out`). The states reached from
`(1, 0)` stay in the finite-dimensional space of matrices of bounded degree. Spans of states
reached by long words form a descending chain whose terms satisfy `Vₙ₊₁ = ∑ₑ ∂ₑVₙ`.
One equality in this chain makes all later terms equal, so the chain stabilizes within its
dimension (`out_runWord_eq_zero`). This is the linear representation of a rational series,
cf. Berstel–Reutenauer, *Noncommutative rational series with applications*, Ch. 1.
-/

namespace DartLean.R163UGP

open Module

/-! ### Descending spans of reachable states -/

section Stabilization

variable {K Q X E ι : Type*} [Field K] [AddCommGroup Q] [Module K Q] [AddCommGroup X]
  [Module K X] (L : E → Q →ₗ[K] Q) (v : ι → Q)

/-- Run the transition maps along a word, first letter first. -/
def runWord : List E → Q →ₗ[K] Q
  | [] => LinearMap.id
  | e :: w => runWord w ∘ₗ L e

@[simp] lemma runWord_nil (q : Q) : runWord L [] q = q := rfl

@[simp] lemma runWord_cons (e : E) (w : List E) (q : Q) :
    runWord L (e :: w) q = runWord L w (L e q) := rfl

lemma runWord_append_singleton (w : List E) (e : E) (q : Q) :
    runWord L (w ++ [e]) q = L e (runWord L w q) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (L a q)

/-- The span of the states reached from the initial states along words of length `≥ n`. -/
def tailSpan (n : ℕ) : Submodule K Q :=
  Submodule.span K {q | ∃ i w, n ≤ w.length ∧ runWord L w (v i) = q}

lemma tailSpan_anti {m n : ℕ} (h : m ≤ n) : tailSpan L v n ≤ tailSpan L v m :=
  Submodule.span_mono fun _ ⟨i, w, hw, hq⟩ => ⟨i, w, h.trans hw, hq⟩

lemma tailSpan_succ (n : ℕ) : tailSpan L v (n + 1) = ⨆ e, (tailSpan L v n).map (L e) := by
  apply le_antisymm
  · rw [tailSpan, Submodule.span_le]
    rintro q ⟨i, w, hw, rfl⟩
    rcases List.eq_nil_or_concat' w with rfl | ⟨u, e, rfl⟩
    · simp at hw
    rw [runWord_append_singleton]
    refine Submodule.mem_iSup_of_mem e (Submodule.mem_map_of_mem
      (Submodule.subset_span ⟨i, u, ?_, rfl⟩))
    simp only [List.length_append, List.length_singleton] at hw
    omega
  · refine iSup_le fun e => ?_
    rw [tailSpan, Submodule.map_span_le]
    rintro q ⟨i, w, hw, rfl⟩
    exact Submodule.subset_span ⟨i, w ++ [e], by simp; omega, runWord_append_singleton L w e _⟩

lemma tailSpan_eq_of_eq {n : ℕ} (h : tailSpan L v n = tailSpan L v (n + 1)) :
    ∀ m, n ≤ m → tailSpan L v m = tailSpan L v n := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [tailSpan_succ, ih, ← tailSpan_succ, ← h]

lemma exists_tailSpan_eq (W : Submodule K Q) [FiniteDimensional K W]
    (hW : tailSpan L v 0 ≤ W) : ∃ n ≤ finrank K W, tailSpan L v n = tailSpan L v (n + 1) := by
  by_contra hcon
  push Not at hcon
  have hle (n : ℕ) : tailSpan L v n ≤ W := (tailSpan_anti L v (Nat.zero_le n)).trans hW
  have hfin (n : ℕ) : FiniteDimensional K (tailSpan L v n) :=
    Submodule.finiteDimensional_of_le (hle n)
  have key : ∀ n ≤ finrank K W + 1, finrank K (tailSpan L v n) + n ≤ finrank K W := by
    intro n hn
    induction n with
    | zero =>
      simpa using LinearMap.finrank_le_finrank_of_injective
        (f := Submodule.inclusion (hle 0)) (Submodule.inclusion_injective _)
    | succ n ih =>
      have hlt : tailSpan L v (n + 1) < tailSpan L v n :=
        lt_of_le_of_ne (tailSpan_anti L v (Nat.le_succ n)) (Ne.symm (hcon n (by omega)))
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := ih (by omega)
      omega
  have := key _ le_rfl
  omega

/-- **Stabilization.** If every state reached by a word of length `≥ D` has zero output, then
so does every state reached by a word of length `≥ finrank W`, for any finite-dimensional `W`
containing all reachable states. -/
theorem out_runWord_eq_zero (W : Submodule K Q) [FiniteDimensional K W]
    (hW : tailSpan L v 0 ≤ W) (out : Q →ₗ[K] X) {D : ℕ}
    (hD : ∀ i w, D ≤ w.length → out (runWord L w (v i)) = 0) (i : ι) (w : List E)
    (hw : finrank K W ≤ w.length) : out (runWord L w (v i)) = 0 := by
  obtain ⟨n, hn, hs⟩ := exists_tailSpan_eq L v W hW
  have hmem : runWord L w (v i) ∈ tailSpan L v (max D n) := by
    rw [tailSpan_eq_of_eq L v hs _ (le_max_right _ _),
      ← tailSpan_eq_of_eq L v hs w.length (by omega)]
    exact Submodule.subset_span ⟨i, w, le_rfl, rfl⟩
  have hz : tailSpan L v (max D n) ≤ LinearMap.ker out := by
    rw [tailSpan, Submodule.span_le]
    rintro q ⟨j, u, hu, rfl⟩
    exact hD j u (le_of_max_le_left hu)
  exact hz hmem

/-- The span of the states reached along words with length in `[n, n + j]`. -/
def windowSpan (n j : ℕ) : Submodule K Q :=
  Submodule.span K {q | ∃ i w, n ≤ w.length ∧ w.length ≤ n + j ∧ runWord L w (v i) = q}

lemma windowSpan_mono (n : ℕ) {j j' : ℕ} (h : j ≤ j') : windowSpan L v n j ≤ windowSpan L v n j' :=
  Submodule.span_mono fun _ ⟨i, w, h1, h2, hq⟩ => ⟨i, w, h1, by omega, hq⟩

lemma windowSpan_le_tailSpan (n j : ℕ) : windowSpan L v n j ≤ tailSpan L v 0 :=
  Submodule.span_mono fun _ ⟨i, w, _, _, hq⟩ => ⟨i, w, Nat.zero_le _, hq⟩

lemma windowSpan_succ (n j : ℕ) :
    windowSpan L v n (j + 1) = windowSpan L v n 0 ⊔ ⨆ e, (windowSpan L v n j).map (L e) := by
  apply le_antisymm
  · rw [windowSpan, Submodule.span_le]
    rintro q ⟨i, w, h1, h2, rfl⟩
    by_cases hw : w.length = n
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, w, h1, by omega, rfl⟩)
    rcases List.eq_nil_or_concat' w with rfl | ⟨u, e, rfl⟩
    · simp at hw h1; omega
    rw [runWord_append_singleton]
    simp only [List.length_append, List.length_singleton] at h1 h2 hw
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem e (Submodule.mem_map_of_mem
      (Submodule.subset_span ⟨i, u, by omega, by omega, rfl⟩)))
  · refine sup_le (windowSpan_mono L v n (Nat.zero_le _)) (iSup_le fun e => ?_)
    rw [windowSpan, Submodule.map_span_le]
    rintro q ⟨i, w, h1, h2, rfl⟩
    exact Submodule.subset_span ⟨i, w ++ [e], by simp; omega, by simp; omega,
      runWord_append_singleton L w e _⟩

lemma windowSpan_eq_of_eq {n j : ℕ} (h : windowSpan L v n j = windowSpan L v n (j + 1)) :
    ∀ m, j ≤ m → windowSpan L v n m = windowSpan L v n j := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [windowSpan_succ, ih, ← windowSpan_succ, ← h]

/-- **Finite window test.** If every state reached by a word with length in
`[n, n + finrank W]` has zero output, then so does every state reached by a word of length
`≥ n`. -/
theorem out_runWord_eq_zero_of_window (W : Submodule K Q) [FiniteDimensional K W]
    (hW : tailSpan L v 0 ≤ W) (out : Q →ₗ[K] X) (n : ℕ)
    (hwin : ∀ i w, n ≤ w.length → w.length ≤ n + finrank K W → out (runWord L w (v i)) = 0)
    (i : ι) (w : List E) (hw : n ≤ w.length) : out (runWord L w (v i)) = 0 := by
  have hle (j : ℕ) : windowSpan L v n j ≤ W := (windowSpan_le_tailSpan L v n j).trans hW
  have hfin (j : ℕ) : FiniteDimensional K (windowSpan L v n j) :=
    Submodule.finiteDimensional_of_le (hle j)
  obtain ⟨j, hj, hs⟩ : ∃ j ≤ finrank K W, windowSpan L v n j = windowSpan L v n (j + 1) := by
    by_contra hcon
    push Not at hcon
    have key : ∀ j ≤ finrank K W + 1, j ≤ finrank K (windowSpan L v n j) := by
      intro j hj
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hlt : windowSpan L v n j < windowSpan L v n (j + 1) :=
          lt_of_le_of_ne (windowSpan_mono L v n (Nat.le_succ j)) (hcon j (by omega))
        have := Submodule.finrank_lt_finrank_of_lt hlt
        have := ih (by omega)
        omega
    have h1 := key _ le_rfl
    have h2 := LinearMap.finrank_le_finrank_of_injective
      (f := Submodule.inclusion (hle (finrank K W + 1))) (Submodule.inclusion_injective _)
    omega
  have hz : windowSpan L v n (finrank K W) ≤ LinearMap.ker out := by
    rw [windowSpan, Submodule.span_le]
    rintro q ⟨i', u, h1, h2, rfl⟩
    exact hwin i' u h1 h2
  have hmem : runWord L w (v i) ∈ windowSpan L v n (finrank K W) := by
    rw [windowSpan_eq_of_eq L v hs _ hj, ← windowSpan_eq_of_eq L v hs (max j (w.length - n))
      (le_max_left _ _)]
    exact Submodule.subset_span ⟨i, w, hw, by omega, rfl⟩
  exact hz hmem

end Stabilization

/-! ### Left quotients in the free algebra -/

section Words

variable {K E : Type*} [Field K]

/-- The words of length less than `n`. -/
def shortWords (E : Type*) (n : ℕ) : Set (FreeMonoid E) := {w | w.toList.length < n}

/-- The words of length at least `n`. -/
def longWords (E : Type*) (n : ℕ) : Set (FreeMonoid E) := {w | n ≤ w.toList.length}

/-- The left quotient by a letter: `(∂ₑ f)(w) = f(e w)`. -/
noncomputable def lquot (e : E) : MonoidAlgebra K (FreeMonoid E) →ₗ[K] MonoidAlgebra K (FreeMonoid E) :=
  (MonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
    (Finsupp.lcomapDomain (fun w => FreeMonoid.of e * w) (fun _ _ h => mul_left_cancel h)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

@[simp] lemma lquot_coeff (e : E) (f : MonoidAlgebra K (FreeMonoid E)) (w : FreeMonoid E) :
    (lquot e f).coeff w = f.coeff (FreeMonoid.of e * w) := rfl

lemma of_mul_ne_one (e : E) (w : FreeMonoid E) : FreeMonoid.of e * w ≠ 1 := by
  intro h
  have := congrArg (fun u : FreeMonoid E => u.toList.length) h
  simp at this

lemma eq_one_of_length (w : FreeMonoid E) (h : w.toList.length = 0) : w = 1 :=
  congrArg FreeMonoid.ofList (List.length_eq_zero_iff.mp h)

/-- The constant term, as an algebra homomorphism. -/
noncomputable def constTerm : MonoidAlgebra K (FreeMonoid E) →+* K where
  toFun x := x.coeff 1
  map_zero' := rfl
  map_one' := by simp [MonoidAlgebra.one_def]
  map_add' x y := by simp
  map_mul' x y := by
    classical
    rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
    let f := fun u : FreeMonoid E => y.coeff.sum fun v a =>
      if u * v = 1 then x.coeff u * a else 0
    have hf (u : FreeMonoid E) (hu : u ≠ 1) : f u = 0 := by
      dsimp [f, Finsupp.sum]
      apply Finset.sum_eq_zero
      intro v hv
      have hne : u * v ≠ 1 := by
        intro h
        have hl := congrArg (fun w : FreeMonoid E => w.toList.length) h
        simp only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_one,
          List.length_nil] at hl
        exact hu (eq_one_of_length u (by omega))
      simp [hne]
    change ∑ u ∈ x.coeff.support, f u = _
    rw [Finset.sum_eq_single 1 (fun u _ hu => hf u hu)]
    · simp [f]; tauto
    · intro hx
      simp [f, Finsupp.notMem_support_iff.mp hx]

@[simp] lemma constTerm_apply (x : MonoidAlgebra K (FreeMonoid E)) : constTerm x = x.coeff 1 :=
  rfl

/-- The constant part `f(1)·1`. -/
noncomputable def constPart : MonoidAlgebra K (FreeMonoid E) →+* MonoidAlgebra K (FreeMonoid E) :=
  (algebraMap K (MonoidAlgebra K (FreeMonoid E))).comp constTerm

lemma constPart_mul_eq_smul (f g : MonoidAlgebra K (FreeMonoid E)) :
    constPart f * g = f.coeff 1 • g := by
  ext w
  simp [constPart, MonoidAlgebra.coeff_single_one_mul]

lemma lquot_single_one (e : E) (c : K) : lquot e (MonoidAlgebra.single 1 c) = 0 := by
  classical
  ext w
  simp

lemma lquot_one (e : E) : lquot (K := K) e 1 = 0 := lquot_single_one e 1

lemma lquot_constPart (e : E) (f : MonoidAlgebra K (FreeMonoid E)) : lquot e (constPart f) = 0 :=
  lquot_single_one e _

lemma lquot_single_of_mul (e : E) (u : FreeMonoid E) (c : K) :
    lquot e (MonoidAlgebra.single (FreeMonoid.of e * u) c) = MonoidAlgebra.single u c := by
  classical
  ext w
  simp [Finsupp.single_apply]

/-- The Leibniz rule for left quotients. -/
lemma lquot_mul (e : E) (f g : MonoidAlgebra K (FreeMonoid E)) :
    lquot e (f * g) = lquot e f * g + constPart f * lquot e g := by
  classical
  rw [constPart_mul_eq_smul]
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    simp only [add_mul, map_add, h₁, h₂, MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
    abel
  | single u a =>
    induction g using MonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ =>
      simp only [mul_add, map_add, h₁, h₂, smul_add]
      abel
    | single v b =>
      rw [MonoidAlgebra.single_mul_single]
      cases u with
      | one =>
        rw [lquot_single_one, zero_mul, zero_add, one_mul]
        have h1 : (MonoidAlgebra.single (1 : FreeMonoid E) a).coeff 1 = a := by simp
        rw [h1]
        ext w
        simp only [lquot_coeff, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_smul_apply,
          Finsupp.single_apply, smul_eq_mul]
        split_ifs <;> simp
      | of_mul e' u =>
        have h1 : (MonoidAlgebra.single (FreeMonoid.of e' * u) a).coeff 1 = 0 := by
          simp
        rw [h1, zero_smul, add_zero]
        by_cases he : e' = e
        · subst he
          rw [mul_assoc, lquot_single_of_mul, lquot_single_of_mul, MonoidAlgebra.single_mul_single]
        · have hne (w : FreeMonoid E) (x : FreeMonoid E) :
              FreeMonoid.of e' * x ≠ FreeMonoid.of e * w := by
            intro h
            have := congrArg FreeMonoid.toList h
            simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
              List.cons.injEq] at this
            exact he this.1
          have h0 : lquot e (MonoidAlgebra.single (FreeMonoid.of e' * u) a) = 0 := by
            ext w
            simp [hne w u]
          rw [h0, zero_mul]
          ext w
          simp [mul_assoc, hne w (u * v)]

lemma mem_shortWords_lquot {n : ℕ} (e : E) {f : MonoidAlgebra K (FreeMonoid E)}
    (hf : f ∈ MonoidAlgebra.supported K K (shortWords E (n + 1))) :
    lquot e f ∈ MonoidAlgebra.supported K K (shortWords E n) := by
  rw [MonoidAlgebra.mem_supported'] at hf ⊢
  intro w hw
  rw [lquot_coeff]
  apply hf
  simp only [shortWords, Set.mem_ofPred_eq, FreeMonoid.toList_mul, FreeMonoid.toList_of,
    List.singleton_append, List.length_cons, not_lt] at hw ⊢
  omega

lemma constPart_mul_mem {S : Set (FreeMonoid E)} (f : MonoidAlgebra K (FreeMonoid E))
    {g : MonoidAlgebra K (FreeMonoid E)} (hg : g ∈ MonoidAlgebra.supported K K S) :
    constPart f * g ∈ MonoidAlgebra.supported K K S := by
  rw [constPart_mul_eq_smul]
  exact Submodule.smul_mem _ _ hg

lemma mul_mem_longWords {a b : ℕ} {f g : MonoidAlgebra K (FreeMonoid E)}
    (hf : f ∈ MonoidAlgebra.supported K K (longWords E a))
    (hg : g ∈ MonoidAlgebra.supported K K (longWords E b)) :
    f * g ∈ MonoidAlgebra.supported K K (longWords E (a + b)) := by
  classical
  rw [MonoidAlgebra.mem_supported'] at hf hg ⊢
  intro w hw
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun v hv => ?_
  have hu' : a ≤ u.toList.length := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hu) (hf u h)
  have hv' : b ≤ v.toList.length := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hv) (hg v h)
  have hne : u * v ≠ w := by
    rintro rfl
    simp only [longWords, Set.mem_ofPred_eq, FreeMonoid.toList_mul, List.length_append] at hw
    omega
  simp [hne]

lemma mul_mem_shortWords {a b : ℕ} {f g : MonoidAlgebra K (FreeMonoid E)}
    (hf : f ∈ MonoidAlgebra.supported K K (shortWords E (a + 1)))
    (hg : g ∈ MonoidAlgebra.supported K K (shortWords E (b + 1))) :
    f * g ∈ MonoidAlgebra.supported K K (shortWords E (a + b + 1)) := by
  classical
  rw [MonoidAlgebra.mem_supported'] at hf hg ⊢
  intro w hw
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun v hv => ?_
  have hu' : u.toList.length < a + 1 := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hu) (hf u h)
  have hv' : v.toList.length < b + 1 := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hv) (hg v h)
  have hne : u * v ≠ w := by
    rintro rfl
    simp only [shortWords, Set.mem_ofPred_eq, FreeMonoid.toList_mul, List.length_append] at hw
    omega
  simp [hne]

end Words

/-! ### States of bounded degree -/

section Bounded

variable {K E I J : Type*} [Field K]

/-- States whose entries have all words of length `< k`. -/
def boundedStates (k : ℕ) :
    Submodule K (Matrix I I (MonoidAlgebra K (FreeMonoid E)) ×
      Matrix I J (MonoidAlgebra K (FreeMonoid E))) where
  carrier := {s | (∀ i j, s.1 i j ∈ MonoidAlgebra.supported K K (shortWords E k)) ∧
    ∀ i j, s.2 i j ∈ MonoidAlgebra.supported K K (shortWords E k)}
  add_mem' ha hb := ⟨fun i j => add_mem (ha.1 i j) (hb.1 i j),
    fun i j => add_mem (ha.2 i j) (hb.2 i j)⟩
  zero_mem' := ⟨fun _ _ => zero_mem _, fun _ _ => zero_mem _⟩
  smul_mem' c _ hs := ⟨fun i j => Submodule.smul_mem _ c (hs.1 i j),
    fun i j => Submodule.smul_mem _ c (hs.2 i j)⟩

/-- The state count `(|I|² + |I||J|) · #{words of length < k}`. -/
noncomputable def stateCount (I J E : Type*) (k : ℕ) : ℕ :=
  Nat.card (((I × I) ⊕ (I × J)) × {w : List E // w.length < k})

/-- The coordinates of a bounded state at the short words. -/
noncomputable def boundedCoords (k : ℕ) :
    boundedStates (K := K) (E := E) (I := I) (J := J) k →ₗ[K]
      ((((I × I) ⊕ (I × J)) × {w : List E // w.length < k}) → K) where
  toFun s p := match p with
    | (Sum.inl (i, j), w) => (s.val.1 i j).coeff (FreeMonoid.ofList w.val)
    | (Sum.inr (i, j), w) => (s.val.2 i j).coeff (FreeMonoid.ofList w.val)
  map_add' s t := by
    funext p
    rcases p with ⟨⟨i, j⟩ | ⟨i, j⟩, w⟩ <;> simp
  map_smul' c s := by
    funext p
    rcases p with ⟨⟨i, j⟩ | ⟨i, j⟩, w⟩ <;> simp

lemma boundedCoords_injective (k : ℕ) :
    Function.Injective (boundedCoords (K := K) (E := E) (I := I) (J := J) k) := by
  intro s t h
  have key (f g : MonoidAlgebra K (FreeMonoid E))
      (hf : f ∈ MonoidAlgebra.supported K K (shortWords E k))
      (hg : g ∈ MonoidAlgebra.supported K K (shortWords E k))
      (hfg : ∀ w : {w : List E // w.length < k},
        f.coeff (FreeMonoid.ofList w.val) = g.coeff (FreeMonoid.ofList w.val)) : f = g := by
    ext u
    by_cases hu : u.toList.length < k
    · simpa using hfg ⟨u.toList, hu⟩
    · rw [(MonoidAlgebra.mem_supported' ..).mp hf u hu, (MonoidAlgebra.mem_supported' ..).mp hg u hu]
  apply Subtype.ext
  apply Prod.ext
  · funext i j
    exact key _ _ (s.property.1 i j) (t.property.1 i j)
      fun w => congrFun h (Sum.inl (i, j), w)
  · funext i j
    exact key _ _ (s.property.2 i j) (t.property.2 i j)
      fun w => congrFun h (Sum.inr (i, j), w)

instance (k : ℕ) [Finite E] : Finite {w : List E // w.length < k} :=
  (List.finite_length_lt E k).to_subtype

instance (k : ℕ) [Finite E] [Finite I] [Finite J] : FiniteDimensional K (boundedStates (K := K) (E := E) (I := I) (J := J) k) :=
  Module.Finite.of_injective _ (boundedCoords_injective k)

lemma finrank_boundedStates_le (k : ℕ) [Finite E] [Finite I] [Finite J] :
    finrank K (boundedStates (K := K) (E := E) (I := I) (J := J) k) ≤ stateCount I J E k := by
  unfold stateCount
  have := LinearMap.finrank_le_finrank_of_injective
    (boundedCoords_injective (K := K) (E := E) (I := I) (J := J) k)
  let _ : Fintype (((I × I) ⊕ (I × J)) × {w : List E // w.length < k}) := Fintype.ofFinite _
  rwa [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at this


end Bounded

/-! ### Geometric matrix series and their left-quotient automaton -/

section Series

variable {K E I J : Type*} [Field K] [Fintype I] [DecidableEq I]

lemma map_lquot_mul (e : E) {m n p : Type*} [Fintype n]
    (X : Matrix m n (MonoidAlgebra K (FreeMonoid E)))
    (Y : Matrix n p (MonoidAlgebra K (FreeMonoid E))) :
    (X * Y).map (lquot e) = X.map (lquot e) * Y + X.map constPart * Y.map (lquot e) := by
  ext i k
  simp [Matrix.mul_apply, map_sum, lquot_mul, Finset.sum_add_distrib]

lemma map_lquot_add (e : E) {m n : Type*} (X Y : Matrix m n (MonoidAlgebra K (FreeMonoid E))) :
    (X + Y).map (lquot e) = X.map (lquot e) + Y.map (lquot e) :=
  Matrix.map_add _ (map_add _) X Y

omit [Fintype I] in
lemma map_lquot_one (e : E) :
    (1 : Matrix I I (MonoidAlgebra K (FreeMonoid E))).map (lquot e) = 0 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [lquot_one]
  · simp [Matrix.one_apply_ne h]

/-- The partial sum `∑_{m < N} Cᵐ`. -/
noncomputable def geomSum (C : Matrix I I (MonoidAlgebra K (FreeMonoid E))) (N : ℕ) :
    Matrix I I (MonoidAlgebra K (FreeMonoid E)) :=
  ∑ m ∈ Finset.range N, C ^ m

variable (C : Matrix I I (MonoidAlgebra K (FreeMonoid E)))
  (A : Matrix I J (MonoidAlgebra K (FreeMonoid E)))

/-- The automaton state `(P, Q)` truncated at `N`: `P (∑_{m<N} Cᵐ) A + Q`. -/
noncomputable def seriesVal (N : ℕ)
    (s : Matrix I I (MonoidAlgebra K (FreeMonoid E)) × Matrix I J (MonoidAlgebra K (FreeMonoid E))) :
    Matrix I J (MonoidAlgebra K (FreeMonoid E)) :=
  s.1 * geomSum C N * A + s.2

/-- The transition of the automaton at a letter. -/
noncomputable def seriesStep (e : E) :
    (Matrix I I (MonoidAlgebra K (FreeMonoid E)) × Matrix I J (MonoidAlgebra K (FreeMonoid E))) →ₗ[K]
      (Matrix I I (MonoidAlgebra K (FreeMonoid E)) × Matrix I J (MonoidAlgebra K (FreeMonoid E))) where
  toFun s := (s.1.map (lquot e) + s.1.map constPart * C.map (lquot e),
    s.2.map (lquot e) + s.1.map constPart * A.map (lquot e))
  map_add' s t := by
    ext i j <;>
    simp [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, add_mul] <;> abel
  map_smul' c s := by
    ext i j <;>
    simp [Matrix.mul_apply, constPart_mul_eq_smul, smul_add, smul_smul, Finset.smul_sum]

/-- The output of a state: its constant term `P(0) A(0) + Q(0)`. -/
noncomputable def seriesOut :
    (Matrix I I (MonoidAlgebra K (FreeMonoid E)) × Matrix I J (MonoidAlgebra K (FreeMonoid E))) →ₗ[K]
      Matrix I J K where
  toFun s := s.1.map constTerm * A.map constTerm + s.2.map constTerm
  map_add' s t := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_add_distrib, add_mul]
    abel
  map_smul' c s := by
    ext i j
    simp [Matrix.mul_apply, Finset.mul_sum, mul_add, mul_assoc]

variable {C}

omit [Fintype I] [DecidableEq I] in
lemma map_constPart_eq_zero (hC : ∀ i j, C i j ∈ MonoidAlgebra.supported K K (longWords E 1)) :
    C.map constPart = 0 := by
  ext i j
  have h := (MonoidAlgebra.mem_supported' ..).mp (hC i j) 1 (by simp [longWords])
  simp [constPart, h]

lemma map_constTerm_geomSum (hC : ∀ i j, C i j ∈ MonoidAlgebra.supported K K (longWords E 1))
    (N : ℕ) : (geomSum C (N + 1)).map constTerm = 1 := by
  have h0 : C.map constTerm = 0 := by
    ext i j
    exact (MonoidAlgebra.mem_supported' ..).mp (hC i j) 1 (by simp [longWords])
  change (constTerm (K := K) (E := E)).mapMatrix (geomSum C (N + 1)) = 1
  rw [geomSum, map_sum, Finset.sum_range_succ']
  simp only [map_pow]
  change ∑ m ∈ Finset.range N, (C.map constTerm) ^ (m + 1) + (C.map constTerm) ^ 0 = 1
  simp [h0]

lemma map_constPart_geomSum (hC : ∀ i j, C i j ∈ MonoidAlgebra.supported K K (longWords E 1))
    (N : ℕ) : (geomSum C (N + 1)).map constPart = 1 := by
  have h := map_constTerm_geomSum hC N
  change ((geomSum C (N + 1)).map constTerm).map (algebraMap K _) = 1
  rw [h, Matrix.map_one _ (map_zero _) (map_one _)]

lemma seriesVal_map_constTerm (hC : ∀ i j, C i j ∈ MonoidAlgebra.supported K K (longWords E 1))
    (N : ℕ) (s) : (seriesVal C A (N + 1) s).map constTerm = seriesOut A s := by
  rw [seriesVal, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul,
    map_constTerm_geomSum hC, Matrix.mul_one]
  rfl

lemma seriesVal_map_lquot (hC : ∀ i j, C i j ∈ MonoidAlgebra.supported K K (longWords E 1))
    (e : E) (N : ℕ) (s) :
    (seriesVal C A (N + 1) s).map (lquot e) =
      seriesVal C A N (seriesStep C A e s) + s.1.map (lquot e) * C ^ N * A := by
  have hG : geomSum C (N + 1) = 1 + C * geomSum C N := by
    rw [geomSum, geomSum, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    simp [pow_succ']
  have hG' : geomSum C (N + 1) = geomSum C N + C ^ N := Finset.sum_range_succ _ _
  have hlqG : (geomSum C (N + 1)).map (lquot e) = C.map (lquot e) * geomSum C N := by
    rw [hG, map_lquot_add, map_lquot_one, map_lquot_mul, map_constPart_eq_zero hC]
    simp
  have hcp : (s.1 * geomSum C (N + 1)).map constPart = s.1.map constPart := by
    rw [Matrix.map_mul, map_constPart_geomSum hC, Matrix.mul_one]
  rw [seriesVal, map_lquot_add, map_lquot_mul, hcp, map_lquot_mul, hlqG]
  conv_lhs => rw [hG']
  simp only [seriesVal, seriesStep, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_assoc]
  abel

lemma mem_longWords_mul {m n p : Type*} [Fintype n] {a b : ℕ}
    {X : Matrix m n (MonoidAlgebra K (FreeMonoid E))} {Y : Matrix n p (MonoidAlgebra K (FreeMonoid E))}
    (hX : ∀ i j, X i j ∈ MonoidAlgebra.supported K K (longWords E a))
    (hY : ∀ i j, Y i j ∈ MonoidAlgebra.supported K K (longWords E b)) (i : m) (j : p) :
    (X * Y) i j ∈ MonoidAlgebra.supported K K (longWords E (a + b)) :=
  Submodule.sum_mem _ fun l _ => mul_mem_longWords (hX i l) (hY l j)

lemma mem_longWords_zero (f : MonoidAlgebra K (FreeMonoid E)) :
    f ∈ MonoidAlgebra.supported K K (longWords E 0) :=
  (MonoidAlgebra.mem_supported' ..).mpr fun _ hw => absurd (Nat.zero_le _) hw

lemma mem_longWords_pow (hC : ∀ i j, C i j ∈ MonoidAlgebra.supported K K (longWords E 1))
    (N : ℕ) (i j : I) : (C ^ N) i j ∈ MonoidAlgebra.supported K K (longWords E N) := by
  induction N generalizing i j with
  | zero => exact mem_longWords_zero _
  | succ N ih =>
    rw [pow_succ]
    exact mem_longWords_mul ih hC i j

/-- **Coefficients through the automaton.** Once the truncation exceeds the word length, the
coefficient of a word in `P (∑ Cᵐ) A + Q` is the output after reading the word. -/
theorem seriesVal_coeff (hC : ∀ i j, C i j ∈ MonoidAlgebra.supported K K (longWords E 1))
    (w : List E) : ∀ s N, w.length < N →
      (seriesVal C A N s).map (fun f => f.coeff (FreeMonoid.ofList w)) =
        seriesOut A (runWord (seriesStep C A) w s) := by
  induction w with
  | nil =>
    intro s N hN
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_lt hN
    rw [← seriesVal_map_constTerm A hC]
    rfl
  | cons e w ih =>
    intro s N hN
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [runWord_cons, ← ih _ N (by simpa using hN)]
    have h := congrArg (Matrix.map · (fun f => f.coeff (FreeMonoid.ofList w)))
      (seriesVal_map_lquot A hC e N s)
    simp only [Matrix.map_map] at h
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.map_apply, Function.comp_apply, lquot_coeff, Matrix.add_apply,
      MonoidAlgebra.coeff_add, Finsupp.add_apply] at hij
    have herr : ((s.1.map (lquot e) * C ^ N * A) i j).coeff (FreeMonoid.ofList w) = 0 := by
      have hm : (s.1.map (lquot e) * C ^ N * A) i j ∈
          MonoidAlgebra.supported K K (longWords E (0 + N + 0)) :=
        mem_longWords_mul (mem_longWords_mul (fun _ _ => mem_longWords_zero _)
          (mem_longWords_pow hC N)) (fun _ _ => mem_longWords_zero _) i j
      refine (MonoidAlgebra.mem_supported' ..).mp hm _ ?_
      simp only [longWords, Set.mem_ofPred_eq, not_le]
      simp at hN
      omega
    rw [herr, add_zero] at hij
    simpa [FreeMonoid.ofList_cons] using hij

omit [DecidableEq I] in
variable (C) in
lemma seriesStep_mem {k : ℕ} (hC : ∀ i j, C i j ∈ MonoidAlgebra.supported K K (shortWords E (k + 1)))
    (hA : ∀ i j, A i j ∈ MonoidAlgebra.supported K K (shortWords E (k + 1))) (e : E)
    {s} (hs : s ∈ boundedStates (K := K) (E := E) (I := I) (J := J) k) :
    seriesStep C A e s ∈ boundedStates k := by
  have hsub {f : MonoidAlgebra K (FreeMonoid E)}
      (hf : f ∈ MonoidAlgebra.supported K K (shortWords E k)) :
      f ∈ MonoidAlgebra.supported K K (shortWords E (k + 1)) :=
    MonoidAlgebra.supported_mono (fun w (hw : w ∈ shortWords E k) =>
      (show w.toList.length < k + 1 from Nat.lt_succ_of_lt hw)) hf
  refine ⟨fun i j => add_mem (mem_shortWords_lquot e (hsub (hs.1 i j)))
    (Submodule.sum_mem _ fun l _ => constPart_mul_mem _ (mem_shortWords_lquot e (hC l j))),
    fun i j => add_mem (mem_shortWords_lquot e (hsub (hs.2 i j)))
    (Submodule.sum_mem _ fun l _ => constPart_mul_mem _ (mem_shortWords_lquot e (hA l j)))⟩

lemma geomSum_mul_map_coeff (hC1 : ∀ i j, C i j ∈ MonoidAlgebra.supported K K (longWords E 1))
    (u : List E) : (geomSum C (u.length + 1) * A).map (fun f => f.coeff (FreeMonoid.ofList u)) =
      seriesOut A (runWord (seriesStep C A) u (1, 0)) := by
  rw [← seriesVal_coeff A hC1 u (1, 0) (u.length + 1) (Nat.lt_succ_self _)]
  simp [seriesVal]

omit [DecidableEq I] in
lemma runWord_mem_boundedStates {k : ℕ}
    (hC : ∀ i j, C i j ∈ MonoidAlgebra.supported K K (shortWords E (k + 1)))
    (hA : ∀ i j, A i j ∈ MonoidAlgebra.supported K K (shortWords E (k + 1))) (u : List E) :
    ∀ s ∈ boundedStates (K := K) (E := E) (I := I) (J := J) k,
      runWord (seriesStep C A) u s ∈ boundedStates k := by
  induction u with
  | nil => exact fun s hs => hs
  | cons e u ih => exact fun s hs => ih _ (seriesStep_mem C A hC hA e hs)

lemma tailSpan_le_boundedStates {k : ℕ} (hk : 1 ≤ k)
    (hC : ∀ i j, C i j ∈ MonoidAlgebra.supported K K (shortWords E (k + 1)))
    (hA : ∀ i j, A i j ∈ MonoidAlgebra.supported K K (shortWords E (k + 1))) :
    tailSpan (seriesStep C A) (fun _ : Unit => ((1, 0) : Matrix I I (MonoidAlgebra K (FreeMonoid E)) ×
      Matrix I J (MonoidAlgebra K (FreeMonoid E)))) 0 ≤ boundedStates k := by
  have hinit : ((1, 0) : Matrix I I (MonoidAlgebra K (FreeMonoid E)) ×
      Matrix I J (MonoidAlgebra K (FreeMonoid E))) ∈ boundedStates k := by
    refine ⟨fun i j => ?_, fun _ _ => zero_mem _⟩
    rw [MonoidAlgebra.mem_supported']
    intro u hu
    by_cases h : i = j
    · subst h
      have hu1 : u ≠ 1 := by
        rintro rfl
        simp [shortWords] at hu
        omega
      simp [MonoidAlgebra.one_def, Ne.symm hu1]
    · simp [Matrix.one_apply_ne h]
  rw [tailSpan, Submodule.span_le]
  rintro q ⟨_, u, _, rfl⟩
  exact runWord_mem_boundedStates A hC hA u _ hinit

/-- **Length bound for a finitely supported geometric series.** -/
theorem geomSum_coeff_eq_zero [Finite E] [Finite J] {k : ℕ} (hk : 1 ≤ k)
    (hC1 : ∀ i j, C i j ∈ MonoidAlgebra.supported K K (longWords E 1))
    (hC : ∀ i j, C i j ∈ MonoidAlgebra.supported K K (shortWords E (k + 1)))
    (hA : ∀ i j, A i j ∈ MonoidAlgebra.supported K K (shortWords E (k + 1))) {D : ℕ}
    (hD : ∀ w : List E, D ≤ w.length → ∀ i j,
      ((geomSum C (w.length + 1) * A) i j).coeff (FreeMonoid.ofList w) = 0)
    (w : List E) (hw : stateCount I J E k ≤ w.length) (i : I) (j : J) :
    ((geomSum C (w.length + 1) * A) i j).coeff (FreeMonoid.ofList w) = 0 := by
  have h := out_runWord_eq_zero (seriesStep C A) _ (boundedStates k)
    (tailSpan_le_boundedStates A hk hC hA) (seriesOut A) (D := D)
    (fun _ u hu => by
      rw [← geomSum_mul_map_coeff A hC1]
      ext i j
      exact hD u hu i j) () w ((finrank_boundedStates_le k).trans hw)
  rw [← geomSum_mul_map_coeff A hC1] at h
  exact congrFun (congrFun h i) j

/-- **Finite window test for a geometric series.** If the stable coefficients vanish on all
words with length in `[n, n + stateCount]`, they vanish on all words of length `≥ n`. -/
theorem geomSum_coeff_eq_zero_of_window [Finite E] [Finite J] {k : ℕ} (hk : 1 ≤ k)
    (hC1 : ∀ i j, C i j ∈ MonoidAlgebra.supported K K (longWords E 1))
    (hC : ∀ i j, C i j ∈ MonoidAlgebra.supported K K (shortWords E (k + 1)))
    (hA : ∀ i j, A i j ∈ MonoidAlgebra.supported K K (shortWords E (k + 1))) (n : ℕ)
    (hwin : ∀ w : List E, n ≤ w.length → w.length ≤ n + stateCount I J E k → ∀ i j,
      ((geomSum C (w.length + 1) * A) i j).coeff (FreeMonoid.ofList w) = 0)
    (w : List E) (hw : n ≤ w.length) (i : I) (j : J) :
    ((geomSum C (w.length + 1) * A) i j).coeff (FreeMonoid.ofList w) = 0 := by
  have hF := finrank_boundedStates_le (K := K) (E := E) (I := I) (J := J) k
  have h := out_runWord_eq_zero_of_window (seriesStep C A) _ (boundedStates k)
    (tailSpan_le_boundedStates A hk hC hA) (seriesOut A) n
    (fun _ u h1 h2 => by
      rw [← geomSum_mul_map_coeff A hC1]
      ext i j
      exact hwin u h1 (by omega) i j) () w hw
  rw [← geomSum_mul_map_coeff A hC1] at h
  exact congrFun (congrFun h i) j

end Series

end DartLean.R163UGP

end
