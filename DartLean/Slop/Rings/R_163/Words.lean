module

public import DartLean.Slop.Rings.R_163.PowerSeries
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace DartLean

/-! # Word calculus for the regular representation of `R₁₆₃`

`PowerSeries.lean` builds the faithful representation `rho163 : R₁₆₃ → End(V163)` of
Camillo–Nielsen's McCoy ring (*McCoy rings and zero-divisors*, J. Pure Appl. Algebra **212**
(2008) 599–615, §3) on the free `𝔽₂`-module `V163` of words in the colimit alphabet `Let163`,
with `Phi163 r = ρ(r)[]` injective.  A letter acts on a word `h :: t` by inspecting only its head
`h`: it kills the word, or prepends itself and adds correction words `g :: g' :: t` with two base
letters in front of the *unchanged* tail `t`.  This file packages the consequences of that
locality.

### Main API

* **Stable word predicates.**  `wordsSat163 P` is the span of the words satisfying `P`.  If every
  letter of `T` maps `P`-words into `wordsSat163 P`, then so does every `r ∈ adj163 T`
  (`rho163_mem_wordsSat163`); the version for all `r` is `rho163_mem_wordsSat163_of_forall`.
  Typical predicates: "nonempty" (`act163_mem_wordsSat163_ne_nil`), "head born at level `≤ M`"
  (`Phi163_mem_headBirth`).
* **Concatenation.**  `cat163 v v'` is the product of the free monoid algebra
  `𝔽₂[FreeMonoid Let163]` (`cat163_e163 : cat163 (e l) (e q) = e (l ++ q)`), bilinear
  (`catL163`) and without zero divisors (`cat163_eq_zero`).
* **(W1) Append-equivariance.**  On combinations of *nonempty* words, `ρ(r)` commutes with
  right concatenation: `rho163_cat : ρ(r) (cat163 v v') = cat163 (ρ(r) v) v'`.  This fails on the
  empty word (`cⱼ · y_∅ = 0` although `cⱼ` acts nontrivially on `[]`).
* **(W3) Birth levels.**  `Let163.birth` is the level at which a letter is born (`0` for base
  letters, `m + 1` for `x_S`, `y_S` with `S ⊆ Σₘ`); a `Σₙ`-variable has birth `≤ n`
  (`birth_canonSig163_le`).
* **(W4) Fresh heads.**  A letter `y_S` born strictly above every head of `v` acts on `v` by plain
  left concatenation (`actL163_vy_eq_cat`): it kills no head (`not_kill163_y_of_birth_le`) and
  `y`-letters never trigger corrections.
* **Consequence.**  For `x ∈ adj163 T` and a letter `w = y_S` at a level `M ≥ lvl163 T`,
  `Phi163 (r * w * x) = cat163 (Phi163 (r * w)) (Phi163 x)` (`Phi163_mul_vy_mul`).  Since
  `cat163` has no zero divisors, right multiplication by `x ≠ 0` is injective on `R w`. -/

open Finsupp

/-! ### Stable word predicates -/

/-- The span of the words satisfying `P`. -/
abbrev wordsSat163 (P : List Let163 → Prop) : Submodule (ZMod 2) V163 :=
  Finsupp.supported (ZMod 2) (ZMod 2) {q | P q}

lemma e163_mem_wordsSat163 {P : List Let163 → Prop} {q : List Let163} (h : P q) :
    e163 q ∈ wordsSat163 P :=
  Finsupp.single_mem_supported (ZMod 2) 1 h

lemma wordsSat163_mono {P Q : List Let163 → Prop} (h : ∀ q, P q → Q q) :
    wordsSat163 P ≤ wordsSat163 Q :=
  Finsupp.supported_mono fun q hq => h q hq

/-- Induction over a combination of `P`-words. -/
lemma wordsSat163_induction {P : List Let163 → Prop} {C : V163 → Prop} (h0 : C 0)
    (hadd : ∀ v v', C v → C v' → C (v + v')) (hsmul : ∀ (c : ZMod 2) v, C v → C (c • v))
    (he : ∀ q, P q → C (e163 q)) {v : V163} (hv : v ∈ wordsSat163 P) : C v := by
  rw [wordsSat163, Finsupp.supported_eq_span_single] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      exact he q hq
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

/-- A letter mapping `P`-words into `wordsSat163 P` maps `wordsSat163 P` into itself. -/
lemma actL163_mem_wordsSat163 {P : List Let163 → Prop} {u : Let163}
    (hu : ∀ q, P q → act163 u q ∈ wordsSat163 P) {v : V163} (hv : v ∈ wordsSat163 P) :
    actL163 u v ∈ wordsSat163 P :=
  wordsSat163_induction (C := fun v => actL163 u v ∈ wordsSat163 P) (by simp)
    (fun v v' h h' => by rw [map_add]; exact add_mem h h')
    (fun c v h => by rw [map_smul]; exact Submodule.smul_mem _ c h)
    (fun q hq => by rw [actL163_e163]; exact hu q hq) hv

/-- **Stability of a word predicate under `adj163 T`.**  If every letter of `T` maps `P`-words
into `wordsSat163 P`, so does every element of the subalgebra they generate. -/
lemma rho163_mem_wordsSat163 {P : List Let163 → Prop} {T : Finset Var163}
    (hT : ∀ v ∈ T, ∀ q, P q → act163 (canon163 v) q ∈ wordsSat163 P)
    {r : R_163} (hr : r ∈ adj163 T) {v : V163} (hv : v ∈ wordsSat163 P) :
    rho163 r v ∈ wordsSat163 P := by
  let S : Subalgebra (ZMod 2) R_163 :=
    { carrier := {r | ∀ v ∈ wordsSat163 P, rho163 r v ∈ wordsSat163 P}
      mul_mem' := fun {a b} ha hb v hv => by
        rw [map_mul, mul_apply_eq_comp]
        exact ha _ (hb _ hv)
      one_mem' := fun v hv => by rwa [map_one, one_apply_eq_self]
      add_mem' := fun {a b} ha hb v hv => by
        rw [map_add, LinearMap.add_apply]
        exact add_mem (ha _ hv) (hb _ hv)
      zero_mem' := fun v _ => by rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
      algebraMap_mem' := fun c v hv => by
        rw [AlgHom.commutes, Module.algebraMap_end_apply]
        exact Submodule.smul_mem _ c hv }
  have hle : adj163 T ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨w, hw, rfl⟩ v hv
    rw [rho163_v163]
    exact actL163_mem_wordsSat163 (hT w (by simpa using hw)) hv
  exact hle hr v hv

/-- `rho163_mem_wordsSat163` for a predicate stable under *every* letter. -/
lemma rho163_mem_wordsSat163_of_forall {P : List Let163 → Prop}
    (hP : ∀ u q, P q → act163 u q ∈ wordsSat163 P) (r : R_163) {v : V163}
    (hv : v ∈ wordsSat163 P) : rho163 r v ∈ wordsSat163 P := by
  obtain ⟨T, hT⟩ := exists_adj163 r
  exact rho163_mem_wordsSat163 (fun w _ => hP (canon163 w)) hT hv

/-- The correction words of `u` on `h :: t` are `g :: g' :: t` with base letters `g, g'`. -/
lemma corr163_mem (u h : Let163) (t : List Let163) :
    corr163 u h t ∈ wordsSat163 (fun q => ∃ g g', q = .g g :: .g g' :: t) := by
  unfold corr163
  split
  · exact Submodule.sum_mem _ fun _ _ => e163_mem_wordsSat163 ⟨_, _, rfl⟩
  · exact add_mem (Submodule.sum_mem _ fun _ _ => e163_mem_wordsSat163 ⟨_, _, rfl⟩)
      (Submodule.sum_mem _ fun _ _ => e163_mem_wordsSat163 ⟨_, _, rfl⟩)
  · exact Submodule.sum_mem _ fun _ _ => e163_mem_wordsSat163 ⟨_, _, rfl⟩
  · exact zero_mem _

/-- Every word produced by a letter starts with that letter or with a base letter. -/
lemma act163_mem_head (u : Let163) (q : List Let163) :
    act163 u q ∈ wordsSat163 (fun q' => ∃ h t, q' = h :: t ∧ (h = u ∨ ∃ g, h = .g g)) := by
  cases q with
  | nil => exact e163_mem_wordsSat163 ⟨u, [], rfl, Or.inl rfl⟩
  | cons h t =>
      by_cases hk : kill163 u h
      · rw [act163_cons_of_kill _ hk]; exact zero_mem _
      · rw [act163_cons_of_not_kill _ hk]
        refine add_mem (e163_mem_wordsSat163 ⟨u, h :: t, rfl, Or.inl rfl⟩) ?_
        refine wordsSat163_mono ?_ (corr163_mem u h t)
        rintro q ⟨g, g', rfl⟩
        exact ⟨_, _, rfl, Or.inr ⟨g, rfl⟩⟩

/-- Letters produce only nonempty words. -/
lemma act163_mem_wordsSat163_ne_nil (u : Let163) (q : List Let163) :
    act163 u q ∈ wordsSat163 (· ≠ []) :=
  wordsSat163_mono (by rintro _ ⟨h, t, rfl, _⟩; exact List.cons_ne_nil h t) (act163_mem_head u q)

/-- `ρ(r)` preserves combinations of nonempty words. -/
lemma rho163_mem_wordsSat163_ne_nil (r : R_163) {v : V163} (hv : v ∈ wordsSat163 (· ≠ [])) :
    rho163 r v ∈ wordsSat163 (· ≠ []) :=
  rho163_mem_wordsSat163_of_forall (fun u q _ => act163_mem_wordsSat163_ne_nil u q) r hv

/-! ### Concatenation -/

/-- `V163` is the underlying module of the free monoid algebra `𝔽₂[FreeMonoid Let163]`. -/
noncomputable def toMA163 : V163 ≃ₗ[ZMod 2] MonoidAlgebra (ZMod 2) (FreeMonoid Let163) :=
  (Finsupp.domLCongr (FreeMonoid.toListEquiv (α := Let163)).symm).trans
    (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).symm

/-- Concatenation of combinations of words: the product of `𝔽₂[FreeMonoid Let163]`. -/
noncomputable def cat163 (v v' : V163) : V163 := toMA163.symm (toMA163 v * toMA163 v')

/-- Concatenation, as a bilinear map. -/
noncomputable def catL163 : V163 →ₗ[ZMod 2] V163 →ₗ[ZMod 2] V163 :=
  LinearMap.mk₂ (ZMod 2) cat163
    (fun a b c => by simp [cat163, add_mul])
    (fun c a b => by simp [cat163])
    (fun a b c => by simp [cat163, mul_add])
    (fun c a b => by simp [cat163])

@[simp] lemma catL163_apply (v v' : V163) : catL163 v v' = cat163 v v' := rfl

lemma cat163_add_left (a b c : V163) : cat163 (a + b) c = cat163 a c + cat163 b c := by
  simp [← catL163_apply]

lemma cat163_add_right (a b c : V163) : cat163 a (b + c) = cat163 a b + cat163 a c := by
  simp [← catL163_apply]

lemma cat163_smul_left (r : ZMod 2) (a b : V163) : cat163 (r • a) b = r • cat163 a b := by
  simp [← catL163_apply]

lemma cat163_smul_right (r : ZMod 2) (a b : V163) : cat163 a (r • b) = r • cat163 a b := by
  simp [← catL163_apply]

@[simp] lemma cat163_zero_left (a : V163) : cat163 0 a = 0 := by simp [← catL163_apply]

@[simp] lemma cat163_zero_right (a : V163) : cat163 a 0 = 0 := by simp [← catL163_apply]

lemma cat163_sum_left {ι : Type*} (s : Finset ι) (f : ι → V163) (b : V163) :
    cat163 (∑ i ∈ s, f i) b = ∑ i ∈ s, cat163 (f i) b := by
  simp [← catL163_apply]

/-- Concatenation of two words. -/
@[simp] lemma cat163_e163 (l q : List Let163) : cat163 (e163 l) (e163 q) = e163 (l ++ q) := by
  have h : ∀ l, toMA163 (e163 l) = MonoidAlgebra.single (FreeMonoid.ofList l) (1 : ZMod 2) :=
    fun l => by simp [toMA163, e163]; rfl
  rw [cat163, h, h, MonoidAlgebra.single_mul_single, mul_one, ← FreeMonoid.ofList_append,
    LinearEquiv.symm_apply_eq, h]

/-- **Concatenation has no zero divisors** (`𝔽₂[FreeMonoid Let163]` is a domain). -/
lemma cat163_eq_zero {v v' : V163} (h : cat163 v v' = 0) : v = 0 ∨ v' = 0 := by
  have h' : toMA163 v * toMA163 v' = 0 := by
    rw [cat163, LinearEquiv.symm_apply_eq, map_zero] at h
    exact h
  rcases mul_eq_zero.mp h' with h0 | h0
  · exact Or.inl ((LinearEquiv.map_eq_zero_iff _).mp h0)
  · exact Or.inr ((LinearEquiv.map_eq_zero_iff _).mp h0)

/-! ### (W1) Append-equivariance -/

/-- The corrections append the tail unchanged. -/
lemma corr163_append (u h : Let163) (t q : List Let163) :
    corr163 u h (t ++ q) = cat163 (corr163 u h t) (e163 q) := by
  unfold corr163
  split <;> simp [cat163_sum_left, cat163_add_left]

/-- A letter acting on `l ++ q` with `l` nonempty only sees `l`. -/
lemma act163_append (u : Let163) {l : List Let163} (hl : l ≠ []) (q : List Let163) :
    act163 u (l ++ q) = cat163 (act163 u l) (e163 q) := by
  obtain ⟨h, t, rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [List.cons_append]
  by_cases hk : kill163 u h
  · rw [act163_cons_of_kill _ hk, act163_cons_of_kill _ hk, cat163_zero_left]
  · rw [act163_cons_of_not_kill _ hk, act163_cons_of_not_kill _ hk, cat163_add_left,
      cat163_e163, corr163_append]
    rfl

lemma actL163_cat (u : Let163) {v : V163} (hv : v ∈ wordsSat163 (· ≠ [])) (v' : V163) :
    actL163 u (cat163 v v') = cat163 (actL163 u v) v' := by
  refine wordsSat163_induction (C := fun v => actL163 u (cat163 v v') = cat163 (actL163 u v) v')
    (by simp) (fun a b ha hb => by rw [cat163_add_left, map_add, ha, hb, map_add, cat163_add_left])
    (fun c a ha => by rw [cat163_smul_left, map_smul, ha, map_smul, cat163_smul_left])
    (fun l hl => ?_) hv
  induction v' using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [cat163_add_right, map_add, ha, hb, cat163_add_right]
  | single q c =>
      rw [← Finsupp.smul_single_one, cat163_smul_right, cat163_smul_right, map_smul,
        cat163_e163, actL163_e163, actL163_e163, act163_append u hl]

/-- **(W1)** On combinations of nonempty words, `ρ(r)` commutes with right concatenation. -/
lemma rho163_cat (r : R_163) {v : V163} (hv : v ∈ wordsSat163 (· ≠ [])) (v' : V163) :
    rho163 r (cat163 v v') = cat163 (rho163 r v) v' := by
  obtain ⟨z, rfl⟩ := mk163_surjective r
  induction z using FreeAlgebra.induction generalizing v with
  | grade0 c =>
      simp only [AlgHom.commutes, Module.algebraMap_end_apply, cat163_smul_left]
  | grade1 w =>
      change rho163 (v163 w) _ = cat163 (rho163 (v163 w) v) v'
      rw [rho163_v163, actL163_cat _ hv]
  | mul p q hp hq =>
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hq hv,
        hp (rho163_mem_wordsSat163_ne_nil _ hv)]
  | add p q hp hq =>
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp hv, hq hv,
        cat163_add_left]

/-! ### (W3) Birth levels -/

/-- The level at which a letter is born: `0` for base letters, `m + 1` for `x_S`, `y_S` with
`S ⊆ Σₘ`. -/
def Let163.birth : Let163 → ℕ
  | .g _ => 0
  | .x m _ => m + 1
  | .y m _ => m + 1

/-- A `Σₙ`-variable is born at level `≤ n`. -/
lemma birth_canonSig163_le : ∀ (n : ℕ) (s : Sig163 n), (canonSig163 n s).birth ≤ n
  | 0, _ => le_rfl
  | n + 1, Sum.inl s => (birth_canonSig163_le n s).trans (Nat.le_succ n)
  | _ + 1, Sum.inr (Sum.inl _) => le_rfl
  | _ + 1, Sum.inr (Sum.inr _) => le_rfl

lemma birth_canon163_le (v : Var163) : (canon163 v).birth ≤ v.1 :=
  birth_canonSig163_le v.1 v.2

/-! ### (W4) Fresh heads -/

/-- `y_S` (with `S ⊆ Σ_M`) kills no letter born at level `≤ M`. -/
lemma not_kill163_y_of_birth_le {M : ℕ} (S : Finset (Sig163 M)) {h : Let163}
    (hh : h.birth ≤ M) : ¬ kill163 (.y M S) h := by
  rintro (h1 | h2)
  · exact h1
  · cases h with
    | y m S' =>
        rcases h2 with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨s, _, hs⟩
        · cases hj
        · cases hj
        · have := birth_canonSig163_le m s
          rw [hs] at this
          change M + 1 ≤ m at this
          change m + 1 ≤ M at hh
          omega
    | _ => exact h2

/-- A `y`-letter acting on words whose heads it does not kill is left concatenation. -/
lemma actL163_vy_eq_cat {M : ℕ} (S : Finset (Sig163 M)) {v : V163}
    (hv : v ∈ wordsSat163 (fun q => ∀ h t, q = h :: t → ¬ kill163 (.y M S) h)) :
    actL163 (.y M S) v = cat163 (e163 [.y M S]) v := by
  refine wordsSat163_induction
    (C := fun v => actL163 (.y M S) v = cat163 (e163 [.y M S]) v) (by simp)
    (fun a b ha hb => by rw [map_add, ha, hb, cat163_add_right])
    (fun c a ha => by rw [map_smul, ha, cat163_smul_right]) (fun q hq => ?_) hv
  rw [actL163_e163, cat163_e163, List.singleton_append]
  cases q with
  | nil => rfl
  | cons h t => rw [act163_cons_of_not_kill _ (hq h t rfl), corr163_y, add_zero]

/-- "Every head is born at level `≤ M`". -/
def HeadBirth163 (M : ℕ) (q : List Let163) : Prop := ∀ h t, q = h :: t → h.birth ≤ M

/-- For `x ∈ adj163 T`, every word of `Phi163 x` has its head born at level `≤ lvl163 T`. -/
lemma Phi163_mem_headBirth {T : Finset Var163} {x : R_163} (hx : x ∈ adj163 T) :
    Phi163 x ∈ wordsSat163 (HeadBirth163 (lvl163 T)) := by
  refine rho163_mem_wordsSat163 (fun v hv q _ => ?_) hx
    (e163_mem_wordsSat163 (fun h t he => absurd he.symm (List.cons_ne_nil h t)))
  refine wordsSat163_mono ?_ (act163_mem_head (canon163 v) q)
  rintro _ ⟨h, t, rfl, hh⟩ h' t' he
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp he
  rcases hh with rfl | ⟨g, rfl⟩
  · exact (birth_canon163_le v).trans (Finset.le_sup (f := Sigma.fst) hv)
  · exact Nat.zero_le _

/-- **Right multiplication past a fresh `y`-letter is concatenation.**  If `x ∈ adj163 T` and
`w = y_S` with `S ⊆ Σ_M`, `M ≥ lvl163 T`, then `Φ(r w x) = Φ(r w) · Φ(x)` in the free monoid
algebra. -/
theorem Phi163_mul_vy_mul {T : Finset Var163} {x : R_163} (hx : x ∈ adj163 T) {M : ℕ}
    (hM : lvl163 T ≤ M) (S : Finset (Sig163 M)) (r : R_163) :
    Phi163 (r * v163 (vy S) * x) = cat163 (Phi163 (r * v163 (vy S))) (Phi163 x) := by
  have hy : actL163 (.y M S) (Phi163 x) = cat163 (e163 [.y M S]) (Phi163 x) :=
    actL163_vy_eq_cat S (wordsSat163_mono
      (fun q hq h t he => not_kill163_y_of_birth_le S ((hq h t he).trans hM))
      (Phi163_mem_headBirth hx))
  have hw : Phi163 (r * v163 (vy S)) = rho163 r (e163 [.y M S]) := by
    rw [Phi163, map_mul, mul_apply_eq_comp, rho163_v163, canon163_vy, actL163_e163,
      act163_nil]
  rw [mul_assoc, Phi163, map_mul, mul_apply_eq_comp, ← Phi163, Phi163_mul_v163, canon163_vy,
    hy, rho163_cat r (e163_mem_wordsSat163 (List.cons_ne_nil _ _)), hw]

end DartLean
