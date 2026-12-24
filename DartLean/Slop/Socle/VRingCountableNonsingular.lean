module

public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.Socle.MaxRingOrthogonalIdempotents
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

universe u

namespace DartLean

/-! # Rings with a faithful countable Baer module

**Counting lemma** (`exists_injective_of_baer_chain`).  Let `S` be a Baer module, `A₀ ≤ A₁ ≤ ⋯`
left ideals, and `yₙ ∈ S` with `Aₙ yₙ = 0` but `aₙ yₙ ≠ 0` for some `aₙ ∈ Aₙ₊₁`.  For `B ⊆ ℕ` the
map `z ↦ ∑_{k ∈ B} z yₖ` (a finite sum on the left ideal of `z` with `z yₖ = 0` for almost all `k`,
which contains every `Aₙ`) extends to `R`, i.e. is `z ↦ z ξ_B`; and `B ↦ ξ_B` is injective (compare
at `aₖ` for the least `k` where `B` and `B'` differ).  So `|S| ≥ 2^ℵ₀`.  This is the "injective of
size `< 2^ℵ₀` is Σ-injective" lemma in the form used here.

**Main theorem** (`FaithfulCountable`).  Let `T` have a faithful module `S` that is countable, Baer,
and transitive (`T s = S` for `s ≠ 0`, e.g. simple).  Then `T` is prime; it has ACC on left
annihilators (counting lemma: `l_T(X) = ann_T(X S)`); it has finite left uniform dimension
(`MaxRingIND.exists_injective_set_of_baer`); so it is semiprime left Goldie, and every nonzero
two-sided ideal contains a regular element (Goldie's theorem, `DartLean/Slop/ChainConditions/Goldie.lean`).
-/

namespace VRingCountableNonsingular

open Function Goldie

section Counting

variable {T : Type*} [Ring T] {S : Type*} [AddCommGroup S] [Module T S]

/-- **Counting lemma.**  A strictly growing chain of left ideals detected by elements of a Baer
module `S` yields an injection `Set ℕ ↪ S`. -/
theorem exists_injective_of_baer_chain (hB : Module.Baer T S) (A : ℕ → Ideal T)
    (hA : Monotone A) (y : ℕ → S) (hy : ∀ n, ∀ b ∈ A n, b • y n = 0) (a : ℕ → T)
    (ha : ∀ n, a n ∈ A (n + 1)) (hay : ∀ n, a n • y n ≠ 0) :
    ∃ F : Set ℕ → S, Injective F := by
  classical
  let L : Ideal T :=
    { carrier := {z | (Function.support fun i => z • y i).Finite}
      add_mem' := fun {p q} hp hq => by
        refine (hp.union hq).subset fun i hi => ?_
        by_contra hc
        simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
        exact hi (by simp [add_smul, hc.1, hc.2])
      zero_mem' := by simp
      smul_mem' := fun c z hz => by
        refine hz.subset fun i hi => ?_
        simp only [Function.mem_support, smul_eq_mul] at hi ⊢
        intro h0
        exact hi (by rw [mul_smul, h0, smul_zero]) }
  have hAL : ∀ n, ∀ b ∈ A n, b ∈ L := by
    intro n b hb
    refine (Set.finite_lt_nat n).subset fun i hi => ?_
    by_contra hc
    exact hi (hy i b (hA (not_lt.mp hc) hb))
  let v : Set ℕ → ℕ → S := fun B i => if i ∈ B then y i else 0
  have hsupp : ∀ B, ∀ z ∈ L, (Function.support fun i => z • v B i).Finite := fun B z hz =>
    (show (Function.support fun i => z • y i).Finite from hz).subset fun i hi => by
      simp only [Function.mem_support, v] at hi ⊢
      intro h0
      split_ifs at hi with h
      · exact hi h0
      · exact hi (smul_zero z)
  let g : Set ℕ → (L →ₗ[T] S) := fun B =>
    { toFun := fun z => ∑ᶠ i, (z : T) • v B i
      map_add' := fun p q => by
        simp only [Submodule.coe_add, add_smul]
        exact finsum_add_distrib (hsupp B p p.property) (hsupp B q q.property)
      map_smul' := fun c z => by
        change ∑ᶠ i, (c * z) • v B i = c • ∑ᶠ i, (z : T) • v B i
        rw [← smulAddHom_apply, (smulAddHom T S c).map_finsum (hsupp B z z.property)]
        simp only [smulAddHom_apply, mul_smul] }
  choose G hG using fun B => hB L (g B)
  refine ⟨fun B => G B 1, fun B B' hBB' => ?_⟩
  simp only at hBB'
  have hGz : ∀ (C : Set ℕ) (z : T), G C z = z • G C 1 := fun C z => by
    rw [← map_smul, smul_eq_mul, mul_one]
  -- agreement of the two sums on `L`
  have hagree : ∀ z (hz : z ∈ L), ∑ᶠ i, z • v B i = ∑ᶠ i, z • v B' i := by
    intro z hz
    have h1 := hG B z hz
    have h2 := hG B' z hz
    rw [hGz, hBB', ← hGz, h2] at h1
    exact h1.symm
  have hstep : ∀ k, (∀ j < k, (j ∈ B ↔ j ∈ B')) → (k ∈ B ↔ k ∈ B') := by
    intro k ih
    have hak : a k ∈ L := hAL (k + 1) (a k) (ha k)
    have hzero : ∀ j, k < j → a k • y j = 0 := fun j hj =>
      hy j (a k) (hA (Nat.succ_le_of_lt hj) (ha k))
    have hdiff : ∑ᶠ i, (a k • v B i - a k • v B' i) = a k • v B k - a k • v B' k := by
      refine finsum_eq_single _ k fun i hi => ?_
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · simp only [v, ih i hlt, sub_self]
      · simp only [v]
        split_ifs <;> simp [hzero i hgt]
    rw [finsum_sub_distrib (hsupp B _ hak) (hsupp B' _ hak), hagree _ hak, sub_self] at hdiff
    constructor
    · intro hk
      by_contra hk'
      apply hay k
      simp only [v, hk, hk', ite_true, ite_false, smul_zero, sub_zero] at hdiff
      exact hdiff.symm
    · intro hk'
      by_contra hk
      apply hay k
      simp only [v, hk, hk', ite_true, ite_false, smul_zero, zero_sub] at hdiff
      exact neg_eq_zero.mp hdiff.symm
  ext k
  induction k using Nat.strong_induction_on with
  | _ k ih => exact hstep k ih

omit [AddCommGroup S] [Module T S] in
/-- No injection `Set ℕ ↪ S` into a countable `S` (Cantor). -/
theorem false_of_injective [Countable S] (F : Set ℕ → S) (hF : Injective F) : False := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat S
  exact Function.cantor_injective (f ∘ F) (hf.comp hF)

end Counting

section FaithfulCountable

variable {T : Type*} [Ring T] {S : Type*} [AddCommGroup S] [Module T S] [Countable S]
  (hB : Module.Baer T S) (hfaith : ∀ t : T, (∀ s : S, t • s = 0) → t = 0)
  (htrans : ∀ s : S, s ≠ 0 → ∀ s' : S, ∃ t : T, t • s = s')

omit [Countable S] in
include hfaith htrans in
/-- A ring with a faithful transitive module is prime. -/
theorem prime_of_faithful (a b : T) (hab : ∀ r : T, a * r * b = 0) : a = 0 ∨ b = 0 := by
  by_cases hb : b = 0
  · exact Or.inr hb
  left
  have : ∃ s : S, b • s ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (hfaith b h)
  obtain ⟨s, hs⟩ := this
  refine hfaith a fun s' => ?_
  obtain ⟨r, rfl⟩ := htrans _ hs s'
  rw [← mul_smul, ← mul_smul, hab, zero_smul]

include hB hfaith in
/-- ACC on left annihilators, from the counting lemma. -/
theorem wellFoundedGT_leftAnnihilator_of_faithful :
    WellFoundedGT {J : Ideal T // ∃ X : Set T, J = leftAnnihilator X} := by
  refine wellFoundedGT_of_forall_not_strictMono fun f hf => ?_
  have hlt : ∀ n, (f n).val < (f (n + 1)).val := fun n => hf (Nat.lt_succ_self n)
  have hex : ∀ n, ∃ b ∈ (f (n + 1)).val, ∃ x : T, (∀ c ∈ (f n).val, c * x = 0) ∧
      ∃ s : S, (b * x) • s ≠ 0 := by
    intro n
    obtain ⟨b, hb, hbn⟩ := exists_mem_notMem_of_lt (hlt n)
    obtain ⟨X, hX⟩ := (f n).property
    rw [hX, mem_leftAnnihilator] at hbn
    push Not at hbn
    obtain ⟨x, hx, hbx⟩ := hbn
    refine ⟨b, hb, x, fun c hc => ?_, ?_⟩
    · rw [hX] at hc
      exact hc x hx
    · by_contra h
      push Not at h
      exact hbx (hfaith _ h)
  choose b hb x hx s hs using hex
  obtain ⟨F, hF⟩ := exists_injective_of_baer_chain hB (fun n => (f n).val)
    (fun m n hmn => hf.monotone hmn) (fun n => x n • s n)
    (fun n c hc => by rw [← mul_smul, hx n c hc, zero_smul]) b hb
    (fun n => by rw [← mul_smul]; exact hs n)
  exact false_of_injective F hF

include hB hfaith in
/-- Finite left uniform dimension, from `MaxRingIND.exists_injective_set_of_baer`. -/
theorem hasFiniteUniformDimension_of_faithful : HasFiniteUniformDimension T T := by
  rintro ⟨f, hne, hind⟩
  have hwit : ∀ i, ∃ y ∈ f i, ∃ m : S, y • m ≠ 0 := by
    intro i
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp (hne i)
    refine ⟨y, hy, ?_⟩
    by_contra h
    push Not at h
    exact hy0 (hfaith y h)
  obtain ⟨F, hF⟩ := MaxRingIND.exists_injective_set_of_baer hB LinearMap.id
    (fun m => ⟨m, rfl⟩) f hind hwit
  exact false_of_injective F hF

include hB hfaith htrans in
/-- **Regular element form.**  Every nonzero two-sided ideal of `T` contains a
regular element. -/
theorem exists_mem_nonZeroDivisors_of_faithful {I : Ideal T} (hIr : ∀ a ∈ I, ∀ r : T, a * r ∈ I)
    (hI : I ≠ ⊥) : ∃ c ∈ I, c ∈ nonZeroDivisors T := by
  have hprime := prime_of_faithful hfaith htrans
  have hsemi := semiprime_of_prime hprime
  exact exists_mem_nonZeroDivisors_of_isEssential hsemi
    (isLeftNonsingular_of_semiprime hsemi (wellFoundedGT_leftAnnihilator_of_faithful hB hfaith))
    (hasFiniteUniformDimension_of_faithful hB hfaith) (isEssential_of_prime hprime hIr hI)

end FaithfulCountable

section Main

variable {R : Type u} [Ring R]

/-- The image `T ⊆ End(S)` of `R` acting on `S` inherits the Baer property. -/
theorem baer_range {S : Type*} [AddCommGroup S] [Module R S] (hB : Module.Baer R S) :
    Module.Baer (Module.toAddMonoidEnd R S).range S := by
  set φ := (Module.toAddMonoidEnd R S).rangeRestrict
  have hφ : ∀ (r : R) (s : S), φ r • s = r • s := fun _ _ => rfl
  have hsurj : Surjective φ := RingHom.rangeRestrict_surjective _
  intro I g
  let I' : Ideal R :=
    { carrier := {x | φ x ∈ I}
      add_mem' := fun {p q} hp hq => by
        simp only [Set.mem_ofPred_eq, map_add] at hp hq ⊢; exact I.add_mem hp hq
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at hx ⊢
        exact I.mul_mem_left _ hx }
  let g' : I' →ₗ[R] S :=
    { toFun := fun x => g ⟨φ x, x.property⟩
      map_add' := fun p q => by
        rw [← map_add]; congr 1; ext; simp
      map_smul' := fun c x => by
        change g ⟨φ (c * x), _⟩ = c • g ⟨φ x, x.property⟩
        rw [← hφ, ← map_smul]; congr 1; ext; simp [smul_eq_mul] }
  obtain ⟨G, hG⟩ := hB I' g'
  refine ⟨LinearMap.toSpanSingleton _ S (G 1), fun t ht => ?_⟩
  obtain ⟨x, rfl⟩ := hsurj t
  rw [LinearMap.toSpanSingleton_apply, hφ, ← map_smul, smul_eq_mul, mul_one]
  exact hG x ht

end Main

end VRingCountableNonsingular

end DartLean
