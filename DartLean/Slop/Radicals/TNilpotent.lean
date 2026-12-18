module

public import DartLean.Slop.RingProperties.P_97.Def
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Artinian.Module
public import TauCeti.RingTheory.Jacobson.TNilpotent
public import Mathlib.RingTheory.Jacobson.Radical

/-! # Left T-nilpotence

`IsLeftTNilpotent` is `TauCeti.IsLeftTNilpotent` on the underlying set of an ideal, plus
Nakayama's lemma for it.
-/

@[expose] public section

universe u v

namespace DartLean

variable {R : Type u} [Ring R]

/-- **Left T-nilpotence** of an ideal `J`, spelled exactly as in `P_97.left`: for every sequence
`f : ℕ → J` there is an `n` with `f 0 * f 1 * ⋯ * f (n - 1) = 0` (products in *index* order).

This is `TauCeti.IsLeftTNilpotent` on the underlying set of `J`, so the Nakayama-type lemmas below
can be stated for a general ideal. -/
abbrev IsLeftTNilpotent (J : Ideal R) : Prop := TauCeti.IsLeftTNilpotent (J : Set R)

/-- `DartLean.IsLeftTNilpotent` is Tau Ceti's `TauCeti.IsLeftTNilpotent` on the underlying set. -/
theorem isLeftTNilpotent_iff_tc {J : Ideal R} :
    IsLeftTNilpotent J ↔ TauCeti.IsLeftTNilpotent (J : Set R) := Iff.rfl

/-- The `n + 1`-indexed spelling of left T-nilpotence, as `P_97.left` states it.
The existential absorbs the shift between `Fin (n + 1)` and `List.range n` products. -/
theorem isLeftTNilpotent_iff_old {J : Ideal R} :
    IsLeftTNilpotent J ↔
      ∀ f : ℕ → R, (∀ i, f i ∈ J) → ∃ n : ℕ,
        (List.ofFn (fun i : Fin (n + 1) => f i)).prod = 0 := by
  constructor
  · intro h f hf
    obtain ⟨n, hn⟩ := (TauCeti.isLeftTNilpotent_iff.mp h) f hf
    refine ⟨n, ?_⟩
    rw [show (List.ofFn (fun i : Fin (n + 1) => f i)).prod
        = ((List.range (n + 1)).map f).prod by rw [List.ofFn_eq_pmap, List.pmap_eq_map],
      List.range_succ, List.map_append, List.prod_append, hn]
    simp
  · intro h
    refine TauCeti.isLeftTNilpotent_iff.mpr fun f hf => ?_
    obtain ⟨n, hn⟩ := h f hf
    refine ⟨n + 1, ?_⟩
    rw [← show (List.ofFn (fun i : Fin (n + 1) => f i)).prod
        = ((List.range (n + 1)).map f).prod by rw [List.ofFn_eq_pmap, List.pmap_eq_map]]
    exact hn

/-- Introduction rule for `IsLeftTNilpotent` from the `n + 1`-indexed spelling. -/
theorem isLeftTNilpotent_of_forall_ofFn {J : Ideal R}
    (h : ∀ f : ℕ → R, (∀ i, f i ∈ J) → ∃ n : ℕ,
      (List.ofFn (fun i : Fin (n + 1) => f i)).prod = 0) : IsLeftTNilpotent J :=
  isLeftTNilpotent_iff_old.mpr h

/-- **Nakayama's lemma for a left T-nilpotent ideal** (no finite generation needed).

Lam, *A First Course in Noncommutative Rings* (2nd ed., GTM 131), Theorem (23.16), p. 342,
implication (1) ⟹ (2), mirrored to this repo's left-handed convention: if `J` is left T-nilpotent
then `J • M ≠ M` for every nonzero left module `M`. -/
theorem smul_top_ne_top_of_isLeftTNilpotent {J : Ideal R} (hT : IsLeftTNilpotent J)
    {M : Type v} [AddCommGroup M] [Module R M] [Nontrivial M] :
    J • (⊤ : Submodule R M) ≠ ⊤ := fun hJM =>
  not_subsingleton_iff_nontrivial.mpr inferInstance
    (TauCeti.IsLeftTNilpotent.subsingleton_of_smul_top_eq_top hT hJM)

/-- A **left perfect ring is a left max ring**: if `R ⧸ J(R)` is Artinian (semilocal, `P_24`) and
`J(R)` is left T-nilpotent (`P_97.left`), then every nonzero left `R`-module has a maximal
submodule (`P_148.left`).

This is the "easy" half of Bass's Theorem P for the max-ring conjunct, and the converse of
Hamsher's `T_388`.  The proof is the classical three-step argument:

1. `N := J • M ≠ M` by `smul_top_ne_top_of_isLeftTNilpotent` (Lam (23.16));
2. `M ⧸ N` is a nonzero module annihilated by `J`, i.e. a module over `R ⧸ J`, which is
   *semisimple* because it is Artinian and semiprimitive; a semisimple module has a coatom
   (`IsSemisimpleModule.isCoatomic_submodule`);
3. pulling that coatom back along `M ↠ M ⧸ N ↠ (M ⧸ N) ⧸ P` — a surjection onto a simple
   module — gives a coatom of `Submodule R M` as the kernel. -/
theorem exists_isCoatom_of_isArtinianQuotient_of_isLeftTNilpotent
    (hsemi : IsArtinianRing (R ⧸ Ring.jacobson R))
    (hT : IsLeftTNilpotent (Ring.jacobson R))
    (M : Type v) [AddCommGroup M] [Module R M] [Nontrivial M] :
    ∃ N : Submodule R M, IsCoatom N := by
  set J : Ideal R := Ring.jacobson R with hJ
  set N : Submodule R M := J • (⊤ : Submodule R M) with hN
  have hNtop : N ≠ ⊤ := smul_top_ne_top_of_isLeftTNilpotent hT
  have hnt : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hNtop
  -- `M ⧸ N` is annihilated by `J`, hence an `R ⧸ J`-module.
  have htors : Module.IsTorsionBySet R (M ⧸ N) (J : Set R) := by
    rw [Module.isTorsionBySet_quotient_iff]
    intro y r hr
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  let _ := htors.module
  -- `R ⧸ J` is Artinian and semiprimitive, hence semisimple.
  have : IsSemisimpleRing (R ⧸ J) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  have : IsSemisimpleModule R (M ⧸ N) :=
    htors.isSemisimpleModule_iff.mp (IsSemisimpleRing.isSemisimpleModule)
  -- A nonzero semisimple module has a maximal submodule.
  obtain htop | ⟨P, hP, -⟩ :=
    IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Submodule R (M ⧸ N))
  · exact absurd htop bot_ne_top
  · have : IsSimpleModule R ((M ⧸ N) ⧸ P) := isSimpleModule_iff_isCoatom.mpr hP
    exact ⟨LinearMap.ker (P.mkQ ∘ₗ N.mkQ),
      LinearMap.isCoatom_ker_of_surjective (P.mkQ_surjective.comp N.mkQ_surjective)⟩

/-- A fixed finite alphabet in an index-order T-nilpotent radical has a bound
on the length of its nonzero words. -/
theorem exists_radical_word_bound (hT : P_97.left R)
    (S : Finset R) (hS : ∀ s ∈ S, s ∈ Ring.jacobson R) :
    ∃ n : ℕ, ∀ xs : List R, xs.length = n → (∀ x ∈ xs, x ∈ S) → xs.prod = 0 := by
  classical
  let Productive (p : R) := ∀ n : ℕ, ∃ xs : List R, xs.length = n ∧
    (∀ x ∈ xs, x ∈ S) ∧ p * xs.prod ≠ 0
  by_contra hc
  push Not at hc
  have hp₀ : Productive 1 := by
    intro n
    obtain ⟨xs, hn, hm, hne⟩ := hc n
    exact ⟨xs, hn, hm, by simpa using hne⟩
  have extend (p : R) (hp : Productive p) :
      ∃ s ∈ S, Productive (p * s) := by
    by_contra hf
    push Not at hf
    have bound (s : S) : ∃ n : ℕ, ∀ xs : List R, xs.length = n →
        (∀ x ∈ xs, x ∈ S) → (p * s.val) * xs.prod = 0 := by
      have hb := hf s.val s.property
      dsimp [Productive] at hb
      push Not at hb
      exact hb
    choose len hlen using bound
    let N := ∑ s : S, len s
    obtain ⟨xs, hn, hmem, hne⟩ := hp (N + 1)
    cases xs with
    | nil => simp at hn
    | cons s xs =>
      let a : S := ⟨s, hmem s List.mem_cons_self⟩
      have hle : len a ≤ xs.length := by
        have hN : len a ≤ N := Finset.single_le_sum (fun i _ => Nat.zero_le (len i))
          (Finset.mem_univ a)
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hn
        exact hn ▸ hN
      have ht := hlen a (xs.take (len a))
        (by simp [List.length_take, Nat.min_eq_left hle])
        (fun x hx => hmem x (List.mem_cons_of_mem _ (List.mem_of_mem_take hx)))
      apply hne
      rw [List.prod_cons, ← mul_assoc, ← List.prod_take_mul_prod_drop xs (len a), ← mul_assoc]
      change ((p * a.val) * (List.take (len a) xs).prod) * (List.drop (len a) xs).prod = 0
      rw [ht, zero_mul]
  let State := {p : R // Productive p}
  choose letter hletter hprod using fun q : State => extend q.val q.property
  let step (q : State) : State := ⟨q.val * letter q, hprod q⟩
  let seq (n : ℕ) := step^[n] ⟨1, hp₀⟩
  let coeff (n : ℕ) := letter (seq n)
  have hstep (n : ℕ) : (seq (n + 1)).val = (seq n).val * coeff n := by
    simp only [seq, Function.iterate_succ_apply', step, coeff]
  have heq (n : ℕ) : (seq n).val = (List.ofFn (fun i : Fin n => coeff i)).prod := by
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      rw [hstep, ih, List.ofFn_succ_last, List.prod_append, List.prod_singleton]
      rfl
  obtain ⟨n, hn⟩ := hT coeff (fun i => hS _ (hletter (seq i)))
  obtain ⟨_, hm, _, hne⟩ := (seq (n + 1)).property 0
  have hz : (seq (n + 1)).val = 0 := (heq _).trans hn
  exact hne (by rw [hz, zero_mul])

/-- Left T-nilpotence of the Jacobson radical passes to quotients by two-sided ideals contained
in the radical. -/
theorem P_97_left_quotient_of_le_jacobson (I : Ideal R) [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) (hT : P_97.left R) : P_97.left (R ⧸ I) := by
  let π := Ideal.Quotient.mk I
  intro b hb
  have hlift (n : ℕ) : ∃ c ∈ Ring.jacobson R, π c = b n := by
    have h := hb n
    rw [Ring.jacobson_quotient_of_le hI] at h
    exact h
  choose c hc hπ using hlift
  obtain ⟨n, hn⟩ := hT c hc
  refine ⟨n, ?_⟩
  simpa only [map_list_prod, map_zero, List.map_ofFn, Function.comp_def, hπ] using congrArg π hn

end DartLean
