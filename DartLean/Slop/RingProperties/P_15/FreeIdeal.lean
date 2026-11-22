module

public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD

@[expose] public section

universe u

namespace DartLean

/-! # Free ideals of a commutative domain are principal

"Commutative semifir ⟺ Bézout domain" in the form `MP_9_P_15` needs: free ideals of a commutative
domain are exactly the principal ones. -/

namespace P15

/-- **A free ideal of a commutative domain is principal.**  A basis of `I ≤ R` can have at most
one element: two distinct basis vectors `x = b i`, `y = b j` satisfy the nontrivial relation
`y • b i - x • b j = 0` (it is `yx - xy = 0` inside `R`), and linear independence would then force
`y = 0`, contradicting `Basis.ne_zero`.  This is the commutative shadow of "a semifir has weak
algorithm rank ≤ 1"; Cohn, *Free Ideal Rings and Localization in General Rings*, CUP NMM 3 (2006),
§1.4 (a commutative semifir is exactly a Bézout domain). -/
theorem exists_span_singleton_of_free {R : Type u} [CommRing R] [IsDomain R]
    (I : Ideal R) (hfree : Module.Free R I) : ∃ a : R, I = Ideal.span {a} := by
  classical
  have _ : Module.Free R I := hfree
  set b := Module.Free.chooseBasis R I with hb
  have hsub : Subsingleton (Module.Free.ChooseBasisIndex R I) := by
    refine ⟨fun i j ↦ ?_⟩
    by_contra hij
    have hrel : ((b j : R)) • b i - ((b i : R)) • b j = 0 := by
      apply Subtype.ext
      simp [mul_comm]
    have hli := b.linearIndependent
    rw [linearIndependent_iff'] at hli
    have hsum : ∑ k ∈ ({i, j} : Finset _),
        (fun k ↦ if k = i then ((b j : R)) else -((b i : R))) k • b k = 0 := by
      rw [Finset.sum_pair hij]
      simpa [Ne.symm hij, sub_eq_add_neg] using hrel
    have hzero : ((b j : R)) = 0 := by simpa using hli {i, j} _ hsum i (by simp)
    exact b.ne_zero j (Subtype.ext hzero)
  by_cases hne : Nonempty (Module.Free.ChooseBasisIndex R I)
  · obtain ⟨i⟩ := hne
    refine ⟨(b i : R), le_antisymm (fun x hx ↦ ?_) ?_⟩
    · have hspan : (⟨x, hx⟩ : I) ∈ Submodule.span R (Set.range b) := by
        rw [b.span_eq]; trivial
      have hrange : Set.range b = {b i} := by
        ext y
        constructor
        · rintro ⟨k, rfl⟩; rw [Subsingleton.elim k i]; rfl
        · rintro rfl; exact ⟨i, rfl⟩
      rw [hrange, Submodule.mem_span_singleton] at hspan
      obtain ⟨c, hc⟩ := hspan
      exact Ideal.mem_span_singleton.mpr ⟨c, by
        have := congrArg (Subtype.val) hc
        simpa [mul_comm] using this.symm⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact (b i).property
  · refine ⟨0, le_antisymm (fun x hx ↦ ?_) (by simp)⟩
    have : (⟨x, hx⟩ : I) = 0 := by
      have hspan : (⟨x, hx⟩ : I) ∈ Submodule.span R (Set.range b) := by
        rw [b.span_eq]; trivial
      have hrange : Set.range b = (∅ : Set I) := by
        ext y; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
        rintro ⟨k, _⟩; exact hne ⟨k⟩
      rw [hrange, Submodule.span_empty, Submodule.mem_bot] at hspan
      exact hspan
    have hx0 : x = 0 := congrArg Subtype.val this
    simp [hx0]

/-- A principal ideal of a commutative domain is a free module: `⊥` is free on the empty basis,
and a nonzero `span {a}` is `≃ₗ R` by `LinearEquiv.toSpanNonzeroSingleton`. -/
theorem free_span_singleton {T : Type u} [CommRing T] [IsDomain T] (a : T) :
    Module.Free T (Ideal.span {a}) := by
  by_cases ha : a = 0
  · subst ha
    rw [show (Ideal.span {(0 : T)}) = ⊥ from Ideal.span_singleton_eq_bot.mpr rfl]
    infer_instance
  · exact Module.Free.of_equiv (LinearEquiv.toSpanNonzeroSingleton T T a ha)

end P15

end DartLean
