module

public import DartLean.Slop.Annihilators.Annihilator
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Bezout
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.Algebra.Module.FinitePresentation

/-!
# Bézout + finitely generated annihilators ⟹ coherent

DART's stated reason for coherence of several rings (`RING_000047`, `RING_000179`, …) is always
the same two-step recipe: *"the finitely generated ideals are principal, and `ann(g)` is
principal (or at least finitely generated) too"*.  This file turns that recipe into a lemma.

* `finitePresentation_span_singleton` — a principal left ideal `R∙g` is finitely presented as soon
  as its left annihilator is finitely generated (it is `R ⧸ ann(g)`).
* `coherent_of_isBezout_of_fg_annihilator` — a Bézout ring all of whose element left annihilators
  are finitely generated is coherent, i.e. satisfies `P_87.left`.

None of this needs commutativity (`RING_000154` is noncommutative).  Nothing here is
DART-specific.
-/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- **A principal ideal with a finitely generated annihilator is finitely presented.**
`(g) ≅ R ⧸ ann(g)` as `R`-modules, via `r ↦ r · g`. -/
theorem finitePresentation_span_singleton {g : R}
    (hg : (leftAnnihilator ({g} : Set R)).FG) :
    Module.FinitePresentation R (Ideal.span ({g} : Set R)) := by
  set f : R →ₗ[R] R := LinearMap.toSpanSingleton R R g with hf
  have hker : LinearMap.ker f = leftAnnihilator ({g} : Set R) := by
    ext r
    simp [hf, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hrange : LinearMap.range f = Ideal.span ({g} : Set R) := by
    rw [hf, ← LinearMap.span_singleton_eq_range, Ideal.submodule_span_eq]
  have : Module.FinitePresentation R (R ⧸ LinearMap.ker f) := by
    rw [hker]
    exact Module.FinitePresentation.quotient (M := R) hg
  have : Module.FinitePresentation R (LinearMap.range f) :=
    Module.FinitePresentation.of_equiv f.quotKerEquivRange
  exact Module.FinitePresentation.of_equiv (LinearEquiv.ofEq _ _ hrange)

/-- **A Bézout ring whose element annihilators are all finitely generated is coherent.**
This is exactly DART's recurring reason for coherence: finitely generated ideals are principal,
and the annihilator of the generator is finitely generated, so `(g) ≅ R ⧸ ann(g)` is finitely
presented. -/
theorem coherent_of_isBezout_of_fg_annihilator [IsBezout R]
    (h : ∀ g : R, (leftAnnihilator ({g} : Set R)).FG) :
    ∀ I : Ideal R, I.FG → Module.FinitePresentation R I := by
  intro I hI
  obtain ⟨g, hg⟩ := (IsBezout.isPrincipal_of_FG I hI).principal
  have hg' : I = Ideal.span ({g} : Set R) := hg
  rw [hg']
  exact finitePresentation_span_singleton (h g)

/-! ### Products

Both halves of the recipe survive an arbitrary product, so a product of principal ideal rings
(more generally, a Bézout product with principal annihilators) is coherent. -/

section Pi

variable {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)]

/-- **An arbitrary product of Bézout rings is Bézout.**  Pick a generator `d i` of
`(x i, y i)` in each coordinate; the Bézout coefficients and the quotients can be chosen
coordinatewise, and assemble into a global identity `(x, y) = (d)`. -/
theorem isBezout_pi_of_forall [∀ i, IsBezout (A i)] : IsBezout (∀ i, A i) := by
  classical
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro x y
  have hgen : ∀ i, ∃ d : A i, Ideal.span ({x i, y i} : Set (A i)) = Ideal.span {d} :=
    fun i => (IsBezout.span_pair_isPrincipal (x i) (y i)).principal
  choose d hd using hgen
  have hd_mem : ∀ i, d i ∈ Ideal.span ({x i, y i} : Set (A i)) :=
    fun i => (hd i).ge (Ideal.mem_span_singleton_self _)
  have hx_mem : ∀ i, x i ∈ Ideal.span ({d i} : Set (A i)) :=
    fun i => (hd i).le (Ideal.subset_span (by simp))
  have hy_mem : ∀ i, y i ∈ Ideal.span ({d i} : Set (A i)) :=
    fun i => (hd i).le (Ideal.subset_span (by simp))
  simp only [Ideal.mem_span_pair] at hd_mem
  simp only [Ideal.mem_span_singleton'] at hx_mem hy_mem
  choose p q hpq using hd_mem
  choose a ha using hx_mem
  choose b hb using hy_mem
  refine ⟨⟨d, le_antisymm ?_ ?_⟩⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.mem_span_singleton'.mpr ⟨a, funext ha⟩,
      Ideal.mem_span_singleton'.mpr ⟨b, funext hb⟩⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_pair.mpr ⟨p, q, funext hpq⟩

/-- In a product ring the annihilator of an element is the product of the coordinate
annihilators, hence **principal** as soon as each coordinate ring is a principal ideal ring. -/
theorem leftAnnihilator_pi_eq_span [∀ i, IsPrincipalIdealRing (A i)] (g : ∀ i, A i) :
    ∃ c : ∀ i, A i, leftAnnihilator ({g} : Set (∀ i, A i)) = Ideal.span {c} := by
  classical
  have h : ∀ i, ∃ c : A i, leftAnnihilator ({g i} : Set (A i)) = Ideal.span {c} :=
    fun i => IsPrincipalIdealRing.principal (leftAnnihilator ({g i} : Set (A i))) |>.principal
  choose c hc using h
  refine ⟨c, le_antisymm ?_ ?_⟩
  · intro r hr
    have hr' : ∀ i, r i * g i = 0 := by
      intro i
      have := mem_leftAnnihilator_singleton.mp hr
      exact congrFun this i
    have hmem : ∀ i, r i ∈ Ideal.span ({c i} : Set (A i)) := by
      intro i
      rw [← hc i]
      exact mem_leftAnnihilator_singleton.mpr (hr' i)
    simp only [Ideal.mem_span_singleton'] at hmem
    choose s hs using hmem
    exact Ideal.mem_span_singleton'.mpr ⟨s, funext hs⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    refine mem_leftAnnihilator_singleton.mpr (funext fun i => ?_)
    have : c i ∈ leftAnnihilator ({g i} : Set (A i)) := by
      rw [hc i]; exact Ideal.mem_span_singleton_self _
    exact mem_leftAnnihilator_singleton.mp this

theorem fg_leftAnnihilator_pi [∀ i, IsPrincipalIdealRing (A i)] (g : ∀ i, A i) :
    (leftAnnihilator ({g} : Set (∀ i, A i))).FG := by
  obtain ⟨c, hc⟩ := leftAnnihilator_pi_eq_span g
  exact ⟨{c}, by simpa using hc.symm⟩

/-- **A product of principal ideal rings is coherent.**  (It is Bézout by
`isBezout_pi_of_forall`, and every element annihilator is principal by
`leftAnnihilator_pi_eq_span`.) -/
theorem coherent_pi_of_isPrincipalIdealRing [∀ i, IsPrincipalIdealRing (A i)] :
    ∀ I : Ideal (∀ i, A i), I.FG → Module.FinitePresentation (∀ i, A i) I := by
  have : IsBezout (∀ i, A i) := isBezout_pi_of_forall
  exact coherent_of_isBezout_of_fg_annihilator fg_leftAnnihilator_pi

end Pi

end DartLean
