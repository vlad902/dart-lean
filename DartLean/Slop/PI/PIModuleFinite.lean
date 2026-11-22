module

public import DartLean.Slop.PI.PIStandardIdentity
public import Mathlib.RingTheory.Finiteness.Defs

/-! # Module-finite algebras are PI

P_51: module-finite ⟹ PI. Used for quaternion, Clifford, group-algebra and triangular cells.
-/

@[expose] public section

universe u v

namespace DartLean

namespace P51

/-- **A ring that is module-finite over a central commutative subring is a PI ring.**

This is the packaged form of `P51.P_51_of_span`: a `Module.Finite A B` hypothesis produces a
finite generating set of `B` over `A`, and `P_51_of_span` turns any such set of size `k` into the
standard identity `s_{k+1}`.  No basis, no freeness, no field is needed — only that `A` is
commutative and acts centrally (an `Algebra A B` instance).

Typical uses: finite-dimensional algebras over a field (quaternions, group algebras of finite
groups, Clifford algebras of finite-dimensional quadratic spaces), and more generally any ring
finitely generated as a module over a central subring (Azumaya algebras, orders). -/
theorem P_51_of_moduleFinite (A : Type v) [CommRing A] (B : Type u) [Ring B] [Algebra A B]
    [Module.Finite A B] : P_51 B := by
  classical
  obtain ⟨s, hs⟩ : (⊤ : Submodule A B).FG := Module.Finite.fg_top
  refine P_51_of_span A (E := {x // x ∈ s}) (fun e => e.val) fun b => ?_
  have hb : b ∈ Submodule.span A (s : Set B) := by rw [hs]; trivial
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hb
  exact ⟨fun e => f e.val, by rw [← hf, ← Finset.sum_coe_sort s (fun i => f i • i)]⟩

end P51

end DartLean
