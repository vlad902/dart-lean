module

public import DartLean.Slop.RingProperties.P_170.Def
public import Mathlib.RingTheory.AdicCompletion.Algebra

@[expose] public section

universe u

namespace DartLean

/-! # Adic completion of a linearly compact ring

A linearly compact commutative ring `R` (`P_170`) is `I`-adically precomplete for every ideal `I`
(an `I`-adic Cauchy sequence is a finitely solvable system of congruences), so `R → R̂` is
surjective and `R̂ ≅ R ⧸ ⋂ₙ Iⁿ` (`adicCompletionEquivOfP_170`).  Linear compactness and the
chain-ring condition both pass to quotients, which gives `MP_13` for linearly compact, maximal
and maximal valuation rings (`P_170`, `P_171`, `P_164`). -/

section

variable {R : Type u} [CommRing R]

/-- **A linearly compact commutative ring is `I`-adically precomplete for every `I`**: an
`I`-adic Cauchy sequence `(fₙ)` is a system of congruences `x ≡ fₙ (mod Iⁿ)` that is finitely
solvable (by its last term), hence solvable. -/
theorem isPrecomplete_of_P_170 (h : P_170.left R) (I : Ideal R) : IsPrecomplete I R := by
  refine ⟨fun f hf => ?_⟩
  have hsm : ∀ n, (I ^ n • ⊤ : Submodule R R) = I ^ n := fun n => by ext z; simp
  obtain ⟨L, hL⟩ := h (ULift.{u} ℕ) (fun i => I ^ i.down) (fun i => f i.down) fun s => by
    refine ⟨f (s.sup fun i => i.down), fun i hi => ?_⟩
    have := hf (Finset.le_sup (f := fun i : ULift.{u} ℕ => i.down) hi)
    rw [SModEq.sub_mem, hsm] at this
    rw [← neg_sub]; exact Ideal.neg_mem_iff _ |>.mpr this
  refine ⟨L, fun n => ?_⟩
  rw [SModEq.sub_mem, hsm, ← neg_sub]
  exact (Ideal.neg_mem_iff _).mpr (hL ⟨n⟩)

/-- For a linearly compact `R`, the `I`-adic completion is the quotient of `R` by the kernel of
`R → R̂` (which is `⋂ₙ Iⁿ`). -/
noncomputable def adicCompletionEquivOfP_170 (h : P_170.left R) (I : Ideal R) :
    R ⧸ RingHom.ker (algebraMap R (AdicCompletion I R)) ≃+* AdicCompletion I R :=
  RingHom.quotientKerEquivOfSurjective (f := algebraMap R (AdicCompletion I R)) <| by
    have := isPrecomplete_of_P_170 h I
    exact AdicCompletion.of_surjective I R

/-- Linear compactness passes to quotients. -/
theorem P_170_left_quotient (h : P_170.left R) (K : Ideal R) : P_170.left (R ⧸ K) := by
  intro ι J c hfin
  choose c' hc' using fun i => Ideal.Quotient.mk_surjective (I := K) (c i)
  obtain ⟨x, hx⟩ := h ι (fun i => (J i).comap (Ideal.Quotient.mk K)) c' fun s => by
    obtain ⟨y, hy⟩ := hfin s
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨y', fun i hi => by simpa [Ideal.mem_comap, hc'] using hy i hi⟩
  exact ⟨Ideal.Quotient.mk K x, fun i => by simpa [Ideal.mem_comap, hc'] using hx i⟩

end

end DartLean
