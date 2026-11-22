module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # Non-finitely-generated ideals via eventually-killing families of ring maps

If a sequence of ring maps `ρ_M : A → L_M` kills each element of an ideal `𝔞` for all large `M`
(how large depending on the element), but `ρ_M` does not kill some `e_M ∈ 𝔞`, then `𝔞` is not
finitely generated: finitely many generators are all killed by a single `ρ_M`
(`not_fg_of_eventually_killed`).

The typical source of "eventually" is a polynomial ring in countably many variables: a
polynomial involves finitely many variables, so two evaluations that agree on the variables of
index `< M` agree on it for `M` large (`exists_forall_aeval_eq`). -/

/-- **An ideal whose elements are eventually killed, but which is never killed outright, is not
finitely generated.** -/
theorem not_fg_of_eventually_killed {A : Type*} [CommRing A] (𝔞 : Ideal A) {L : ℕ → Type*}
    [∀ M, CommRing (L M)] (ρ : ∀ M, A →+* L M)
    (hev : ∀ a ∈ 𝔞, ∃ N : ℕ, ∀ M, N ≤ M → ρ M a = 0)
    (e : ℕ → A) (he : ∀ M, e M ∈ 𝔞) (hne : ∀ M, ρ M (e M) ≠ 0) : ¬ 𝔞.FG := by
  classical
  rintro ⟨s, hs⟩
  have hgen : ∀ a ∈ s, ∃ N : ℕ, ∀ M, N ≤ M → ρ M a = 0 := fun a ha =>
    hev a (hs ▸ Ideal.subset_span ha)
  choose! N hN using hgen
  set M := s.sup N
  have hle : 𝔞 ≤ RingHom.ker (ρ M) := by
    rw [← hs, Ideal.span_le]
    intro a ha
    exact RingHom.mem_ker.mpr (hN a ha M (Finset.le_sup ha))
  exact hne M (RingHom.mem_ker.mp (hle (he M)))

/-- Two evaluations of a polynomial agreeing on all variables of index `< M` agree on it once
`M` exceeds the indices of its variables. -/
theorem exists_forall_aeval_eq {σ K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    (idx : σ → ℕ) (v : ℕ → σ → L) (u : σ → L) (h : ∀ M j, idx j < M → v M j = u j)
    (F : MvPolynomial σ K) : ∃ N : ℕ, ∀ M, N ≤ M → aeval (v M) F = aeval u F := by
  refine ⟨F.vars.sup idx + 1, fun M hM => ?_⟩
  change (aeval (v M)).toRingHom F = (aeval u).toRingHom F
  refine hom_congr_vars ?_ (fun j hj _ => ?_) rfl
  · ext c; simp
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    exact h M j (by have := Finset.le_sup (f := idx) hj; omega)

end DartLean
