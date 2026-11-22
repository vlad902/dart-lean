module

public import Mathlib.RingTheory.HopkinsLevitzki

@[expose] public section

universe u v

namespace DartLean

/-! # Uniserial modules over semiprimary rings have finite length

A module is *uniserial* when its submodules form a chain.  Over a semiprimary ring `R`
(`J(R)` nilpotent, `R ⧸ J(R)` semisimple) every uniserial module is Artinian: in the filtration
`M ⊇ J M ⊇ J² M ⊇ ⋯ ⊇ Jⁿ M = 0` each factor is semisimple and uniserial, hence simple or zero
(`isArtinian_of_isSemisimpleModule_of_chain`); the induction is Mathlib's
`IsSemiprimaryRing.induction`. -/

variable {R : Type v} [Ring R]

/-- A semisimple module whose submodules form a chain is zero or simple, hence Artinian. -/
theorem isArtinian_of_isSemisimpleModule_of_chain {M : Type*} [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M] (h : ∀ A B : Submodule R M, A ≤ B ∨ B ≤ A) : IsArtinian R M := by
  have key : ∀ A : Submodule R M, A = ⊥ ∨ A = ⊤ := by
    intro A
    obtain ⟨C, hC⟩ := exists_isCompl A
    rcases h A C with hle | hle
    · exact Or.inl (eq_bot_iff.mpr (hC.inf_eq_bot ▸ le_inf le_rfl hle))
    · right
      have hCb : C = ⊥ := eq_bot_iff.mpr (hC.inf_eq_bot ▸ le_inf hle le_rfl)
      simpa [hCb] using hC.sup_eq_top
  rcases subsingleton_or_nontrivial M with hM | hM
  · infer_instance
  · have : IsSimpleModule R M := { eq_bot_or_eq_top := key }
    infer_instance

/-- Submodules of a uniserial module are uniserial. -/
theorem chain_submodule {M : Type*} [AddCommGroup M] [Module R M]
    (h : ∀ A B : Submodule R M, A ≤ B ∨ B ≤ A) (N : Submodule R M) :
    ∀ A B : Submodule R N, A ≤ B ∨ B ≤ A := fun A B => by
  rcases h (A.map N.subtype) (B.map N.subtype) with hle | hle
  · exact Or.inl ((Submodule.map_le_map_iff_of_injective N.injective_subtype _ _).mp hle)
  · exact Or.inr ((Submodule.map_le_map_iff_of_injective N.injective_subtype _ _).mp hle)

/-- Quotients of a uniserial module are uniserial. -/
theorem chain_quotient {M : Type*} [AddCommGroup M] [Module R M]
    (h : ∀ A B : Submodule R M, A ≤ B ∨ B ≤ A) (N : Submodule R M) :
    ∀ A B : Submodule R (M ⧸ N), A ≤ B ∨ B ≤ A := fun A B => by
  rcases h (A.comap N.mkQ) (B.comap N.mkQ) with hle | hle
  · exact Or.inl ((Submodule.comap_le_comap_iff_of_surjective N.mkQ_surjective).mp hle)
  · exact Or.inr ((Submodule.comap_le_comap_iff_of_surjective N.mkQ_surjective).mp hle)

/-- **A uniserial module over a semiprimary ring is Artinian.** -/
theorem isArtinian_of_chain_of_isSemiprimaryRing [IsSemiprimaryRing R] (M : Type u)
    [AddCommGroup M] [Module R M] (h : ∀ A B : Submodule R M, A ≤ B ∨ B ≤ A) :
    IsArtinian R M := by
  revert h
  refine IsSemiprimaryRing.induction (R₀ := ℤ) R M
    (P := fun M _ _ _ => (∀ A B : Submodule R M, A ≤ B ∨ B ≤ A) → IsArtinian R M) ?_ ?_
  · intro M _ _ _ _ _ _ h
    exact isArtinian_of_isSemisimpleModule_of_chain h
  · intro M _ _ _ _ N hN hQ h
    exact (isArtinian_iff_submodule_quotient N).mpr
      ⟨hN (chain_submodule h N), hQ (chain_quotient h N)⟩

/-- A finite supremum of Artinian submodules is Artinian. -/
theorem isArtinian_biSup {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*}
    (f : ι → Submodule R M) (hf : ∀ i, IsArtinian R (f i)) (s : Finset ι) :
    IsArtinian R ↥(⨆ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (⨆ i ∈ (∅ : Finset ι), f i) = ⊥ := by simp
    rw [h0]; infer_instance
  | insert a s _ ih =>
    rw [Finset.iSup_insert]
    exact isArtinian_sup _ _

end DartLean
