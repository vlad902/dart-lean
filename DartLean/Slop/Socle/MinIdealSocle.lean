module

public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_101.Def

@[expose] public section

universe u

namespace DartLean

/-! # A *minimum* nonzero ideal computes the whole socle column at once

`DartLean/Slop/Distributive/ChainRing.lean` proves that an **artinian** chain ring has a simple socle, by
producing a minimal nonzero ideal from DCC and upgrading "minimal" to "minimum" by comparability.
The artinian hypothesis is only used to produce the minimum; once a *minimum* nonzero ideal `M`
exists the rest is pure lattice theory and applies verbatim to the **non**-artinian uniserial
rings (`RING_000051`, `RING_000054`), where DCC fails but a smallest nonzero ideal still exists.

From `M ≠ ⊥` minimum among nonzero ideals one reads off three DART cells at once:
`PROP_000098` (simple socle), `PROP_000100` (nonzero socle) and `PROP_000101` (essential socle).

The companion `isEssential_of_chain` records the other half of DART's reason for `PROP_000101`
on uniserial rings — *"the ring is valuation (uniserial) with a nonzero socle, so it's
automatically essential"* — namely that in a ring (or module) whose submodule lattice is a chain,
**every** nonzero submodule is essential; no socle computation is needed for that direction. -/

/-! ### In a chain, every nonzero submodule is essential -/

variable {R : Type u} [Ring R]

/-- **In a module whose submodule lattice is linearly ordered, every nonzero submodule is
essential**: for `K ≠ ⊥`, either `N ≤ K` (so `N ⊓ K = N ≠ ⊥`) or `K ≤ N` (so `N ⊓ K = K ≠ ⊥`). -/
theorem isEssential_of_chain {M : Type u} [AddCommGroup M] [Module R M]
    (hchain : ∀ A B : Submodule R M, A ≤ B ∨ B ≤ A) {N : Submodule R M} (hN : N ≠ ⊥) :
    IsEssential N := by
  intro K hK
  rcases hchain N K with h | h
  · rwa [inf_eq_left.mpr h]
  · rwa [inf_eq_right.mpr h]

/-! ### A minimum nonzero ideal -/

variable (M : Ideal R)

/-- A minimum nonzero ideal is an atom. -/
theorem isAtom_of_isLeast (hMne : M ≠ ⊥) (hmin : ∀ I : Ideal R, I ≠ ⊥ → M ≤ I) : IsAtom M :=
  ⟨hMne, fun I hI ↦ by
    by_contra h0
    exact absurd (hmin I h0) (not_le_of_gt hI)⟩

/-- A minimum nonzero ideal **is** the socle: it is an atom, and it is the only one. -/
theorem socle_eq_of_isLeast (hMne : M ≠ ⊥) (hmin : ∀ I : Ideal R, I ≠ ⊥ → M ≤ I) :
    Ring.socle R = M := by
  have hatom : IsAtom M := isAtom_of_isLeast M hMne hmin
  rw [socle_eq_sSup_atoms]
  refine le_antisymm (sSup_le ?_) (le_sSup hatom)
  intro p hp
  rcases eq_or_lt_of_le (hmin p hp.1) with h | h
  · exact h.ge
  · exact absurd (hp.2 M h) hMne

/-- **`PROP_000098` (simple socle) from a minimum nonzero ideal.** -/
theorem P_98_of_isLeast (hMne : M ≠ ⊥) (hmin : ∀ I : Ideal R, I ≠ ⊥ → M ≤ I) : P_98.left R := by
  change IsSimpleModule R (Ring.socle R)
  rw [socle_eq_of_isLeast M hMne hmin, isSimpleModule_iff_isAtom]
  exact isAtom_of_isLeast M hMne hmin

/-- **`PROP_000100` (nonzero socle) from a minimum nonzero ideal.** -/
theorem P_100_of_isLeast (hMne : M ≠ ⊥) (hmin : ∀ I : Ideal R, I ≠ ⊥ → M ≤ I) : P_100.left R := by
  change Ring.socle R ≠ ⊥
  rw [socle_eq_of_isLeast M hMne hmin]
  exact hMne

/-- **`PROP_000101` (essential socle) from a minimum nonzero ideal**: the socle is contained in
every nonzero ideal, so it certainly meets each of them. -/
theorem P_101_of_isLeast (hMne : M ≠ ⊥) (hmin : ∀ I : Ideal R, I ≠ ⊥ → M ≤ I) : P_101.left R := by
  change IsEssential (Ring.socle R)
  rw [socle_eq_of_isLeast M hMne hmin]
  intro K hK
  rwa [inf_eq_left.mpr (hmin K hK)]

/-! ### Atoms from a principal ideal, and atoms in a chain -/

/-- **A principal ideal every nonzero element of which regenerates it is an atom.** -/
theorem isAtom_span_singleton_of_regenerates {y : R} (hy : y ≠ 0)
    (h : ∀ z : R, z ∈ Ideal.span ({y} : Set R) → z ≠ 0 → y ∈ Ideal.span ({z} : Set R)) :
    IsAtom (Ideal.span ({y} : Set R)) := by
  refine ⟨by rwa [Ne, Ideal.span_singleton_eq_bot], fun J hJ ↦ ?_⟩
  by_contra hJ0
  obtain ⟨z, hzJ, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
  refine absurd (le_of_eq_of_le rfl ?_) (not_le_of_gt hJ)
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzJ)) (h z (hJ.le hzJ) hz)

/-- **In a chain ring an atom is the minimum nonzero ideal.** -/
theorem isLeast_of_isAtom_of_chain (hchain : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I)
    {A : Ideal R} (hA : IsAtom A) : ∀ I : Ideal R, I ≠ ⊥ → A ≤ I := by
  intro I hI
  rcases hchain A I with h | h
  · exact h
  · rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact absurd (hA.2 I hlt) hI

/-- **`PROP_000098` (simple socle) for a chain ring with a minimal ideal.** -/
theorem P_98_of_isAtom_of_chain (hchain : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I)
    {A : Ideal R} (hA : IsAtom A) : P_98.left R :=
  P_98_of_isLeast A hA.1 (isLeast_of_isAtom_of_chain hchain hA)

/-- **`PROP_000101` (essential socle) for a chain ring with a minimal ideal.** -/
theorem P_101_of_isAtom_of_chain (hchain : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I)
    {A : Ideal R} (hA : IsAtom A) : P_101.left R :=
  P_101_of_isLeast A hA.1 (isLeast_of_isAtom_of_chain hchain hA)

end DartLean
