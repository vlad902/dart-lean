module

public import DartLean.Slop.Completion.LinearCompact
public import DartLean.Slop.Valuation.FGCDecomposition

@[expose] public section

universe u v

namespace DartLean

/-! # Extensions of linearly compact modules

D. Zelinsky, *Linearly compact modules and rings*, Amer. J. Math. **75** (1953) 79–90: if `N ≤ M`
and both `N` and `M ⧸ N` are linearly compact then so is `M` (`IsLinearlyCompact.of_submodule_quotient`).

**Proof.**  Given a finitely solvable system `x ≡ cᵢ [mod Nᵢ]` in `M`, pick for each finite
`s` a solution `xₛ` of the subsystem `s`; the cosets `xₛ + ⋂_{i∈s} Nᵢ` form a system, indexed by
finite sets, that is finitely solvable (solve the union).  Its image in `M ⧸ N` has a solution
`ȳ`; lifting to `y`, every `y + N` meets each `xₛ + ⋂_{i∈s} Nᵢ`, at `y - dₛ` say.  The points
`dₛ ∈ N` form a finitely solvable system `z ≡ dₛ [mod N ∩ ⋂_{i∈s} Nᵢ]` in `N`; a solution `z` gives
`y - z`, which solves every singleton subsystem, i.e. the original one.

Also `isLinearlyCompact_of_surjective_algebraMap`: for a surjection `R → S` of rings with `R`
commutative, linear compactness of an `S`-module descends to `R` (the submodule lattices agree). -/

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- **Zelinsky**: an extension of linearly compact modules is linearly compact. -/
theorem IsLinearlyCompact.of_submodule_quotient {N : Submodule R M}
    (hN : IsLinearlyCompact R N) (hQ : IsLinearlyCompact R (M ⧸ N)) : IsLinearlyCompact R M := by
  classical
  intro ι P c hfin
  choose xs hxs using hfin
  let Ps : Finset ι → Submodule R M := fun s => ⨅ i ∈ s, P i
  have hmemPs : ∀ s w, w ∈ Ps s ↔ ∀ i ∈ s, w ∈ P i := fun s w => by simp [Ps, Submodule.mem_iInf]
  -- `xs u - xs s ∈ Ps s` whenever `s ⊆ u`
  have hsub : ∀ s u : Finset ι, s ⊆ u → xs u - xs s ∈ Ps s := fun s u hsu =>
    (hmemPs _ _).mpr fun i hi => by
      have : xs u - xs s = (xs u - c i) - (xs s - c i) := by abel
      rw [this]
      exact sub_mem (hxs u i (hsu hi)) (hxs s i hi)
  -- the image system in `M ⧸ N`
  obtain ⟨ybar, hy⟩ := hQ.system (fun s => (Ps s).map N.mkQ) (fun s => N.mkQ (xs s)) fun S => by
    refine ⟨N.mkQ (xs (S.sup id)), fun s hs => ?_⟩
    rw [← map_sub]
    exact Submodule.mem_map_of_mem (hsub s _ (Finset.le_sup (f := id) hs))
  obtain ⟨y, rfl⟩ := N.mkQ_surjective ybar
  have hd : ∀ s, ∃ d ∈ N, ∀ i ∈ s, y - d - c i ∈ P i := fun s => by
    obtain ⟨n, hn, hn'⟩ := Submodule.mem_map.mp (hy s)
    rw [← map_sub, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hn'
    refine ⟨y - xs s - n, by simpa using N.neg_mem hn', fun i hi => ?_⟩
    have : y - (y - xs s - n) - c i = (xs s - c i) + n := by abel
    rw [this]
    exact add_mem (hxs s i hi) ((hmemPs _ _).mp hn i hi)
  choose d hdN hdP using hd
  -- the system in `N`
  obtain ⟨z, hz⟩ := hN.system (fun s => (Ps s).comap N.subtype) (fun s => ⟨d s, hdN s⟩) fun S => by
    refine ⟨⟨d (S.sup id), hdN _⟩, fun s hs => ?_⟩
    rw [Submodule.mem_comap]
    refine (hmemPs _ _).mpr fun i hi => ?_
    have : (N.subtype (⟨d (S.sup id), hdN _⟩ - ⟨d s, hdN s⟩)) =
        (y - d s - c i) - (y - d (S.sup id) - c i) := by simp
    rw [this]
    exact sub_mem (hdP s i hi) (hdP _ i (Finset.le_sup (f := id) hs hi))
  refine ⟨y - z, fun i => ?_⟩
  have h1 := hdP {i} i (Finset.mem_singleton_self i)
  have h2 := (hmemPs _ _).mp (Submodule.mem_comap.mp (hz {i})) i (Finset.mem_singleton_self i)
  have : y - (z : M) - c i = (y - d {i} - c i) - ((z : M) - d {i}) := by abel
  rw [this]
  exact sub_mem h1 (by simpa using h2)

/-- Linear compactness descends along a surjective ring map out of a commutative ring. -/
theorem isLinearlyCompact_of_surjective_algebraMap {R S : Type u} [CommRing R] [Ring S]
    [Algebra R S] (hsurj : Function.Surjective (algebraMap R S)) {M : Type v} [AddCommGroup M]
    [Module S M] [Module R M] [IsScalarTower R S M] (h : IsLinearlyCompact S M) :
    IsLinearlyCompact R M := fun ι N c hfin =>
  h ι (fun i => (Submodule.restrictScalarsOrderIso R S M hsurj).symm (N i)) c hfin

end DartLean
