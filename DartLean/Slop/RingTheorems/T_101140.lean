module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.QuasiFrobenius.DualHeartHelpers
public import DartLean.Slop.Radicals.LocalRingBasic

import TauCeti.RingTheory.LocalRing.Residue

@[expose] public section

universe u

namespace DartLean

/-! # `T_101140` — local ∧ left dual ∧ essential left socle ⟹ subdirectly irreducible

**Proof.**  Let `R` be local with Jacobson radical `J`, left dual (`l r(L) = L` for every left
ideal `L`), with essential left socle.  `J` is the unique maximal left ideal, so the left socle
`S` lies in `r(J)`, which is the whole `R ⧸ J`-isotypic part `H = R · r(J)` of the left socle.

`DualHeart.exists_heart`: for a maximal left ideal `M` of a left dual ring with
`r(M) ≠ 0` there is a nonzero two-sided ideal `U₀ ≤ R · r(M)` lying in every two-sided ideal that
contains a nonzero element of `R · r(M)`.  Sketch: for a hyperplane `P` of `H` (the kernel of a
nonzero `φ : H → R ⧸ M`) put `U_P = H · r(P)`.  Left duality gives `U_P ≠ 0`; if `U_P ⊄ P'` then
`U_{P'} ⊆ U_P` (write `H = P' + R t` with `t ∈ U_P ∖ P'`); and every chain of nonzero
submodules of `H` is avoided by a single hyperplane (Zorn on partial linear maps `H ⇀ R ⧸ M`).
So the family `{U_P}` has a minimal member `U₀`; given `0 ≠ s ∈ H` choose a hyperplane `P`
missing both `s` and a nonzero element of `U₀`: then `U₀ = U_P ⊆ R s R`.

Apply it with `M = J`.  A nonzero two-sided ideal `I` meets the essential socle `S ⊆ H`
nontrivially, so `U₀ ⊆ I`.  Hence `U₀` is the monolith.

Only left duality (side 2) and the left socle (side 2) are used.  Locality is used only to make
every simple left module isomorphic to `R ⧸ J` (so that `S ⊆ R · r(J)`).  Dropping the essential
socle hypothesis is not proved; "semilocal" in place of "local" clashes with DaRT's ring table.

Literature: none found.  DaRT's publications and Nicholson–Yousif, *Quasi-Frobenius Rings*
(CUP 2003) were searched; this is this project's own proof.
-/

open DualHeart

variable {R : Type u} [Ring R]

/-- **T_101140** (matching `T_101140/LOG.yaml`, side codes `0:23 ∧ 2:91 ∧ 2:101 ⟹ 0:178`):
*a local, left dual ring with essential left socle is subdirectly irreducible.* -/
@[dart_ring_theorem]
theorem T_101140 : P_23 R ∧ P_91.left R ∧ P_101.left R → P_178 R := by
  rintro ⟨h23, h91, h101⟩
  have hloc : IsLocalRing R := h23
  have hJ : IsCoatom (Ring.jacobson R) := IsLocalRing.isCoatom_jacobson
  have hsoc : Ring.socle R ≤ H (Ring.jacobson R) := fun s hs =>
    mem_H_of_mem_V fun _ hj => jacobson_mul_socle_eq_zero hj hs
  have hsoc0 : Ring.socle R ≠ ⊥ := by
    have := h101 ⊤ top_ne_bot
    rwa [inf_top_eq] at this
  obtain ⟨U₀, hU0, -, hUr, hUmin⟩ :=
    exists_heart h91 hJ (fun h => hsoc0 (eq_bot_iff.mpr (h ▸ hsoc)))
  let I₀ : TwoSidedIdeal R := TwoSidedIdeal.mk' U₀ U₀.zero_mem (fun hx hy => U₀.add_mem hx hy)
    (fun hx => U₀.neg_mem hx) (fun hy => U₀.mul_mem_left _ hy) (fun hx => hUr _ hx _)
  have hmem : ∀ z, z ∈ I₀ ↔ z ∈ U₀ := fun z => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  refine ⟨I₀, fun h => hU0 (eq_bot_iff.mpr fun z hz => ?_), fun I hI z hz => ?_⟩
  · have : z ∈ I₀ := (hmem z).mpr hz
    rw [h, TwoSidedIdeal.mem_bot] at this
    exact (Submodule.mem_bot R).mpr this
  · have hIne : I.asIdeal ≠ ⊥ := fun h => hI (by
      ext y
      rw [TwoSidedIdeal.mem_bot, ← TwoSidedIdeal.mem_asIdeal, h, Submodule.mem_bot])
    obtain ⟨s, ⟨hsS, hsI⟩, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h101 _ hIne)
    have hle := hUmin s (hsoc hsS) hs0 I.asIdeal
      (fun y hy r => TwoSidedIdeal.mem_asIdeal.mpr
        (I.mul_mem_right _ _ (TwoSidedIdeal.mem_asIdeal.mp hy))) hsI
    exact TwoSidedIdeal.mem_asIdeal.mp (hle ((hmem z).mp hz))

/-- The right-handed mirror (`0:23 ∧ 3:91 ∧ 3:101 ⟹ 0:178`). -/
theorem T_101140_right : P_23 R ∧ P_91.right R ∧ P_101.right R → P_178 R := by
  rintro ⟨h23, h91, h101⟩
  have h := T_101140 (R := Rᵐᵒᵖ) ⟨P_23.symmetric h23, h91, h101⟩
  exact P_178.well_defined (RingEquiv.opOp R).symm (P_178.symmetric h)

end DartLean
