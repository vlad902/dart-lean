module

public import DartLean.Slop.Dimension.GlobalDimension
public import DartLean.Slop.Modules.Semihereditary
public import DartLean.Slop.RingProperties.P_14.Def

@[expose] public section

universe u v w

open CategoryTheory Limits

namespace DartLean

/-! # `T_100034`: semihereditary and not von Neumann regular ⟹ weak global dimension `1`

`T_100034` is **not** a DART `LOG_<n>` id; it is the synthetic number `100000 + 34` for a rule DaRT does not state.  See `LOG.yaml` alongside this file for the
rule in DART's own syntax.
-/

/-! ## `FGProjective` for free modules of arbitrary rank

`DartLean/Slop/Modules/Semihereditary.lean` proves `fgProjective_pi`: over a left semihereditary ring
every f.g. submodule of `Rⁿ` is projective.  A f.g. submodule of an *arbitrary* free module
`ι →₀ R` is supported on finitely many coordinates, hence lands in a copy of `Rⁿ`. -/

section FGProjectiveFinsupp

variable {R : Type u} [Ring R]

/-- **Over a left semihereditary ring every f.g. submodule of a free module is projective.**
This is `fgProjective_pi` (rank `n`) plus the observation that a f.g. submodule of `ι →₀ R` is
supported on the finite union of the supports of a finite generating set. -/
theorem fgProjective_finsupp (hR : IsLeftSemihereditaryRing R) (ι : Type u) :
    FGProjective R (ι →₀ R) := by
  classical
  intro N hN
  obtain ⟨G, hG⟩ := hN
  set T : Finset ι := G.biUnion Finsupp.support with hT
  set P : Submodule R (ι →₀ R) := Finsupp.supported R R (↑T : Set ι) with hP
  have hNP : N ≤ P := by
    rw [← hG, Submodule.span_le]
    intro g hg
    simp only [SetLike.mem_coe, hP, Finsupp.mem_supported]
    intro i hi
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨g, hg, hi⟩)
  -- `P` is a free module of finite rank, so `fgProjective_pi` applies to it.
  have hPproj : FGProjective R ↥P := by
    have e1 : ↥P ≃ₗ[R] ((↑T : Set ι) →₀ R) := Finsupp.supportedEquivFinsupp _
    have e2 : ((↑T : Set ι) →₀ R) ≃ₗ[R] ((↑T : Set ι) → R) :=
      Finsupp.linearEquivFunOnFinite R R _
    have e3 : ((↑T : Set ι) → R) ≃ₗ[R] (Fin (Fintype.card (↑T : Set ι)) → R) :=
      LinearEquiv.funCongrLeft R R (Fintype.equivFin (↑T : Set ι)).symm
    exact DartLean.FGProjective.congr (e1.trans (e2.trans e3)).symm
      (fgProjective_pi hR (Fintype.card (↑T : Set ι)))
  have hNfin : Module.Finite R ↥N := Module.Finite.iff_fg.mpr ⟨G, hG⟩
  have hcfin : Module.Finite R ↥(Submodule.comap P.subtype N) :=
    Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe hNP).symm
  have := hPproj _ (Module.Finite.iff_fg.mp hcfin)
  exact Module.Projective.of_equiv (Submodule.comapSubtypeEquivOfLe hNP)

end FGProjectiveFinsupp

/-! ## Submodules of "locally flat" modules are flat

Lam, *Lectures on Modules and Rings*, Corollary (4.5): if every f.g. submodule of `P` is flat then
`P` is flat, because `P` is the direct limit of those submodules.  The version below is stated for
a module `K` *embedded* in `F` rather than for a literal `Submodule R F`, because the kernel
produced by `CategoryTheory.Limits.kernel` in `ModuleCat R` is not literally a submodule.  Mathlib
has no "direct limit of flat modules is flat", so the proof goes through the **equational
criterion for flatness** instead — here in the form of `DartLean.IsFlat`, which *is* that criterion
taken as the definition of flatness over an arbitrary `[Ring R]` (see the `IsFlat` section of
`DartLean/Slop/Dimension/GlobalDimension.lean`; over a `CommRing` it is Mathlib's `Module.Flat`, and the
commutative route would be `Module.Flat.of_forall_isTrivialRelation`, Stacks 00HK).  A relation
involves only finitely many elements of `K`, so it can be trivialized inside the f.g. submodule of
`F` that those elements span, and the trivializing witnesses can then be pulled back along `j`
because that submodule lies in the range of `j`. -/

section FlatOfFG

variable {R : Type u} [Ring R]

/-- **If `K` embeds into `F` and every f.g. submodule of `F` is flat, then `K` is flat.** -/
theorem isFlat_of_injective_of_forall_fg_isFlat {K : Type u} {F : Type u} [AddCommGroup K]
    [Module R K] [AddCommGroup F] [Module R F] (j : K →ₗ[R] F) (hj : Function.Injective j)
    (hF : ∀ N : Submodule R F, N.FG → IsFlat R ↥N) : IsFlat R K := by
  classical
  intro l f x hsum
  set N : Submodule R F := Submodule.span R (Set.range fun i ↦ j (x i)) with hN
  have hmem : ∀ i, j (x i) ∈ N := fun i ↦ Submodule.subset_span ⟨i, rfl⟩
  have hNflat : IsFlat R ↥N := hF N (Submodule.fg_span (Set.finite_range _))
  set x' : Fin l → ↥N := fun i ↦ ⟨j (x i), hmem i⟩ with hx'
  have hsum' : ∑ i, f i • x' i = 0 := by
    refine Subtype.ext ?_
    have : ((∑ i, f i • x' i : ↥N) : F) = j (∑ i, f i • x i) := by
      push_cast [hx', map_sum, map_smul]
      rfl
    rw [this, hsum, map_zero]
    rfl
  obtain ⟨k, a, y, hxy, hfa⟩ := hNflat hsum'
  have hNle : N ≤ LinearMap.range j := by
    rw [hN, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨x i, rfl⟩
  choose z hz using fun m : Fin k ↦ hNle (y m).property
  refine ⟨k, a, z, fun i ↦ hj ?_, hfa⟩
  have h1 : (x' i : F) = ((∑ m, a i m • y m : ↥N) : F) := congrArg Subtype.val (hxy i)
  rw [map_sum]
  simp only [map_smul, hz]
  rw [show j (x i) = (x' i : F) from rfl, h1]
  push_cast
  rfl

end FlatOfFG

/-! ## `w.gl.dim R ≤ 1` for a semihereditary ring -/

/-- **A left semihereditary ring has weak global dimension at most `1`.**

Lam, *Lectures on Modules and Rings*, Corollary (4.6) (`R` semihereditary ⟹ every ideal is flat)
and Lemma (4.66) with its footnote 37 (that condition is exactly `w.d.(R) ≤ 1`).  Concretely: for
any module `M`, `0 → K → (M →₀ R) → M → 0` is a flat resolution of length `1`, since every f.g.
submodule of the free module `M →₀ R` is projective (`fgProjective_finsupp`), hence flat, hence
`K` itself is flat (`isFlat_of_injective_of_forall_fg_isFlat`). -/
theorem weakGlobalDim_le_one_of_isLeftSemihereditaryRing (R : Type u) [Ring R]
    (hR : IsLeftSemihereditaryRing R) : weakGlobalDim R ≤ 1 := by
  have hcast : ((1 : ℕ) : WithBot ℕ∞) = 1 := by norm_num
  rw [← hcast, weakGlobalDim_le_natCast_iff]
  intro M
  refine ⟨ModuleCat.of R (M →₀ R),
    ModuleCat.ofHom (Finsupp.linearCombination R (id : M → M)), isFlat_finsupp _, ?_, ?_⟩
  · rw [ModuleCat.epi_iff_surjective]
    exact Finsupp.linearCombination_id_surjective R M
  · rw [hasFlatDimensionLT_one_iff']
    refine isFlat_of_injective_of_forall_fg_isFlat
      (kernel.ι (ModuleCat.ofHom (Finsupp.linearCombination R (id : M → M)))).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance) fun N hN ↦ ?_
    have := fgProjective_finsupp hR (M : Type u) N hN
    intro _ _ _ hx
    exact isFlat_of_projective (R := R) ↥N hx

/-- *"ring is semihereditary on the left AND ring is not von Neumann regular `===>` has weak
global dimension `1`."*

**Why it is worth adding.** It is the flat-dimension twin of `LOG_000479` (`hereditary ∧
¬ semisimple ⟺ global dimension 1`).  46 rings are recorded semihereditary on some side and not
von Neumann regular; 13 of them record weak global dimension `1` and the other 33 record nothing,
with no clash anywhere.

**Stated as `variety: 0`, not an equivalence.**  The converse genuinely fails: `w.gl.dim R ≤ 1`
gives only that every f.g. one-sided ideal is *flat*, and upgrading flat to projective needs
coherence (`PROP_000087`).  This is exactly Chase's theorem, Lam (4.67): `R` is left
semihereditary iff `R` is left coherent *and* satisfies the conditions of (4.66) (= `w.d. ≤ 1`),
and Lam (4.68) exhibits a ring satisfying (4.66) but not left semihereditary.

**Citation.** Lam, *Lectures on Modules and Rings* (GTM 189, DaRT's `PUB_000001`):
Corollary (4.6), p. 124 — *"Let `R` be a right semihereditary ring.  Then any right ideal `𝔞 ⊆ R`
is flat as a right `R`-module"*, proved from Corollary (4.5) (*"if every f.g. submodule of `P` is
flat then `P` is flat"*) — together with Lemma (4.66) and its footnote 37, pp. 145–146: *"the
rings `R` satisfying the conditions (1), (2), (3), (4) are precisely those with (left/right) weak
dimension ≤ 1"*, where (3)/(4) read *"submodules of flat modules are flat"*.  (`DIM_000005` is
Lam's `r.wd(R)`, Definition (5.56), p. 183.)  This is cited rather than skipped as "standard": the
step from "every f.g. left ideal is projective" to "every submodule of a free module is flat" is
Lam's (4.5)+(4.6)+(4.66) chain, not an unfolding of definitions.

**Ring-generality.**  The statement holds for an arbitrary
`[Ring R]`, which matters here: `PROP_000071` ("semihereditary on the left") is an inherently
one-sided, possibly noncommutative notion, and the rings DaRT records under this rule are not all
commutative.  Both halves are ring-general:

*The semihereditary half.*  `weakGlobalDim_le_one_of_isLeftSemihereditaryRing` above — the whole
"semihereditary ⟹ `w.gl.dim ≤ 1`" direction, i.e. everything this file actually proves — holds for
an arbitrary `[Ring R]`.  `DartLean/Slop/Dimension/GlobalDimension.lean` defines `weakGlobalDim` over any
`[Ring R]`, on top of `DartLean.IsFlat`/`DartLean.IsTrivialRelation` (Lazard's equational
criterion, restated over `[Ring R]`: the criterion never used commutativity, only Mathlib's own
`TensorProduct` proof of it did), with `IsFlat R M ↔ Module.Flat R M` for `[CommRing R]`.
`isFlat_of_injective_of_forall_fg_isFlat` above is stated against that `IsFlat`, and
`fgProjective_finsupp` plus all of `DartLean/Slop/Modules/Semihereditary.lean` were already proved for an
arbitrary `Ring`.

*The `¬ P_14` half.*  That hypothesis is consumed through `weakGlobalDim_eq_zero_iff`
(`DartLean/Slop/Dimension/GlobalDimension.lean`, formalizing `T_481`/`LOG_000481`), which is now also proved
for an arbitrary `[Ring R]`, through the equational criterion in both directions — Lam, *Lectures
on Modules and Rings*, Theorem (4.21), pp. 128–129, *"for any ring `R`, `R` is von Neumann regular
iff every `R`-module is flat iff every cyclic `R`-module is flat"*.  (Lam's own proof goes through
tensor products, unavailable noncommutatively; see the docstrings of `flat_of_vonNeumannRegular`
and `vonNeumannRegular_of_forall_flat` for the equational replacements.)

**Added hypothesis `[Nontrivial R]`.**  The zero ring is semihereditary and von Neumann regular,
so it does not satisfy the hypotheses; but `weakGlobalDim` of the zero ring is `⊥`, and
`Nontrivial` is what `weakGlobalDim_eq_one` needs for the lower bound.

**Sharpness of `¬ P_14`.**  The hypothesis is used exactly once, to rule out the
value `0`, and it is equivalent to that: by `T_481`/`weakGlobalDim_eq_zero_iff`, `w.gl.dim R = 0`
*iff* `R` is von Neumann regular, so no weaker hypothesis could do the job — dropping it leaves
only `weakGlobalDim R ≤ 1`, which is `weakGlobalDim_le_one_of_isLeftSemihereditaryRing` above and
is the sharpest statement not mentioning `PROP_000014`. -/
@[dart_ring_theorem]
theorem T_100034 (R : Type u) [Ring R] [Nontrivial R] :
    P_71.left R ∧ ¬ P_14 R → weakGlobalDim R = 1 :=
  fun ⟨h71, h14⟩ => weakGlobalDim_eq_one R (weakGlobalDim_le_one_of_isLeftSemihereditaryRing R h71)
    fun h ↦ h14 ((weakGlobalDim_eq_zero_iff R).mp h)

end DartLean
