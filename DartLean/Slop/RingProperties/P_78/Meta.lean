module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_78.Def
public import DartLean.Slop.RingProperties.P_80.Meta
public import DartLean.Slop.Products.PiChainConditions
public import DartLean.Slop.Modules.FinitelyCogenerated
public import DartLean.Slop.Matrix.MatrixHereditary
public import DartLean.Slop.RingProperties.P_75.Meta

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_78` (pseudo-Frobenius)

`P_78` is *definitionally* the conjunction `P_80.left ∧ P_103.left` (self-injective and finitely
cogenerated as a module over itself), so its metaproperties split into the two halves.  `MP_8`
(full-idempotent corner) is proved here: the self-injectivity half is `MP_8_P_80`
(`DartLean/Slop/RingProperties/P_80/Meta.lean`, via the corner Morita equivalence
`Corner.equivalence`), and the finitely-cogenerated half is `Corner.finitelyCogenerated_corner`
below.

DART records nothing for `METAPROP_000008`/`PROP_000078`. -/

namespace Corner

variable {R : Type u} [Ring R] {e : R}

/-- **`MP_8` for finite cogeneration (`P_103`).**  If `R` is finitely cogenerated as a left module
over itself and `e` is a **full** idempotent, then so is `eRe`.

The proof is a lattice computation with the ideal correspondence `K ↦ R·K` (`Corner.spanIdeal`)
of `DartLean/Slop/Matrix/CornerMorita.lean`, and is exactly the arbitrary-family version of
`Corner.disjoint_spanIdeal_of_disjoint`:

* `spanIdeal` turns a family with zero intersection into a family with zero intersection.  A
  nonzero `w ∈ ⨅ i, R·(K i)` lies in `Re` (`spanIdeal_le_span_self`), so `w * e = w`; fullness
  (`eq_of_smul_eq`) supplies `t` with `(e * t) * w ≠ 0`, and `proj he (t * w) = (e * t) * w` lies
  in *every* `K i` (`proj_mem_of_mem_spanIdeal`), contradicting `⨅ i, K i = ⊥`.
* Conversely `q ∈ K i` implies `q.1 ∈ R·(K i)` (`val_mem_spanIdeal`), so the finite subfamily
  produced by finite cogeneration of `R` already works for the `K i`. -/
theorem finitelyCogenerated_corner (he : IsIdempotentElem e)
    (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤)
    (hR : ∀ (ι : Type u) (N : ι → Ideal R), (⨅ i, N i) = ⊥ → ∃ s : Finset ι, (⨅ i ∈ s, N i) = ⊥)
    (ι : Type u) (K : ι → Ideal he.Corner) (hK : (⨅ i, K i) = ⊥) :
    ∃ s : Finset ι, (⨅ i ∈ s, K i) = ⊥ := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨∅, ?_⟩
    rw [iInf_of_isEmpty] at hK ⊢
    exact hK
  obtain ⟨i₀⟩ := hι
  -- Step 1: the family `R·(K i)` of left ideals of `R` also has zero intersection.
  have hspan : (⨅ i, spanIdeal he (K i)) = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    have hwmem : ∀ i, w ∈ spanIdeal he (K i) := fun i => by
      simpa using (Submodule.mem_iInf _).1 hw i
    rw [Submodule.mem_bot]
    by_contra hw0
    have hwe : w * e = w := by
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (spanIdeal_le_span_self he (K i₀) (hwmem i₀))
      rw [← hr, mul_assoc, he.eq]
    obtain ⟨t, ht⟩ : ∃ t : R, (e * t) * w ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hw0 (eq_of_smul_eq hfull
        (fun t => by rw [smul_eq_mul, smul_eq_mul, hcon t, mul_zero]))
    have hprojval : (proj he (t * w)).val = (e * t) * w := by
      rw [proj_val, ← mul_assoc, mul_assoc (e * t) w e, hwe]
    have hmem : proj he (t * w) ∈ (⨅ i, K i) :=
      (Submodule.mem_iInf _).2 fun i => proj_mem_of_mem_spanIdeal he (K i) (hwmem i) t
    rw [hK, Submodule.mem_bot] at hmem
    exact ht (by rw [← hprojval, hmem]; rfl)
  -- Step 2: pull the finite subfamily back through `q ↦ q.1`.
  obtain ⟨s, hs⟩ := hR ι (fun i => spanIdeal he (K i)) hspan
  refine ⟨s, eq_bot_iff.2 fun q hq => ?_⟩
  have hq' : (q : he.Corner).val ∈ (⨅ i ∈ s, spanIdeal he (K i)) := by
    simp only [Submodule.mem_iInf] at hq ⊢
    exact fun i hi => val_mem_spanIdeal he (K i) (hq i hi)
  rw [hs, Submodule.mem_bot] at hq'
  rw [Submodule.mem_bot]
  exact Subtype.ext hq'

end Corner

/-- **`MP_8` for `P_78` (pseudo-Frobenius).**  A full-idempotent corner `eRe` of a (left) pseudo-
Frobenius ring is again pseudo-Frobenius.

`P_78 = P_80 ∧ P_103` by definition, and each half transfers separately: self-injectivity by
`MP_8_P_80` (the corner Morita equivalence `Corner.equivalence` preserves injective objects), and
finite cogeneration by `Corner.finitelyCogenerated_corner` (the ideal correspondence
`K ↦ R·K` reflects zero intersections).

Classically this is the statement that **PF rings are Morita invariant** — Nicholson–Yousif,
*Quasi-Frobenius Rings*, CUP Tracts 158 (2003), §1.5 (a right PF ring is exactly a ring whose
regular module is an injective cogenerator, and both halves of that are categorical); see also
Faith, *Algebra II: Ring Theory*, Grundlehren 191 (1976), §24. -/
@[dart_metaproperty]
theorem MP_8_P_78 : MP_8 P_78 := by
  dsimp [MP_8, P_78, RingProperty.left]
  intro R _ e he hfull hR
  exact ⟨MP_8_P_80 he hfull hR.1, Corner.finitelyCogenerated_corner he hfull hR.2⟩

/-! ## Products (`MP_5` / `MP_6`)

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000078`).

As with `P_19`, the two conjuncts behave **differently**; one
does the work.  Self-injectivity is stable under *arbitrary* products (`MP_6_P_80`, via
`DartLean/Slop/Products/PiInjective.lean`), so the whole `MP_5`/`MP_6` split for pseudo-Frobenius rings is
carried by the *finitely cogenerated* conjunct `P_103`:

* **finite `ι`**: the ideal lattice of the product is the product of the ideal lattices
  (`PiIdeal.piIdealOrderIso`), so an infimum vanishes iff each coordinate infimum does; take the
  union of the finitely many per-coordinate finite subfamilies (`P78.finitelyCogenerated_pi`);
* **infinite `ι`**: `∏_ℕ 𝔽₂` fails outright — the coordinate ideals `Nⱼ = {x | xⱼ = 0}` meet in
  `0`, but any finite subfamily misses a coordinate `k` and therefore still contains
  `Pi.single k 1`.

(The auxiliary `P78.finitelyCogenerated_pi` is deliberately *not* named `MP_5_P_103`: `P_103` is
its own DART property and is a separate DART property.) -/

namespace P78

open PiIdeal

variable {ι : Type u} {R : ι → Type u} [∀ i, Ring (R i)]

/-- **A finite product of finitely cogenerated rings is finitely cogenerated.**  This is the
`P_103` half of `MP_5_P_78`. -/
theorem finitelyCogenerated_pi [Finite ι] (h : ∀ i, P_103.left (R i)) :
    P_103.left (∀ i, R i) := by
  classical
  cases nonempty_fintype ι
  intro κ N hN
  have hcoord : ∀ i, (⨅ a, proj (N a) i) = ⊥ := by
    intro i
    have h1 := OrderIso.map_iInf (piIdealOrderIso (R := R)) N
    rw [hN, OrderIso.map_bot] at h1
    have h3 := congrFun h1 i
    simpa [iInf_apply] using h3.symm
  choose s hs using fun i => h i κ (fun a => proj (N a) i) (hcoord i)
  refine ⟨Finset.univ.biUnion s, ?_⟩
  have hproj : ∀ i, proj (⨅ a ∈ Finset.univ.biUnion s, N a) i = ⊥ := by
    intro i
    refine le_bot_iff.mp ?_
    rw [← hs i]
    refine le_iInf₂ fun a ha => Ideal.map_mono (iInf₂_le a ?_)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩
  calc (⨅ a ∈ Finset.univ.biUnion s, N a)
      = Ideal.pi (proj (⨅ a ∈ Finset.univ.biUnion s, N a)) := (pi_proj_eq _).symm
    _ = Ideal.pi (fun _ => (⊥ : Ideal (R _))) := congrArg Ideal.pi (funext hproj)
    _ = ⊥ := pi_bot

end P78

/-- **`MP_5` is TRUE for `P_78`.**  Self-injectivity is `MP_5_P_80` (itself a specialization of
`MP_6_P_80`); finite cogeneration is `P78.finitelyCogenerated_pi`. -/
@[dart_metaproperty]
theorem MP_5_P_78 : MP_5.{u} P_78 := by
  dsimp [MP_5, P_78, RingProperty.left]
  intro ι _ _ R _ hR
  exact ⟨MP_5_P_80 R fun i => (hR i).1, P78.finitelyCogenerated_pi fun i => (hR i).2⟩

/-! ## Matrix rings (`MP_2`) and Morita invariance (`MP_1`)

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000078`, nor for
`PROP_000103`).

Both are **TRUE**, and again the two conjuncts of `P_78 = P_80.left ∧ P_103.left` are handled
separately.  Self-injectivity is `MP_2_P_80` (`Corner.injective_matrix`); the work here is the
finitely-cogenerated conjunct, `finitelyCogenerated_matrix` below, which is `MP_2` for `P_103`
(claimed as `MP_2_P_103` in `DartLean/Slop/RingProperties/P_103/Meta.lean`, exactly as
`finitelyCogenerated_pi` is claimed by `MP_5_P_103`).

Classically all of this is the **Morita invariance of finite cogeneration and of pseudo-Frobenius
rings**: a module is finitely cogenerated iff its socle is finitely generated and essential
(Anderson–Fuller, *Rings and Categories of Modules*, GTM **13**, Prop. 10.7), a condition stated
purely in the lattice of submodules and therefore preserved by any category equivalence
(Anderson–Fuller §21–22); a ring is left PF iff `_R R` is an injective cogenerator, again
categorical (Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP Tracts **158** (2003), Thm. 1.56 and
§1.5; Faith, *Algebra II: Ring Theory*, Grundlehren **191** (1976), §24).

The Lean proof runs the corner equivalence *backwards*, in the lattice form, and needs no socle
theory at all:

* `Corner.submoduleOrderIso` (`DartLean/Slop/RingProperties/P_75/Meta.lean`) is an order
  isomorphism `Submodule A M ≃o Submodule eAe ↥(e • M)` for a full idempotent `e`; finite
  cogeneration is a *lattice* statement, so it transports along it (`fc_ofOrderIso`);
* at `A = Mₙ(R)`, `e = E_{i₀i₀}` (`Corner.matrixUnit_full`) and `M = A`, the right-hand side is
  `Submodule eAe ↥(e • A)` with `e • A ≅ (eAe)ⁿ` free of rank `n` (`Corner.matrixSubEquiv`,
  `DartLean/Slop/Matrix/MatrixHereditary.lean`) and `eAe ≅ R` (`Corner.matrixCornerEquiv`);
* so all that is left is that `Rⁿ` is finitely cogenerated when `R` is (`fc_pi`), which reduces by
  induction to the binary case `fc_prod`. -/

section Matrix

universe v

namespace P78

variable {R : Type u} [Ring R]

/-- Finite cogeneration is a statement about the *lattice* `Submodule R M`, so it transports along
any order isomorphism of submodule lattices — even one over a different ring, as produced by a
Morita equivalence (`Corner.submoduleOrderIso`). -/
theorem fc_ofOrderIso {S : Type u} [Ring S] {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] (E : Submodule R M ≃o Submodule S N)
    (h : IsFinitelyCogenerated R M) : IsFinitelyCogenerated S N := by
  intro ι P hP
  have h1 : (⨅ i, E.symm (P i)) = ⊥ := by
    rw [← E.symm.map_iInf, hP, E.symm.map_bot]
  obtain ⟨s, hs⟩ := h ι (fun i => E.symm (P i)) h1
  refine ⟨s, ?_⟩
  have h2 : E (⨅ i ∈ s, E.symm (P i)) = E ⊥ := congrArg E hs
  rw [E.map_iInf₂, E.map_bot] at h2
  simpa using h2

/-- Finite cogeneration transports along a linear equivalence. -/
theorem fc_ofLinearEquiv {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (E : M ≃ₗ[R] N) (h : IsFinitelyCogenerated R M) : IsFinitelyCogenerated R N :=
  fc_ofOrderIso (Submodule.orderIsoMapComap E) h

/-- `T ∩ S = ⊥` in `X`, read inside `S`. -/
theorem comap_subtype_eq_bot_iff {X : Type v} [AddCommGroup X] [Module R X]
    (S T : Submodule R X) : Submodule.comap S.subtype T = ⊥ ↔ T ⊓ S = ⊥ := by
  constructor
  · intro h
    refine le_antisymm (fun x hx => ?_) bot_le
    have hx' : (⟨x, hx.2⟩ : ↥S) ∈ Submodule.comap S.subtype T := hx.1
    rw [h, Submodule.mem_bot] at hx'
    exact (Submodule.mem_bot R).mpr (congrArg Subtype.val hx')
  · intro h
    refine le_antisymm (fun x hx => ?_) bot_le
    have hx' : (x : X) ∈ T ⊓ S := ⟨hx, x.property⟩
    rw [h, Submodule.mem_bot] at hx'
    exact (Submodule.mem_bot R).mpr (Subtype.ext hx')

/-- **A product of two finitely cogenerated modules is finitely cogenerated.**

The classical proof goes through the socle characterization (Anderson–Fuller, GTM **13**,
Prop. 10.7 with `soc (M × N) = soc M × soc N`); the elementary lattice argument used here avoids
it entirely.  Given a family `(Pᵢ)` of submodules of `M × N` with `⨅ᵢ Pᵢ = 0`:

* intersecting with the summand `M` (`Submodule.fst`) and using finite cogeneration of `M` gives a
  finite `s₁` with `W ⊓ M = 0`, where `W = ⨅_{i ∈ s₁} Pᵢ`;
* hence the projection `W → N` is injective, so `W` is (isomorphic to) a submodule of `N` and is
  therefore itself finitely cogenerated (`IsFinitelyCogenerated.submodule`);
* the family `(W ⊓ Pⱼ)ⱼ` still meets in `0`, so a finite `s₂` has `W ⊓ ⨅_{j ∈ s₂} Pⱼ = 0`, and
  `s₁ ∪ s₂` works. -/
theorem fc_prod {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hM : IsFinitelyCogenerated R M) (hN : IsFinitelyCogenerated R N) :
    IsFinitelyCogenerated R (M × N) := by
  classical
  intro ι P hP
  have hcomap : ∀ S : Submodule R (M × N),
      (⨅ i, Submodule.comap S.subtype (P i)) = ⊥ := by
    intro S
    rw [← Submodule.comap_iInf, hP, Submodule.comap_bot, Submodule.ker_subtype]
  -- Step 1: cut down by the first summand.
  have hA : IsFinitelyCogenerated R ↥(Submodule.fst R M N) :=
    fc_ofLinearEquiv (Submodule.fstEquiv R M N).symm hM
  obtain ⟨s₁, hs₁⟩ := hA ι (fun i => Submodule.comap (Submodule.fst R M N).subtype (P i))
    (hcomap _)
  have hWA : (⨅ i ∈ s₁, P i) ⊓ Submodule.fst R M N = ⊥ := by
    refine (comap_subtype_eq_bot_iff _ _).mp ?_
    simpa only [Submodule.comap_iInf] using hs₁
  -- Step 2: `W = ⨅_{i ∈ s₁} Pᵢ` embeds into `N`, hence is finitely cogenerated.
  have hinj : Function.Injective
      ((LinearMap.snd R M N).domRestrict (⨅ i ∈ s₁, P i)) := by
    rw [← LinearMap.ker_eq_bot]
    refine le_antisymm (fun x hx => ?_) bot_le
    have hx2 : ((x : M × N)).2 = 0 := LinearMap.mem_ker.mp hx
    have hmem : (x : M × N) ∈ (⨅ i ∈ s₁, P i) ⊓ Submodule.fst R M N :=
      ⟨x.property, Submodule.mem_comap.mpr ((Submodule.mem_bot R).mpr hx2)⟩
    rw [hWA, Submodule.mem_bot] at hmem
    exact (Submodule.mem_bot R).mpr (Subtype.ext hmem)
  have hWfc : IsFinitelyCogenerated R ↥(⨅ i ∈ s₁, P i) :=
    fc_ofLinearEquiv (LinearEquiv.ofInjective _ hinj).symm
      (hN.submodule (LinearMap.range ((LinearMap.snd R M N).domRestrict (⨅ i ∈ s₁, P i))))
  -- Step 3: run finite cogeneration inside `W`.
  obtain ⟨s₂, hs₂⟩ := hWfc ι (fun i => Submodule.comap (⨅ i ∈ s₁, P i).subtype (P i))
    (hcomap _)
  have hW2 : (⨅ i ∈ s₂, P i) ⊓ (⨅ i ∈ s₁, P i) = ⊥ := by
    refine (comap_subtype_eq_bot_iff _ _).mp ?_
    simpa only [Submodule.comap_iInf] using hs₂
  refine ⟨s₁ ∪ s₂, le_bot_iff.mp ?_⟩
  rw [← hW2]
  exact le_inf (le_iInf₂ fun i hi => iInf₂_le i (Finset.mem_union_right _ hi))
    (le_iInf₂ fun i hi => iInf₂_le i (Finset.mem_union_left _ hi))

/-- **A finite direct sum of copies of a finitely cogenerated module is finitely cogenerated**
(induction on `n` from `fc_prod`, via `Fin.consLinearEquiv`). -/
theorem fc_pi {M : Type v} [AddCommGroup M] [Module R M] (h : IsFinitelyCogenerated R M) :
    ∀ n : ℕ, IsFinitelyCogenerated R (Fin n → M) := by
  intro n
  induction n with
  | zero =>
      intro ι P hP
      exact ⟨∅, eq_bot_iff.mpr fun x _ =>
        (Submodule.mem_bot R).mpr (funext fun i => i.elim0)⟩
  | succ n ih =>
      exact fc_ofLinearEquiv (Fin.consLinearEquiv R (fun _ : Fin (n + 1) => M)) (fc_prod h ih)

/-- **`MP_2` for finite cogeneration (`P_103`)**: `Mₙ(R)` is finitely cogenerated as a left module
over itself whenever `R` is.  This is the `P_103` half of `MP_2_P_78`, and is claimed as
`MP_2_P_103` in `DartLean/Slop/RingProperties/P_103/Meta.lean`.

`E_{i₀i₀}` is a full idempotent of `A = Mₙ(R)` with corner `R` (`Corner.matrixUnit_full`,
`Corner.matrixCornerEquiv`), so `Corner.submoduleOrderIso` identifies the left-ideal lattice of
`A` with the lattice of `R`-submodules of `E_{i₀i₀} · A ≅ Rⁿ` (`Corner.matrixSubEquiv`), and `Rⁿ`
is finitely cogenerated by `fc_pi`.  Anderson–Fuller, GTM **13**, §10, §21–22. -/
theorem finitelyCogenerated_matrix {n : ℕ} (hn : 0 < n) (hR : P_103.left R) :
    P_103.left (Matrix (Fin n) (Fin n) R) := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  have hC : P_103.left (Corner.matrixUnit_idem (R := R) i₀).Corner :=
    P_103.well_defined (Corner.matrixCornerEquiv i₀).symm hR
  have hpi : IsFinitelyCogenerated (Corner.matrixUnit_idem (R := R) i₀).Corner
      (Fin n → (Corner.matrixUnit_idem (R := R) i₀).Corner) :=
    fc_pi ((P_103_left_iff_isFinitelyCogenerated _).mp hC) n
  have hsub : IsFinitelyCogenerated (Corner.matrixUnit_idem (R := R) i₀).Corner
      ↥(Corner.sub (Corner.matrixUnit_idem (R := R) i₀) (Matrix (Fin n) (Fin n) R)) :=
    fc_ofLinearEquiv (Corner.matrixSubEquiv i₀).symm hpi
  exact (P_103_left_iff_isFinitelyCogenerated _).mpr
    (fc_ofOrderIso (Corner.submoduleOrderIso (Corner.matrixUnit_idem (R := R) i₀)
      (Corner.matrixUnit_full i₀)).symm hsub)

end P78

end Matrix

/-- **`MP_2` is TRUE for `P_78`**: `Mₙ(R)` is pseudo-Frobenius whenever `R` is.  Self-injectivity
is `MP_2_P_80` (`Corner.injective_matrix`), finite cogeneration is
`P78.finitelyCogenerated_matrix`.

DART-unrecorded (`METAPROP_000002` has no record for `PROP_000078`).  Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP Tracts **158** (2003), Thm. 1.56 and
§1.5 (PF = injective cogenerator, a Morita-invariant condition); Faith, *Algebra II*,
Grundlehren **191** (1976), §24. -/
@[dart_metaproperty]
theorem MP_2_P_78 : MP_2 P_78 := by
  dsimp [MP_2, P_78, RingProperty.left]
  intro R _ n hn hR
  exact ⟨MP_2_P_80 n hn hR.1, P78.finitelyCogenerated_matrix hn hR.2⟩

/-- **`MP_1` is TRUE for `P_78`**: pseudo-Frobenius rings are Morita invariant.  Formal
consequence of `MP_2_P_78` and `MP_8_P_78` via `MP_1_of_MP_2_and_MP_8`
(`DartLean/Slop/Matrix/Morita.lean`).  Nicholson–Yousif, CUP Tracts **158**, §1.5. -/
@[dart_metaproperty]
theorem MP_1_P_78 : MP_1 P_78 := MP_1_of_MP_2_and_MP_8 MP_2_P_78 MP_8_P_78

end DartLean
