module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Module.LinearMap.End
public import DartLean.Attributes
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Ring.CharZero
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Data.Finsupp.SMul

@[expose] public section

namespace DartLean

universe u

/-! # DART `RING_000080`: O'Meara's infinite matrix algebra

DaRT's expanded-details page (the construction is *only* there; the JSON `description` is a bare
link).  Source: K. C. O'Meara, *A new setting for constructing von Neumann regular rings*, Comm.
Algebra **45** (2017) 2186–2194.

> Let `F` be a field of characteristic 0, and define the following `F` vector spaces:
> `M` = the set of all `ω×ω` matrices over `F`;
> `U` = the ring of row-finite `ω×ω` matrices over `F`;
> `V` = the ring of column-finite `ω×ω` matrices over `F`;
> `N` = the set of all `ω×ω` matrices with finitely many nonzero entries.
> O'Meara's algebra is `B = [[U, M], [N, V]]`.

`F` is a free parameter, so `R_80` is an explicit function of `R_80.Param`; nothing below unfolds
to the witness `ℚ`.  Characteristic 0 is DaRT's addition to O'Meara's setting; it is what makes
`RING_000174 = RCFM_ω(ℚ)` a subring (`RR_78`), and no other result here uses it.

## How the block algebra is realized

`B` acts on the column `(x, y)` with `x` ranging over

* `X_80 = ℕ → F`, all countably infinite column vectors, and
* `Y_80 = ℕ →₀ F`, those with finitely many nonzero entries,

by `[[U, M], [N, V]] (x, y) = (U x + M y, N x + V y)`, and *this is the whole content of the
four finiteness conditions*: they are exactly what makes each of the four matrix products
defined, and each block is recovered from the operator it induces.  So `B` is realized here as
the subring `R_80.sub` of `Module.End F (X_80 × Y_80)` cut out by the two conditions that are not
automatic:

| block | DaRT | as an operator | condition |
| --- | --- | --- | --- |
| `(1,1)` | `U`, row-finite | `X → X` | `R_80.RowFinite`, i.e. each row is a finite combination of coordinates |
| `(1,2)` | `M`, arbitrary | `Y → X` | none — every matrix occurs, as `Y` is free on the `eⱼ` |
| `(2,1)` | `N`, finitely many nonzero entries | `X → Y` | `R_80.FinEntries` |
| `(2,2)` | `V`, column-finite | `Y → Y` | none — `End_F(Y)` *is* the column-finite matrices |

The two conditions are stated as "the block kills every vector supported away from a fixed finite
set of columns", **not** entrywise: an operator on `X = ℕ → F` is *not* determined by its matrix
entries (a discontinuous functional kills every `eⱼ`), and it is the operator form that says the
block really *is* given by that finite matrix.  `apply_fst_eq_sum_of_rowFinite` and
`apply_snd_eq_sum_of_finEntries` below are that dictionary: on such a block the action is the
honest finite matrix sum `∑ⱼ uⱼ · a_{ij}`.

(The page also records O'Meara's, i.e. Bergman's, description of `B` as the algebra of
*continuous* linear transformations of `Z = X × Y` with `X` carrying the product topology and `Y`
the discrete one; `R_80.RowFinite ∧ R_80.FinEntries` is precisely continuity of the corresponding
operator.  `soc B`, the projection `π`, and the copy `K` of `F((t))` are used only for the
comparison with `RING_000081`/`RING_000082` and are not part of the definition.)
-/

/-- DaRT's free parameter for `RING_000080`: a field `F` of characteristic 0. -/
structure R_80.Param where
  /-- The base field. -/
  F : Type u
  [field : Field F]
  [charZero : CharZero F]

attribute [instance] R_80.Param.field R_80.Param.charZero

/-- Vacuity guard: an empty `Param` would make every cell about `R_80` vacuously true.  The
witness is `ℚ`, lifted into `Type u`. -/
instance R_80.Param.nonempty : Nonempty R_80.Param.{u} :=
  ⟨{ F := ULift.{u} ℚ, charZero := RingHom.charZero (ULift.ringEquiv (R := ℚ)).toRingHom }⟩

/-- The base field `F`. -/
abbrev F_80 (prm : R_80.Param.{u}) : Type u := prm.F

/-- `X`, the space of all countably infinite column vectors over `F`. -/
abbrev X_80 (prm : R_80.Param.{u}) : Type u := ℕ → F_80 prm

/-- `Y`, the subspace of `X` of vectors with only finitely many nonzero entries. -/
abbrev Y_80 (prm : R_80.Param.{u}) : Type u := ℕ →₀ F_80 prm

/-- `Z = X × Y`, the space O'Meara's algebra acts on. -/
abbrev Z_80 (prm : R_80.Param.{u}) : Type u := X_80 prm × Y_80 prm

/-- The ambient ring of all `F`-linear transformations of `Z`. -/
abbrev E_80 (prm : R_80.Param.{u}) : Type u := Module.End (F_80 prm) (Z_80 prm)

namespace R_80

/-! ### The two block conditions -/

/-- The `(1,1)` block of `f` (the `U`-entry) is **row-finite**: for each row `i` there is a finite
set of columns `S` such that the row only reads the coordinates in `S`. -/
def RowFinite (prm : R_80.Param.{u}) (f : (E_80 prm)) : Prop :=
  ∀ i : ℕ, ∃ S : Finset ℕ, ∀ u : (X_80 prm), (∀ j ∈ S, u j = 0) → (f (u, 0)).1 i = 0

/-- The `(2,1)` block of `f` (the `N`-entry) has **only finitely many nonzero entries**: all of
them sit in `T × S` for finite `T` (rows) and `S` (columns). -/
def FinEntries (prm : R_80.Param.{u}) (f : (E_80 prm)) : Prop :=
  ∃ S T : Finset ℕ,
    (∀ u : (X_80 prm), (∀ j ∈ S, u j = 0) → (f (u, 0)).2 = 0) ∧
    (∀ (u : (X_80 prm)) (i : ℕ), i ∉ T → (f (u, 0)).2 i = 0)

/-! ### Matrix entries -/

/-- The `(i, j)` entry of the `U` block of `f`. -/
noncomputable def entryU (prm : R_80.Param.{u}) (f : (E_80 prm)) (i j : ℕ) : (F_80 prm) := (f (Pi.single j 1, 0)).1 i

/-- The `(i, j)` entry of the `N` block of `f`. -/
noncomputable def entryN (prm : R_80.Param.{u}) (f : (E_80 prm)) (i j : ℕ) : (F_80 prm) := (f (Pi.single j 1, 0)).2 i

/-- The `(i, j)` entry of the `M` block of `f`. -/
noncomputable def entryM (prm : R_80.Param.{u}) (f : (E_80 prm)) (i j : ℕ) : (F_80 prm) := (f (0, Finsupp.single j 1)).1 i

/-- The `(i, j)` entry of the `V` block of `f`. -/
noncomputable def entryV (prm : R_80.Param.{u}) (f : (E_80 prm)) (i j : ℕ) : (F_80 prm) := (f (0, Finsupp.single j 1)).2 i

/-! ### Elementary manipulations -/

theorem apply_add_split (prm : R_80.Param.{u}) (f : (E_80 prm)) (x : (X_80 prm)) (y : (Y_80 prm)) :
    f (x, y) = f (x, 0) + f (0, y) := by
  rw [← map_add]
  congr 1
  simp

/-- A vector of `X` differs from the finite combination of its coordinates in `S` by a vector
supported off `S`. -/
theorem sub_finset_sum_apply (prm : R_80.Param.{u}) (u : (X_80 prm)) (S : Finset ℕ) (j : ℕ) (hj : j ∈ S) :
    (u - ∑ k ∈ S, u k • (Pi.single k 1 : (X_80 prm))) j = 0 := by
  classical
  have hsum : (∑ k ∈ S, u k • (Pi.single k 1 : (X_80 prm))) j = u j := by
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h; exact absurd hj h
  simp [hsum]

/-- Linearity in the form used twice below: `f` of the truncation error. -/
theorem apply_sub_sum (prm : R_80.Param.{u}) (f : (E_80 prm)) (S : Finset ℕ) (u : (X_80 prm)) :
    f (u - ∑ k ∈ S, u k • (Pi.single k 1 : (X_80 prm)), 0)
      = f (u, 0) - ∑ k ∈ S, u k • f ((Pi.single k 1 : (X_80 prm)), (0 : (Y_80 prm))) := by
  have hlin : ((u - ∑ k ∈ S, u k • (Pi.single k 1 : (X_80 prm)), 0) : (Z_80 prm))
      = (u, 0) - ∑ k ∈ S, u k • ((Pi.single k 1 : (X_80 prm)), (0 : (Y_80 prm))) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  rw [hlin, map_sub, map_sum]
  refine congrArg (fun z => f (u, 0) - z) (Finset.sum_congr rfl fun x _ => ?_)
  rw [← map_smul]

/-- **The `U` block really is the finite matrix sum.**  On a row-finite block the action is
`(f u)ᵢ = ∑ⱼ uⱼ · a_{ij}` over the finitely many columns that row `i` reads. -/
theorem apply_fst_eq_sum_of_rowFinite (prm : R_80.Param.{u}) {f : (E_80 prm)} {i : ℕ} {S : Finset ℕ}
    (hS : ∀ u : (X_80 prm), (∀ j ∈ S, u j = 0) → (f (u, 0)).1 i = 0) (u : (X_80 prm)) :
    (f (u, 0)).1 i = ∑ j ∈ S, u j * entryU prm f i j := by
  have h := hS _ (sub_finset_sum_apply prm u S)
  rw [apply_sub_sum prm f S u] at h
  simp only [Prod.fst_sub, Pi.sub_apply, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst,
    Pi.smul_apply, smul_eq_mul] at h
  exact sub_eq_zero.mp h

/-- **The `N` block really is the finite matrix sum.** -/
theorem apply_snd_eq_sum_of_finEntries (prm : R_80.Param.{u}) {f : (E_80 prm)} {S : Finset ℕ}
    (hS : ∀ u : (X_80 prm), (∀ j ∈ S, u j = 0) → (f (u, 0)).2 = 0) (u : (X_80 prm)) (i : ℕ) :
    (f (u, 0)).2 i = ∑ j ∈ S, u j * entryN prm f i j := by
  have h := hS _ (sub_finset_sum_apply prm u S)
  rw [apply_sub_sum prm f S u] at h
  have h2 := congrArg (fun z : (Y_80 prm) => z i) h
  simp only [Prod.snd_sub, Prod.snd_sum, Prod.smul_snd, Finsupp.coe_sub, Pi.sub_apply,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.coe_zero, Pi.zero_apply] at h2
  exact sub_eq_zero.mp h2

/-- Expanding the image of a vector of `Y`: only the columns in its support contribute. -/
theorem apply_inr_snd_apply (prm : R_80.Param.{u}) (f : (E_80 prm)) (y : (Y_80 prm)) (k : ℕ) :
    (f (0, y)).2 k = ∑ i ∈ y.support, y i * (f (0, Finsupp.single i 1)).2 k := by
  classical
  have hy : ((0 : (X_80 prm)), y)
      = ∑ i ∈ y.support, y i • ((0 : (X_80 prm)), Finsupp.single i (1 : (F_80 prm))) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_sum, Prod.smul_snd, Finsupp.smul_single, smul_eq_mul, mul_one]
      exact (Finsupp.sum_single y).symm
  rw [hy, map_sum]
  simp only [Prod.snd_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  simp

/-! ### `B` is a subring -/

theorem rowFinite_zero (prm : R_80.Param.{u}) : RowFinite prm (0 : (E_80 prm)) := fun _ => ⟨∅, fun _ _ => rfl⟩

theorem finEntries_zero (prm : R_80.Param.{u}) : FinEntries prm (0 : (E_80 prm)) := ⟨∅, ∅, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem rowFinite_one (prm : R_80.Param.{u}) : RowFinite prm (1 : (E_80 prm)) := by
  classical
  intro i
  exact ⟨{i}, fun u hu => hu i (Finset.mem_singleton_self i)⟩

theorem finEntries_one (prm : R_80.Param.{u}) : FinEntries prm (1 : (E_80 prm)) :=
  ⟨∅, ∅, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem RowFinite.add (prm : R_80.Param.{u}) {f g : (E_80 prm)} (hf : RowFinite prm f) (hg : RowFinite prm g) :
    RowFinite prm (f + g) := by
  classical
  intro i
  obtain ⟨S, hS⟩ := hf i
  obtain ⟨T, hT⟩ := hg i
  refine ⟨S ∪ T, fun u hu => ?_⟩
  have h1 := hS u fun j hj => hu j (Finset.mem_union_left _ hj)
  have h2 := hT u fun j hj => hu j (Finset.mem_union_right _ hj)
  simp [h1, h2]

theorem FinEntries.add (prm : R_80.Param.{u}) {f g : (E_80 prm)} (hf : FinEntries prm f) (hg : FinEntries prm g) :
    FinEntries prm (f + g) := by
  classical
  obtain ⟨S, T, hS, hT⟩ := hf
  obtain ⟨S', T', hS', hT'⟩ := hg
  refine ⟨S ∪ S', T ∪ T', fun u hu => ?_, fun u i hi => ?_⟩
  · have h1 := hS u fun j hj => hu j (Finset.mem_union_left _ hj)
    have h2 := hS' u fun j hj => hu j (Finset.mem_union_right _ hj)
    simp [h1, h2]
  · have h1 := hT u i fun hi' => hi (Finset.mem_union_left _ hi')
    have h2 := hT' u i fun hi' => hi (Finset.mem_union_right _ hi')
    simp [h1, h2]

theorem RowFinite.neg (prm : R_80.Param.{u}) {f : (E_80 prm)} (hf : RowFinite prm f) : RowFinite prm (-f) := by
  intro i
  obtain ⟨S, hS⟩ := hf i
  exact ⟨S, fun u hu => by simp [hS u hu]⟩

theorem FinEntries.neg (prm : R_80.Param.{u}) {f : (E_80 prm)} (hf : FinEntries prm f) : FinEntries prm (-f) := by
  obtain ⟨S, T, hS, hT⟩ := hf
  exact ⟨S, T, fun u hu => by simp [hS u hu], fun u i hi => by simp [hT u i hi]⟩

/-! ### Closure under multiplication

`(fg)(u, 0) = f (a, b)` with `a = (g(u,0))₁`, `b = (g(u,0))₂`, and `f (a, b) = f(a,0) + f(0,b)`.
Blockwise this is `(fg)_{11} = f_{11}g_{11} + f_{12}g_{21}` (`U·U + M·N ⊆ U`) and
`(fg)_{21} = f_{21}g_{11} + f_{22}g_{21}` (`N·U + V·N ⊆ N`); every finiteness step below is one
of those four containments. -/

/-- The columns `g` must be given so that a prescribed finite set of rows of its `(1,1)` block
vanishes. -/
theorem exists_columns_rowFinite (prm : R_80.Param.{u}) {g : (E_80 prm)} (hg : RowFinite prm g) (S : Finset ℕ) :
    ∃ S' : Finset ℕ, ∀ u : (X_80 prm), (∀ j ∈ S', u j = 0) → ∀ j ∈ S, (g (u, 0)).1 j = 0 := by
  classical
  choose Sj hSj using hg
  refine ⟨S.biUnion Sj, fun u hu j hj => hSj j u fun k hk => ?_⟩
  exact hu k (Finset.mem_biUnion.mpr ⟨j, hj, hk⟩)

theorem RowFinite.mul (prm : R_80.Param.{u}) {f g : (E_80 prm)} (hf : RowFinite prm f) (hg : RowFinite prm g)
    (hg' : FinEntries prm g) : RowFinite prm (f * g) := by
  classical
  intro i
  obtain ⟨Sf, hSf⟩ := hf i
  obtain ⟨Sg, Tg, hSg, -⟩ := hg'
  obtain ⟨S', hS'⟩ := exists_columns_rowFinite prm hg Sf
  refine ⟨S' ∪ Sg, fun u hu => ?_⟩
  have ha : ∀ j ∈ Sf, (g (u, 0)).1 j = 0 :=
    hS' u (fun j hj => hu j (Finset.mem_union_left _ hj))
  have hb : (g (u, 0)).2 = 0 := hSg u fun j hj => hu j (Finset.mem_union_right _ hj)
  have : (f * g) (u, 0) = f ((g (u, 0)).1, 0) + f (0, (g (u, 0)).2) := by
    rw [mul_apply_eq_comp, ← apply_add_split prm]
  rw [this, hb, show ((0 : (X_80 prm)), (0 : (Y_80 prm))) = (0 : (Z_80 prm)) from rfl, map_zero,
    add_zero]
  exact hSf _ ha

theorem FinEntries.mul (prm : R_80.Param.{u}) {f g : (E_80 prm)} (hf : FinEntries prm f) (hg : RowFinite prm g)
    (hg' : FinEntries prm g) : FinEntries prm (f * g) := by
  classical
  obtain ⟨Sf, Tf, hSf, hTf⟩ := hf
  obtain ⟨Sg, Tg, hSg, hTg⟩ := hg'
  obtain ⟨S', hS'⟩ := exists_columns_rowFinite prm hg Sf
  have hsplit : ∀ u : (X_80 prm),
      (f * g) (u, 0) = f ((g (u, 0)).1, 0) + f (0, (g (u, 0)).2) := fun u => by
    rw [mul_apply_eq_comp, ← apply_add_split prm]
  refine ⟨S' ∪ Sg, Tf ∪ Tg.biUnion fun i => ((f (0, Finsupp.single i 1)).2).support,
    fun u hu => ?_, fun u k hk => ?_⟩
  · have ha : ∀ j ∈ Sf, (g (u, 0)).1 j = 0 :=
      hS' u (fun j hj => hu j (Finset.mem_union_left _ hj))
    have hb : (g (u, 0)).2 = 0 := hSg u fun j hj => hu j (Finset.mem_union_right _ hj)
    have hz : (f * g) (u, 0) = f ((g (u, 0)).1, 0) := by
      rw [hsplit u, hb, show ((0 : (X_80 prm)), (0 : (Y_80 prm))) = 0 from rfl, map_zero, add_zero]
    rw [hz]
    exact hSf _ ha
  · rw [Finset.mem_union, not_or] at hk
    obtain ⟨hk1, hk2⟩ := hk
    rw [hsplit u]
    simp only [Prod.snd_add, Finsupp.add_apply]
    rw [hTf _ k hk1, zero_add, apply_inr_snd_apply prm]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hiTg : i ∈ Tg := by
      by_contra hcon
      exact (Finsupp.mem_support_iff.mp hi) (hTg u i hcon)
    have hz : ((f (0, Finsupp.single i 1)).2) k = 0 := by
      by_contra hcon
      exact hk2 (Finset.mem_biUnion.mpr ⟨i, hiTg, Finsupp.mem_support_iff.mpr hcon⟩)
    simp only [hz, mul_zero]

/-! ### The ring -/

/-- **DaRT's `RING_000080`**, O'Meara's algebra `B = [[U, M], [N, V]]`, as the subring of
`End_F(X × Y)` whose `(1,1)` block is row-finite and whose `(2,1)` block has finitely many
nonzero entries. -/
def sub (prm : R_80.Param.{u}) : Subring (E_80 prm) where
  carrier := {f | RowFinite prm f ∧ FinEntries prm f}
  one_mem' := ⟨rowFinite_one prm, finEntries_one prm⟩
  zero_mem' := ⟨rowFinite_zero prm, finEntries_zero prm⟩
  mul_mem' := fun hf hg =>
    ⟨RowFinite.mul prm hf.1 hg.1 hg.2, FinEntries.mul prm hf.2 hg.1 hg.2⟩
  add_mem' := fun hf hg => ⟨RowFinite.add prm hf.1 hg.1, FinEntries.add prm hf.2 hg.2⟩
  neg_mem' := fun hf => ⟨RowFinite.neg prm hf.1, FinEntries.neg prm hf.2⟩

theorem mem_sub (prm : R_80.Param.{u}) {f : (E_80 prm)} : f ∈ sub prm ↔ RowFinite prm f ∧ FinEntries prm f := Iff.rfl

end R_80

/-- **DART `RING_000080`**: O'Meara's infinite matrix algebra `B = [[U, M], [N, V]]`. -/
@[implicit_reducible]
def R_80 (prm : R_80.Param.{u}) : Type u := ↥(R_80.sub prm)

noncomputable instance (prm : R_80.Param.{u}) : Ring (R_80 prm) :=
  inferInstanceAs (Ring ↥(R_80.sub prm))

instance (prm : R_80.Param.{u}) : Nontrivial (R_80 prm) :=
  inferInstanceAs (Nontrivial ↥(R_80.sub prm))

attribute [dart_ring] R_80

end DartLean
