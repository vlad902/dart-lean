module

public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.Products.PiIdealLattice

@[expose] public section

universe u v

namespace DartLean

/-! # The socle of a product of rings

Shared infrastructure for the `MP_5`/`MP_6` (finite / arbitrary products) column
(the injective/socle/duality family `P_18,19,78,79,81,91,92,98,99`).

The single structural fact behind this file is that the *minimal* left ideals of a product
`A = ∏ᵢ Rᵢ` are **concentrated at one coordinate**: they are exactly the ideals

  `singleI i a = {x | x i ∈ a ∧ ∀ j ≠ i, x j = 0}`

for `a` a minimal left ideal of `Rᵢ`.  This needs no finiteness — the coordinate idempotent
`Pi.single i 1` is central, so it cuts any ideal down to its `i`-th coordinate.  Consequently

* `PiSocle.socle_le_pi` — `soc(A) ≤ ∏ᵢ soc(Rᵢ)` for an **arbitrary** index type, and
* `PiSocle.singleI_socle_le` — `singleI i (soc Rᵢ) ≤ soc(A)` for an **arbitrary** index type,

but the reverse inclusion `∏ᵢ soc(Rᵢ) ≤ soc(A)` needs `x = ∑ᵢ Pi.single i (x i)` and therefore
**`Finite ι`** (`PiSocle.socle_pi`).  This is exactly the classical failure
`soc(∏^∞ 𝔽₂) = ⊕^∞ 𝔽₂ ⊊ ∏^∞ 𝔽₂`, and it is what splits `P_98` (simple socle) and `P_99`
(f.g. socle) between `MP_5` and `MP_6`.

The technical engine is the **Galois connection** `singleI i ⊣ (proj · i)`
(`PiSocle.gc_singleI_proj`): its left adjoint preserves arbitrary suprema, which is how
`singleI i (sSup atoms) = ⨆ atoms, singleI i (·)` is obtained without any element chasing inside a
supremum of submodules.
-/

namespace PiSocle

variable {ι : Type u} {R : ι → Type v} [∀ i, Ring (R i)]

/-! ## Ideals concentrated at a single coordinate -/

/-- The ideal of `∀ j, R j` concentrated at the coordinate `i`, with `i`-th coordinate the ideal
`a` of `R i`.  This is `Ideal.pi (Function.update ⊥ i a)` spelled out, so that no `DecidableEq ι`
is needed. -/
def singleI (i : ι) (a : Ideal (R i)) : Ideal (∀ j, R j) where
  carrier := {x | x i ∈ a ∧ ∀ j, j ≠ i → x j = 0}
  add_mem' {x y} hx hy := ⟨a.add_mem hx.1 hy.1, fun j hj => by
    change x j + y j = 0
    simp [hx.2 j hj, hy.2 j hj]⟩
  zero_mem' := ⟨a.zero_mem, fun _ _ => rfl⟩
  smul_mem' c x hx := by
    refine ⟨a.mul_mem_left _ hx.1, fun j hj => ?_⟩
    change c j * x j = 0
    simp [hx.2 j hj]

@[simp] theorem mem_singleI {i : ι} {a : Ideal (R i)} {x : ∀ j, R j} :
    x ∈ singleI i a ↔ x i ∈ a ∧ ∀ j, j ≠ i → x j = 0 := Iff.rfl

theorem piSingle_mem_singleI [DecidableEq ι] {i : ι} {a : Ideal (R i)} {y : R i} (hy : y ∈ a) :
    (Pi.single i y : ∀ j, R j) ∈ singleI i a := by
  refine ⟨by simpa using hy, fun j hj => ?_⟩
  simp [hj]

theorem singleI_mono (i : ι) : Monotone (singleI (R := R) i) :=
  fun _ _ h _ hx => ⟨h hx.1, hx.2⟩

theorem singleI_ne_bot {i : ι} {a : Ideal (R i)} (ha : a ≠ ⊥) : singleI (R := R) i a ≠ ⊥ := by
  classical
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
  intro h
  have hmem : (Pi.single i y : ∀ j, R j) ∈ (⊥ : Ideal (∀ j, R j)) :=
    h ▸ piSingle_mem_singleI hy
  rw [Ideal.mem_bot] at hmem
  exact hy0 (by simpa using congrFun hmem i)

/-- **The Galois connection.**  `singleI i` is left adjoint to the `i`-th coordinate projection
`PiIdeal.proj · i`.  The nontrivial half is `singleI i (proj I i) ≤ I`: an element of the
left-hand side is `Pi.single i 1 * y` for some `y ∈ I` with the right `i`-th coordinate, and
`Pi.single i 1` is central.  **No finiteness.** -/
theorem gc_singleI_proj (i : ι) :
    GaloisConnection (singleI (R := R) i) (fun I => PiIdeal.proj I i) := by
  classical
  intro a I
  constructor
  · intro h y hy
    exact PiIdeal.mem_proj_iff.mpr ⟨Pi.single i y, h (piSingle_mem_singleI hy), by simp⟩
  · intro h x hx
    obtain ⟨y, hyI, hy⟩ := PiIdeal.mem_proj_iff.mp (h hx.1)
    have hxe : (Pi.single i (1 : R i) : ∀ j, R j) * y = x := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [hy]
      · simp [hj, hx.2 j hj]
    rw [← hxe]
    exact I.mul_mem_left _ hyI

theorem singleI_proj_le (i : ι) (I : Ideal (∀ j, R j)) : singleI i (PiIdeal.proj I i) ≤ I :=
  (gc_singleI_proj i).l_u_le I

theorem proj_singleI (i : ι) (a : Ideal (R i)) : PiIdeal.proj (singleI (R := R) i a) i = a := by
  refine le_antisymm ?_ ((gc_singleI_proj i).le_u_l a)
  intro y hy
  obtain ⟨x, hx, hxy⟩ := PiIdeal.mem_proj_iff.mp hy
  exact hxy ▸ hx.1

/-- **A coordinate-concentrated minimal ideal is minimal.**  `singleI i` carries atoms of
`Ideal (R i)` to atoms of `Ideal (∀ j, R j)`; no finiteness. -/
theorem isAtom_singleI {i : ι} {a : Ideal (R i)} (ha : IsAtom a) :
    IsAtom (singleI (R := R) i a) := by
  refine ⟨singleI_ne_bot ha.1, fun b hb => ?_⟩
  have hle : PiIdeal.proj b i ≤ a := by
    have h := Ideal.map_mono (f := Pi.evalRingHom R i) (le_of_lt hb)
    simpa [PiIdeal.proj, proj_singleI] using h
  rcases ha.le_iff.mp hle with h | h
  · refine le_antisymm (fun x hx => ?_) bot_le
    have hxi : x i = 0 := by
      have hm : x i ∈ PiIdeal.proj b i := PiIdeal.mem_proj_iff.mpr ⟨x, hx, rfl⟩
      rw [h] at hm; simpa using hm
    have hxs : x ∈ singleI (R := R) i a := le_of_lt hb hx
    refine Ideal.mem_bot.mpr (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj; exact hxi
    · exact hxs.2 j hj
  · exact absurd (le_antisymm (le_of_lt hb) (h ▸ singleI_proj_le i b)) (ne_of_lt hb)

/-- **Every minimal left ideal of a product is concentrated at one coordinate**, and its
coordinate is a minimal left ideal there.  No finiteness. -/
theorem exists_eq_singleI_of_isAtom {p : Ideal (∀ j, R j)} (hp : IsAtom p) :
    ∃ (i : ι) (a : Ideal (R i)), IsAtom a ∧ p = singleI i a := by
  obtain ⟨i, hi⟩ := PiIdeal.exists_proj_ne_bot hp.1
  have hkey : singleI (R := R) i (PiIdeal.proj p i) = p :=
    (hp.le_iff.mp (singleI_proj_le i p)).resolve_left (singleI_ne_bot hi)
  refine ⟨i, PiIdeal.proj p i, ⟨hi, fun b hb => ?_⟩, hkey.symm⟩
  by_contra hbot
  have h1 : singleI (R := R) i b ≤ p :=
    (singleI_mono i (le_of_lt hb)).trans (singleI_proj_le i p)
  have h2 : singleI (R := R) i b = p := (hp.le_iff.mp h1).resolve_left (singleI_ne_bot hbot)
  have := congrArg (fun I => PiIdeal.proj I i) h2
  rw [proj_singleI] at this
  exact absurd this (ne_of_lt hb)

/-! ## The socle of a product -/

/-- **`soc(∏ᵢ Rᵢ) ≤ ∏ᵢ soc(Rᵢ)`, for an arbitrary index type.**  Each minimal ideal of the
product sits in a single coordinate, where it is a minimal ideal. -/
theorem socle_le_pi : Ring.socle (∀ i, R i) ≤ Ideal.pi (fun i => Ring.socle (R i)) := by
  rw [socle_eq_sSup_atoms]
  refine sSup_le fun p hp => ?_
  obtain ⟨i, a, ha, rfl⟩ := exists_eq_singleI_of_isAtom hp
  intro x hx
  refine (Ideal.mem_pi _ _).mpr fun j => ?_
  by_cases hj : j = i
  · subst hj
    have : a ≤ Ring.socle (R j) := by rw [socle_eq_sSup_atoms]; exact le_sSup ha
    exact this hx.1
  · rw [hx.2 j hj]; exact Submodule.zero_mem _

/-- **`singleI i (soc Rᵢ) ≤ soc(∏ⱼ Rⱼ)`, for an arbitrary index type.**  `singleI i` is a left
adjoint, so it turns the supremum of the atoms of `Ideal (R i)` into a supremum of atoms of
`Ideal (∀ j, R j)`. -/
theorem singleI_socle_le (i : ι) : singleI (R := R) i (Ring.socle (R i)) ≤ Ring.socle (∀ j, R j) := by
  rw [socle_eq_sSup_atoms (R i), (gc_singleI_proj i).l_sSup]
  refine iSup₂_le fun a ha => ?_
  rw [socle_eq_sSup_atoms]
  exact le_sSup (isAtom_singleI ha)

/-- Consequently every `Pi.single i y` with `y ∈ soc(Rᵢ)` lies in `soc(∏ⱼ Rⱼ)` — the lower bound
that refutes `MP_6` for the socle-finiteness properties. -/
theorem piSingle_mem_socle [DecidableEq ι] (i : ι) {y : R i} (hy : y ∈ Ring.socle (R i)) :
    (Pi.single i y : ∀ j, R j) ∈ Ring.socle (∀ j, R j) :=
  singleI_socle_le i (piSingle_mem_singleI hy)

/-- **The socle of a finite product is the product of the socles.**  Finiteness is used exactly
once, for `x = ∑ᵢ Pi.single i (x i)`; the statement is false for infinite `ι`
(`soc(∏^∞ 𝔽₂) = ⊕^∞ 𝔽₂`). -/
theorem socle_pi [Finite ι] : Ring.socle (∀ i, R i) = Ideal.pi (fun i => Ring.socle (R i)) := by
  classical
  cases nonempty_fintype ι
  refine le_antisymm socle_le_pi fun x hx => ?_
  rw [Ideal.mem_pi] at hx
  have hsum : ∑ i : ι, (Pi.single i (x i) : ∀ j, R j) = x := Finset.univ_sum_single x
  rw [← hsum]
  exact Ideal.sum_mem _ fun i _ => piSingle_mem_socle i (hx i)

/-- If every factor is semisimple and `ι` is finite, so is the product. -/
theorem socle_eq_top_of_pi [Finite ι] (h : ∀ i, Ring.socle (R i) = ⊤) : Ring.socle (∀ i, R i) = ⊤ := by
  rw [socle_pi]
  exact le_antisymm le_top fun x _ =>
    (Ideal.mem_pi _ _).mpr fun i => by rw [h i]; exact Submodule.mem_top

/-! ## Supports: the socle of an infinite product is finitely supported -/

/-- The ideal of elements of `∀ i, R i` supported inside `T`. -/
def suppIdeal (T : Set ι) : Ideal (∀ i, R i) where
  carrier := {x | ∀ j, j ∉ T → x j = 0}
  add_mem' {x y} hx hy j hj := by change x j + y j = 0; simp [hx j hj, hy j hj]
  zero_mem' _ _ := rfl
  smul_mem' c x hx j hj := by change c j * x j = 0; simp [hx j hj]

@[simp] theorem mem_suppIdeal {T : Set ι} {x : ∀ i, R i} :
    x ∈ suppIdeal T ↔ ∀ j, j ∉ T → x j = 0 := Iff.rfl

/-- The ideal of finitely supported elements of `∀ i, R i`. -/
def finsuppIdeal : Ideal (∀ i, R i) where
  carrier := {x | {j | x j ≠ 0}.Finite}
  add_mem' {x y} hx hy := (hx.union hy).subset fun j hj => by
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
    exact hj (show x j + y j = 0 by simp [hcon.1, hcon.2])
  zero_mem' := by simp
  smul_mem' c x hx := hx.subset fun j hj => by
    by_contra hcon
    simp only [Set.mem_ofPred_eq, not_not] at hcon
    exact hj (show c j * x j = 0 by simp [hcon])

/-- **The socle of a product is finitely supported**, for an arbitrary index type: every minimal
ideal lives in one coordinate, so a supremum of them consists of finite sums of
one-coordinate elements.  For infinite `ι` this is the strict inclusion
`soc(∏ᵢ Rᵢ) = ⊕ᵢ soc(Rᵢ) ⊊ ∏ᵢ soc(Rᵢ)`. -/
theorem socle_le_finsupp : Ring.socle (∀ i, R i) ≤ finsuppIdeal (R := R) := by
  rw [socle_eq_sSup_atoms]
  refine sSup_le fun p hp => ?_
  obtain ⟨i, a, _, rfl⟩ := exists_eq_singleI_of_isAtom hp
  intro x hx
  exact (Set.finite_singleton i).subset fun j hj => by
    by_contra hcon
    exact hj (hx.2 j hcon)

@[simp] theorem mem_finsuppIdeal {x : ∀ i, R i} :
    x ∈ finsuppIdeal (R := R) ↔ {j | x j ≠ 0}.Finite := Iff.rfl

/-- **The socle of an arbitrary product**: `soc(∏ᵢ Rᵢ) = ⊕ᵢ soc(Rᵢ)`, i.e. the elements of
finite support whose every coordinate lies in the socle of its factor.  `socle_pi` is the
special case where `ι` is finite (and the finite-support condition is vacuous). -/
theorem socle_eq_finsupp_inf_pi :
    Ring.socle (∀ i, R i) = finsuppIdeal (R := R) ⊓ Ideal.pi (fun i => Ring.socle (R i)) := by
  classical
  refine le_antisymm (le_inf socle_le_finsupp socle_le_pi) fun x hx => ?_
  obtain ⟨hfin, hpi⟩ := hx
  rw [SetLike.mem_coe, Ideal.mem_pi] at hpi
  have hfin' : {j | x j ≠ 0}.Finite := hfin
  have hsum : ∑ i ∈ hfin'.toFinset, (Pi.single i (x i) : ∀ j, R j) = x := by
    funext j
    rw [Finset.sum_apply]
    by_cases hj : j ∈ hfin'.toFinset
    · rw [Finset.sum_eq_single j]
      · exact Pi.single_eq_same j (x j)
      · exact fun b _ hbj => Pi.single_eq_of_ne (Ne.symm hbj) (x b)
      · exact fun h => absurd hj h
    · have hx0 : x j = 0 := by
        by_contra hc
        exact hj (hfin'.mem_toFinset.mpr hc)
      rw [hx0]
      exact Finset.sum_eq_zero fun b hb =>
        Pi.single_eq_of_ne (fun h => hj (by rw [h]; exact hb)) (x b)
  rw [← hsum]
  exact Ideal.sum_mem _ fun i _ => piSingle_mem_socle i (hpi i)

/-- **Only finitely many factors can have a nonzero socle if the socle of the product is finitely
generated.**  This is the `MP_6` refuter for `P_99`: a finite generating set has finite total
support, while `Pi.single i y` lies in the socle for every `y ∈ soc(Rᵢ)`. -/
theorem finite_support_of_fg_socle (h : (Ring.socle (∀ i, R i)).FG) :
    {i : ι | Ring.socle (R i) ≠ ⊥}.Finite := by
  classical
  obtain ⟨s, hs⟩ := h
  set T : Set ι := ⋃ g ∈ s, {j | g j ≠ 0} with hT
  have hTfin : T.Finite := by
    refine Set.Finite.biUnion s.finite_toSet fun g hg => ?_
    exact socle_le_finsupp (hs ▸ Ideal.subset_span hg)
  refine hTfin.subset fun i hi => ?_
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  have hmem : (Pi.single i y : ∀ j, R j) ∈ Ideal.span (s : Set (∀ j, R j)) :=
    hs ▸ piSingle_mem_socle i hy
  have hle : Ideal.span (s : Set (∀ j, R j)) ≤ suppIdeal T := by
    rw [Ideal.span_le]
    intro g hg j hj
    by_contra hcon
    exact hj (Set.mem_biUnion hg hcon)
  by_contra hiT
  exact hy0 (by simpa using hle hmem i hiT)

/-! ## Finite generation -/

/-- `singleI i` preserves finite generation: push a finite generating set through `Pi.single i`. -/
theorem fg_singleI {i : ι} {a : Ideal (R i)} (ha : a.FG) :
    (singleI (R := R) i a).FG := by
  classical
  refine Submodule.fg_def.mpr ?_
  obtain ⟨s, hsfin, hs⟩ := Submodule.fg_def.mp ha
  refine ⟨(fun y => (Pi.single i y : ∀ j, R j)) '' s, hsfin.image _, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    rintro x ⟨y, hy, rfl⟩
    exact piSingle_mem_singleI (hs ▸ Ideal.subset_span hy)
  · refine (gc_singleI_proj i).le_iff_le.mpr ?_
    rw [← hs]
    have hmap : PiIdeal.proj
        (Ideal.span ((fun y => (Pi.single i y : ∀ j, R j)) '' s)) i
        = Ideal.span ((Pi.evalRingHom R i) '' ((fun y => (Pi.single i y : ∀ j, R j)) '' s)) :=
      Ideal.map_span _ _
    rw [hmap]
    refine Ideal.span_mono fun y hy => ?_
    exact ⟨Pi.single i y, ⟨y, hy, rfl⟩, by simp⟩

/-- **The socle of a finite product of rings with f.g. socles is f.g.** — the `MP_5` half of
`P_99`. -/
theorem fg_socle_pi [Finite ι] (h : ∀ i, (Ring.socle (R i)).FG) : (Ring.socle (∀ i, R i)).FG := by
  classical
  cases nonempty_fintype ι
  have hdecomp : Ring.socle (∀ i, R i) = ⨆ i : ι, singleI (R := R) i (Ring.socle (R i)) := by
    refine le_antisymm ?_ (iSup_le fun i => singleI_socle_le i)
    rw [socle_pi]
    intro x hx
    rw [Ideal.mem_pi] at hx
    have hsum : ∑ i : ι, (Pi.single i (x i) : ∀ j, R j) = x := Finset.univ_sum_single x
    rw [← hsum]
    exact Ideal.sum_mem _ fun i _ =>
      Submodule.mem_iSup_of_mem i (piSingle_mem_singleI (hx i))
  rw [hdecomp]
  exact Submodule.fg_iSup _ fun i => fg_singleI (h i)

end PiSocle

end DartLean
